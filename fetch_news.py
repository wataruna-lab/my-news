#!/usr/bin/env python3
"""
MyNews RSS自動収集スクリプト（Python標準ライブラリ完結）
sources.json を読み込み、各媒体のRSS/Atom/RDFを取得して news.json に累積マージします。
"""

import concurrent.futures
import email.utils
import html
import json
import os
import re
import threading
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone, timedelta

SOURCES_FILE = "sources.json"
OUTPUT_FILE = "news.json"
MAX_KEEP_DAYS = 7          # 7日より古い記事は自動掃除
MAX_PER_SOURCE = 100       # 1媒体あたりの最大保持件数（30分毎の累積）
MAX_ARTICLES = 1500        # news.json 全体の最大保持件数
USER_AGENT = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"

JST = timezone(timedelta(hours=9))

_gnews_lock = threading.Lock()
_last_gnews_ts = 0.0

# 全媒体共通：ニュースではないゴミページを確実に除外
GLOBAL_NON_NEWS_TITLE_RE = re.compile(
    r"(の検索結果$|"
    r"リアルタイム検索|"
    r"に関する記事・求人情報|"
    r"日経メディカル\s*ワークス|"
    r"の上映時間|"
    r"一棟アパート|一棟マンション|中古マンション|新築一戸建て|"
    r"の天気予報$|"
    r"迷い犬|猫里親会|"
    r"ペットのおやつ|2sサイズ|２ｓサイズ|"
    r"チケット販売中|事前チケットが販売中|"
    r"に質問です。)"
)

# 全媒体共通：非ニュース発信元
BLOCKED_ORIGIN_SOURCES_RE = re.compile(
    r"(Yahoo!知恵袋|知恵袋|Yahoo!リアルタイム検索|"
    r"Ameba|アメブロ|Amebaブログ|"
    r"健美家|楽待|SUUMO|ホームズ|アットホーム|"
    r"メルカリ|Yahoo!オークション|ヤフオク|楽天市場|Amazon|"
    r"日経メディカル\s*ワークス|Indeed|求人ボックス|タウンワーク|バイトル|"
    r"TOHOシネマズ|映画\.com|シネマトゥデイ上映|"
    r"食べログ|ホットペッパー|ぐるなび|"
    r"X\s*\(旧\s*Twitter\)|Instagram|Facebook|TikTok|note|Togetter|まとめ|"
    r"岩手日報)"
)

# 茨城県内の地名・関連ワード
IBARAKI_SCOPE_RE = re.compile(
    r"(茨城|土浦|水戸|つくば|筑波|笠間|城里|友部|石岡|かすみがうら|阿見|岩間|桜川|"
    r"ひたちなか|那珂|谷田部|牛久|守谷|谷和原|稲敷|日立|常陸|東海村|大洗|鉾田|鹿嶋|鹿島|"
    r"取手|龍ケ崎|竜ケ崎|古河|結城|常総|坂東|下妻|筑西|小美玉|行方|潮来|神栖|高萩|北茨城|"
    r"大子|美浦|河内|八千代|五霞|境町|利根町|霞ケ浦|霞ヶ浦|袋田|偕楽園|常磐線|常磐道|北関東道|"
    r"県警|県教委|県指定)"
)

# 地震フィルター用：関東エリア判定
KANTO_AREA_RE = re.compile(
    r"(関東|茨城|栃木|群馬|埼玉|千葉|東京|神奈川|首都圏|首都直下|東京湾|相模湾|"
    r"房総|九十九里|犬吠埼|鹿島灘|伊豆諸島|小笠原|"
    r"土浦|かすみがうら|水戸|笠間|城里|つくば|鹿嶋|日立|宇都宮|前橋|高崎|さいたま|横浜|川崎|銚子|館山|小田原|箱根)"
)

# 気象：アメダス・レーダー・固定トップページ判定
WEATHER_STATION_RE = re.compile(r"(アメダス|雨雲レーダー|気象レーダー|レーダー)")
WEATHER_STATIC_PAGE_RE = re.compile(
    r"(地震情報・速報|最新の震度・震源|過去のアメダス実況|過去の雨雲レーダー|過去の気象データ)"
)
DEFAULT_WEATHER_AREAS = ["土浦", "かすみがうら", "水戸", "笠間", "城里"]

# 交通ニュース：タイトルに必須の交通・道路・鉄道キーワード
TRAFFIC_KEYWORDS_RE = re.compile(
    r"(通行止|渋滞|車線規制|通行規制|交通規制|タイヤ規制|チェーン規制|速度規制|片側交互|"
    r"追突|衝突|横転|玉突き|逆走|車両火災|故障車|立往生|立ち往生|"
    r"交通事故|死亡事故|人身事故|物損事故|接触事故|自損事故|事故復旧|事故|"
    r"運転見合わせ|運転再開|運休|遅延|踏切|路面凍結|冠水|緊急工事|"
    r"(?:IC|JCT|PA|SA|スマートIC))"
)

# 交通ニュース：無関係なノイズ除外ワード
TRAFFIC_NOISE_RE = re.compile(
    r"(水戸泉|水戸黄門|笠間淳|ホーリーホック|アントラーズ|ロボッツ|"
    r"【画像】|インタビュー|キャラソン|夫婦ショット|熱愛|結婚|離婚|公開|"
    r"自転車盗|防犯情報|空き巣|万引き|特殊詐欺|オレオレ詐欺|不審者|"
    r"医療事故|原発事故|原子力|放送事故|墜落|火災保険)"
)

# 交通ニュース：対象外の他県・遠方キーワード
OUT_OF_AREA_RE = re.compile(
    r"(九州道|東名|新東名|名神|新名神|中央道|関越道|山陽道|中国道|阪神高速|首都高|"
    r"東京都|青梅|八王子|埼玉県|埼玉で|神奈川県|千葉県|福島県|宮城県|栃木県|群馬県|"
    r"岩手|山形|秋田|青森|いわき|楢葉|富岡町|山元町|仙台|南相馬|相馬|浪江|広野|大熊|双葉|"
    r"福岡|筑紫野|大阪|京都|愛知|名古屋|北海道|沖縄)"
)

# 交通ニュース：対象エリア判定ルール
TRAFFIC_AREA_RULES = [
    ("土浦", re.compile(r"(土浦|桜土浦|かすみがうら|千代田石岡|石岡|阿見|荒川沖|神立)")),
    ("水戸", re.compile(r"(水戸市|水戸IC|水戸北|水戸南|水戸駅|水戸線|水戸街道|水戸バイパス|ひたちなか|茨城町|那珂|内原|赤塚|水戸(?!(?:泉|黄門|ホーリー|徳川|藩|学)))")),
    ("つくば", re.compile(r"(つくば|筑波|谷田部|牛久|研究学園|みどりの)")),
    ("笠間", re.compile(r"(笠間市|笠間西|笠間東|笠間PA|笠間駅|笠間街道|友部|岩間|桜川|笠間(?!(?:淳|さん|氏|選手|監督|焼)))")),
    ("城里", re.compile(r"(城里|常北|七会|御前山|国道123号|123号)")),
]

TRAFFIC_HIGHWAY_RE = re.compile(
    r"(常磐道|北関東道|圏央道|国道6号|国道50号|国道123号|国道125号|国道354号|国道355号|国道408号|常磐線|つくばエクスプレス)"
)

FULLWIDTH_DIGITS = str.maketrans("０１２３４５６７８９", "0123456789")


def wait_if_google_news(url: str):
    global _last_gnews_ts
    if "news.google.com" not in url:
        return
    with _gnews_lock:
        now = time.monotonic()
        gap = 0.7 - (now - _last_gnews_ts)
        if gap > 0:
            time.sleep(gap)
        _last_gnews_ts = time.monotonic()


def fetch_url(url: str, timeout: int = 14, retries: int = 2) -> bytes:
    last_err = None
    for attempt in range(retries + 1):
        wait_if_google_news(url)
        try:
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": USER_AGENT,
                    "Accept": "application/rss+xml, application/xml, text/xml, text/html, */*",
                    "Accept-Language": "ja,en;q=0.8",
                },
            )
            with urllib.request.urlopen(req, timeout=timeout) as res:
                return res.read()
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code in (429, 500, 502, 503, 504) and attempt < retries:
                time.sleep(1.5 * (attempt + 1))
                continue
            raise
        except Exception as e:
            last_err = e
            if attempt < retries:
                time.sleep(1.0 * (attempt + 1))
                continue
            raise
    raise last_err


def local_name(tag: str) -> str:
    return tag.split("}", 1)[-1] if "}" in tag else tag


def clean_title(raw: str) -> str:
    text = html.unescape(raw or "")
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"https?://\S+", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    if re.match(r"^[-–—|｜]\s*", text):
        return ""
    text = re.sub(r"\s+[-–—]\s+[^-–—]+$", "", text).strip()
    text = re.sub(r"[（(]茨城新聞クロスアイ[）)]$", "", text).strip()
    if len(text) > 120:
        text = text[:117] + "..."
    if len(text) < 5:
        return ""
    return text


def normalize_title_key(title: str) -> str:
    t = title.translate(FULLWIDTH_DIGITS).lower()
    t = re.sub(r"\[[^\]]*\]|【[^】]*】|（[^）]*）|\([^)]*\)", "", t)
    t = re.sub(r"[\s\u3000・、。,.!！?？「」『』\"'\-–—:/／|｜]+", "", t)
    return t[:45]


def is_non_news_noise(title: str, origin_source: str = "") -> bool:
    if origin_source and BLOCKED_ORIGIN_SOURCES_RE.search(origin_source):
        return True
    if GLOBAL_NON_NEWS_TITLE_RE.search(title):
        return True
    if len(re.findall(r"[#＃]\S+", title)) >= 2:
        return True
    return False


def parse_timestamp(raw: str) -> int:
    if not raw:
        return 0
    raw = raw.strip()
    try:
        dt = email.utils.parsedate_to_datetime(raw)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    except Exception:
        pass
    try:
        iso = raw.replace("Z", "+00:00")
        dt = datetime.fromisoformat(iso)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=JST)
        return int(dt.timestamp() * 1000)
    except Exception:
        return 0


def extract_img_from_html(text: str) -> str:
    if not text:
        return ""
    m = re.search(r'<img[^>]+src=["\']([^"\']+)["\']', text, re.IGNORECASE)
    if not m:
        return ""
    u = html.unescape(m.group(1)).strip()
    return u if u.startswith(("http://", "https://")) else ""


def extract_thumb_from_node(node: ET.Element) -> str:
    for child in node:
        lname = local_name(child.tag).lower()
        if lname == "thumbnail":
            u = (child.attrib.get("url") or "").strip()
            if u.startswith(("http://", "https://")):
                return u
        elif lname == "content":
            u = (child.attrib.get("url") or "").strip()
            medium = (child.attrib.get("medium") or "").lower()
            ctype = (child.attrib.get("type") or "").lower()
            if u.startswith(("http://", "https://")) and (
                medium == "image"
                or ctype.startswith("image/")
                or re.search(r"\.(jpe?g|png|webp)(\?|$)", u, re.IGNORECASE)
            ):
                return u
        elif lname == "enclosure":
            u = (child.attrib.get("url") or "").strip()
            ctype = (child.attrib.get("type") or "").lower()
            if u.startswith(("http://", "https://")) and (
                ctype.startswith("image/")
                or re.search(r"\.(jpe?g|png|webp)(\?|$)", u, re.IGNORECASE)
            ):
                return u

    for child in node:
        lname = local_name(child.tag).lower()
        if lname in ("description", "encoded", "summary", "content") and child.text:
            img = extract_img_from_html(child.text)
            if img:
                return img
    return ""


def fetch_og_image(article_url: str) -> str:
    if not article_url or "news.google.com" in article_url:
        return ""
    try:
        req = urllib.request.Request(
            article_url,
            headers={"User-Agent": USER_AGENT, "Accept": "text/html"},
        )
        with urllib.request.urlopen(req, timeout=4) as res:
            chunk = res.read(45000).decode("utf-8", errors="ignore")
        patterns = [
            r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)["\']',
            r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:image["\']',
            r'<meta[^>]+name=["\']twitter:image["\'][^>]+content=["\']([^"\']+)["\']',
        ]
        for pat in patterns:
            m = re.search(pat, chunk, re.IGNORECASE)
            if m:
                u = html.unescape(m.group(1)).strip()
                if u.startswith(("http://", "https://")):
                    return u
    except Exception:
        pass
    return ""


def should_drop_earthquake(title: str) -> bool:
    if "地震" not in title and "震度" not in title:
        return False
    if WEATHER_STATIC_PAGE_RE.search(title):
        return True
    if KANTO_AREA_RE.search(title):
        return False

    norm = title.translate(FULLWIDTH_DIGITS)
    if re.search(r"震度\s*[4-7]", norm) or re.search(r"(?:大津波警報|津波警報|津波注意報)", norm):
        return False
    if re.search(r"震度\s*[1-3]", norm):
        return True
    return False


def should_drop_weather(title: str, allowed_areas: list) -> bool:
    if WEATHER_STATIC_PAGE_RE.search(title):
        return True
    if WEATHER_STATION_RE.search(title):
        areas = allowed_areas or DEFAULT_WEATHER_AREAS
        if not any(area in title for area in areas):
            return True
    return False


def filter_and_tag_traffic(title: str) -> list:
    if TRAFFIC_NOISE_RE.search(title):
        return []
    if not TRAFFIC_KEYWORDS_RE.search(title):
        return []

    area_tags = []
    for label, pattern in TRAFFIC_AREA_RULES:
        if pattern.search(title):
            area_tags.append(label)

    has_ibaraki = bool(area_tags) or bool(IBARAKI_SCOPE_RE.search(title))

    if OUT_OF_AREA_RE.search(title) and not has_ibaraki:
        return []
    if not has_ibaraki:
        return []

    if TRAFFIC_HIGHWAY_RE.search(title):
        area_tags.append("高速・国道")

    return area_tags if area_tags else ["茨城"]


def parse_feed(xml_bytes: bytes, source: dict, feed_url: str = "") -> list:
    text = xml_bytes.decode("utf-8", errors="replace")
    text = re.sub(r"[\x00-\x08\x0B\x0C\x0E-\x1F]", "", text)
    root = ET.fromstring(text.encode("utf-8"))

    nodes = [el for el in root.iter() if local_name(el.tag) == "item"]
    is_atom = False
    if not nodes:
        nodes = [el for el in root.iter() if local_name(el.tag) == "entry"]
        is_atom = True

    limit = int(source.get("limit", 50))
    category = source.get("category", "domestic")
    require_ibaraki_title = bool(source.get("require_ibaraki_title", False))
    require_raw_title_match = source.get("require_raw_title_match", "")
    weather_areas = source.get("weather_areas", DEFAULT_WEATHER_AREAS)
    is_direct_official_social = "bsky.app/" in feed_url

    items = []

    for node in nodes:
        title_raw = ""
        desc_raw = ""
        link = ""
        date_raw = ""
        origin_source = ""

        for child in node:
            lname = local_name(child.tag).lower()
            if lname == "title" and not title_raw:
                title_raw = (child.text or "").strip()
            elif lname in ("description", "summary") and not desc_raw:
                desc_raw = (child.text or "").strip()
            elif lname == "link" and not link:
                if is_atom:
                    href = (child.attrib.get("href") or "").strip()
                    link = href or (child.text or "").strip()
                else:
                    link = (child.text or "").strip()
            elif lname in ("pubdate", "date", "published", "updated") and not date_raw:
                date_raw = (child.text or "").strip()
            elif lname == "source" and not origin_source:
                origin_source = (child.text or "").strip()

        if not title_raw and desc_raw:
            first_line = desc_raw.splitlines()[0].strip()
            title_raw = first_line or desc_raw

        if require_raw_title_match and not is_direct_official_social:
            if require_raw_title_match not in title_raw:
                continue

        title = clean_title(title_raw)
        if not title or not link:
            continue

        if is_non_news_noise(title, origin_source):
            continue
        if should_drop_earthquake(title):
            continue
        if category == "weather" and should_drop_weather(title, weather_areas):
            continue
        if require_ibaraki_title and not IBARAKI_SCOPE_RE.search(title):
            continue

        areas = None
        if category == "traffic":
            areas = filter_and_tag_traffic(title)
            if not areas:
                continue

        ts = parse_timestamp(date_raw)
        thumb = extract_thumb_from_node(node)

        item = {
            "title": title,
            "link": link,
            "ts": ts,
            "thumb": thumb,
            "sourceId": source["id"],
            "sourceName": source["name"],
            "sourceColor": source["color"],
            "category": category,
        }
        if areas is not None:
            item["areas"] = areas
        items.append(item)

    items.sort(key=lambda x: x["ts"], reverse=True)
    deduped_source = []
    seen_titles = set()
    for it in items:
        tkey = normalize_title_key(it["title"])
        if tkey and tkey in seen_titles:
            continue
        if tkey:
            seen_titles.add(tkey)
        deduped_source.append(it)
        if len(deduped_source) >= limit:
            break

    return deduped_source


def format_err(e: Exception) -> str:
    if isinstance(e, urllib.error.HTTPError):
        return f"HTTP{e.code}"
    return type(e).__name__


def fetch_source(source: dict, old_thumb_map: dict) -> tuple:
    urls = [source["url"]]
    if source.get("fallback_urls"):
        urls.extend(source["fallback_urls"])
    elif source.get("fallback_url"):
        urls.append(source["fallback_url"])

    errors = []
    used_label = ""
    items = []

    for idx, u in enumerate(urls):
        label = "primary" if idx == 0 else f"fallback{idx}"
        try:
            raw = fetch_url(u, timeout=14, retries=2)
            parsed = parse_feed(raw, source, feed_url=u)
            if parsed:
                items = parsed
                used_label = label
                break
            errors.append(f"{label}:0件")
        except Exception as e:
            errors.append(f"{label}:{format_err(e)}")

    if not items:
        return source["id"], [], {
            "id": source["id"],
            "name": source["name"],
            "category": source.get("category", "domestic"),
            "color": source["color"],
            "ok": False,
            "count": 0,
            "detail": " / ".join(errors),
        }

    # 既存キャッシュからサムネイルを先に戻す（不要なOGP取得を回避）
    for a in items:
        if not a.get("thumb") and a["link"] in old_thumb_map:
            a["thumb"] = old_thumb_map[a["link"]]

    if source.get("fetch_ogp"):
        missing = [a for a in items[:15] if not a.get("thumb") and "news.google.com" not in a["link"]]
        if missing:
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
                fut_map = {ex.submit(fetch_og_image, a["link"]): a for a in missing}
                for fut in concurrent.futures.as_completed(fut_map):
                    img = fut.result()
                    if img:
                        fut_map[fut]["thumb"] = img

    return source["id"], items, {
        "id": source["id"],
        "name": source["name"],
        "category": source.get("category", "domestic"),
        "color": source["color"],
        "ok": True,
        "count": len(items),
        "used_label": used_label,
        "detail": f"{used_label} ({len(items)}件)",
    }


def load_existing_articles() -> list:
    if not os.path.exists(OUTPUT_FILE):
        return []
    try:
        with open(OUTPUT_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data.get("articles", [])
    except Exception:
        return []


def merge_and_prune(sources: list, new_articles: list, existing_articles: list, now_ts_ms: int = None) -> tuple:
    """
    今回取得した記事と過去の蓄積記事を累積マージする。
    ・取得成功した媒体の過去記事も捨てずに残す（7日以内・1媒体あたり最大 MAX_PER_SOURCE 件）
    ・URL重複＆カテゴリ内タイトル重複を除去
    ・最新の設定（色・媒体名・カテゴリ・フィルター）を再適用
    """
    if now_ts_ms is None:
        now_ts_ms = int(time.time() * 1000)

    cutoff_ms = now_ts_ms - MAX_KEEP_DAYS * 86400 * 1000
    source_map = {s["id"]: s for s in sources}

    # 既存記事を最新ルールでクリーニング＆メタ情報同期
    cleaned_old = []
    for a in existing_articles:
        sid = a.get("sourceId", "")
        src = source_map.get(sid)
        if not src:
            continue
        ts = a.get("ts", 0)
        if ts and ts < cutoff_ms:
            continue
        t = clean_title(a.get("title", ""))
        if not t:
            continue
        if is_non_news_noise(t):
            continue
        if should_drop_earthquake(t):
            continue

        cat = src.get("category", "domestic")
        if cat == "weather":
            areas_cfg = src.get("weather_areas", DEFAULT_WEATHER_AREAS)
            if should_drop_weather(t, areas_cfg):
                continue
        if src.get("require_ibaraki_title") and not IBARAKI_SCOPE_RE.search(t):
            continue

        item = {
            "title": t,
            "link": a.get("link", ""),
            "ts": ts,
            "thumb": a.get("thumb", ""),
            "sourceId": sid,
            "sourceName": src["name"],
            "sourceColor": src["color"],
            "category": cat,
        }
        if cat == "traffic":
            areas = filter_and_tag_traffic(t)
            if not areas:
                continue
            item["areas"] = areas
        cleaned_old.append(item)

    # 新着を優先しつつ、同一URLの既存サムネイルを補完
    old_by_link = {a["link"]: a for a in cleaned_old if a.get("link")}
    valid_new = []
    for a in new_articles:
        if a.get("ts") and a["ts"] < cutoff_ms:
            continue
        if not a.get("thumb") and a["link"] in old_by_link and old_by_link[a["link"]].get("thumb"):
            a["thumb"] = old_by_link[a["link"]]["thumb"]
        valid_new.append(a)

    # 媒体ごとに累積マージ（新着優先 → 過去記事）し、各社最大 MAX_PER_SOURCE 件に整理
    combined = valid_new + cleaned_old
    combined.sort(key=lambda x: x.get("ts", 0), reverse=True)

    per_source_counts = {}
    seen_links = set()
    seen_cat_titles = set()
    deduped = []

    for a in combined:
        link = a.get("link", "")
        sid = a.get("sourceId", "")
        if not link or link in seen_links:
            continue

        src = source_map.get(sid)
        max_keep = max(int(src.get("limit", 50)), MAX_PER_SOURCE) if src else MAX_PER_SOURCE
        if per_source_counts.get(sid, 0) >= max_keep:
            continue

        tkey = normalize_title_key(a.get("title", ""))
        cat_tkey = (a.get("category", ""), tkey) if tkey else None
        if cat_tkey and cat_tkey in seen_cat_titles:
            continue

        seen_links.add(link)
        if cat_tkey:
            seen_cat_titles.add(cat_tkey)
        per_source_counts[sid] = per_source_counts.get(sid, 0) + 1
        deduped.append(a)

        if len(deduped) >= MAX_ARTICLES:
            break

    return deduped, per_source_counts


def main():
    with open(SOURCES_FILE, "r", encoding="utf-8") as f:
        sources = json.load(f)

    existing_articles = load_existing_articles()
    old_thumb_map = {a["link"]: a["thumb"] for a in existing_articles if a.get("link") and a.get("thumb")}

    new_articles = []
    source_statuses = {}

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        futures = [executor.submit(fetch_source, src, old_thumb_map) for src in sources]
        for fut in concurrent.futures.as_completed(futures):
            sid, items, status = fut.result()
            source_statuses[sid] = status
            if status["ok"]:
                new_articles.extend(items)

    deduped, per_source_counts = merge_and_prune(sources, new_articles, existing_articles)

    ordered_statuses = []
    for s in sources:
        st = source_statuses.get(s["id"])
        if not st:
            continue
        kept_cnt = per_source_counts.get(s["id"], 0)
        if st["ok"]:
            label = st.pop("used_label", "primary")
            st["detail"] = f"{label} (取得{st['count']}/計{kept_cnt}件)"
        elif kept_cnt > 0:
            st["detail"] = f"{st['detail']} (過去{kept_cnt}件維持)"
        ordered_statuses.append(st)

    now_jst = datetime.now(JST)
    output = {
        "updated_at": now_jst.isoformat(),
        "updated_label": now_jst.strftime("%m/%d %H:%M"),
        "sources": ordered_statuses,
        "articles": deduped,
    }

    with open(OUTPUT_FILE, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, separators=(",", ":"))

    ok_cnt = sum(1 for s in ordered_statuses if s["ok"])
    print(f"Done: {ok_cnt}/{len(ordered_statuses)} sources succeeded, {len(deduped)} articles saved.")


if __name__ == "__main__":
    main()
