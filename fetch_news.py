#!/usr/bin/env python3
"""
MyNews RSS自動収集スクリプト（Python標準ライブラリ完結）
sources.json を読み込み、各媒体のRSS/Atom/RDFを取得して news.json を生成します。
"""

import concurrent.futures
import email.utils
import html
import json
import os
import re
import time
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone, timedelta

SOURCES_FILE = "sources.json"
OUTPUT_FILE = "news.json"
MAX_KEEP_DAYS = 7
MAX_ARTICLES = 600
USER_AGENT = "Mozilla/5.0 (compatible; MyNewsBot/1.0; +https://github.com/)"

JST = timezone(timedelta(hours=9))

# 交通記事のエリア自動タグ付け定義
TRAFFIC_AREA_RULES = [
    ("土浦", ["土浦", "かすみがうら", "石岡", "阿見"]),
    ("水戸", ["水戸", "ひたちなか", "茨城町", "那珂"]),
    ("つくば", ["つくば", "筑波", "牛久", "龍ケ崎"]),
    ("笠間", ["笠間", "友部", "岩間", "桜川"]),
    ("城里", ["城里", "常北", "桂", "七会", "御前山"]),
    ("高速・国道", ["常磐道", "北関東道", "圏央道", "国道6号", "国道50号", "国道123号", "国道355号", "高速"]),
]


def fetch_url(url: str, timeout: int = 12) -> bytes:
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


def local_name(tag: str) -> str:
    return tag.split("}", 1)[-1] if "}" in tag else tag


def clean_title(raw: str) -> str:
    text = html.unescape(raw or "")
    # GoogleニュースRSS末尾の「 - 〇〇新聞」などを除去
    text = re.sub(r"\s+-\s+[^-]+$", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    return text


def parse_timestamp(raw: str) -> int:
    if not raw:
        return 0
    raw = raw.strip()
    # RFC 2822 (pubDate)
    try:
        dt = email.utils.parsedate_to_datetime(raw)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    except Exception:
        pass
    # ISO 8601 (dc:date / published / updated)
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
    # media:thumbnail / media:content / enclosure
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

    # description / encoded 内の <img>
    for child in node:
        lname = local_name(child.tag).lower()
        if lname in ("description", "encoded", "summary", "content") and child.text:
            img = extract_img_from_html(child.text)
            if img:
                return img
    return ""


def fetch_og_image(article_url: str) -> str:
    """公式RSS記事のHTML先頭から og:image を軽量抽出（GoogleニュースURLは対象外）"""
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


def detect_traffic_areas(title: str) -> list:
    tags = []
    for label, keywords in TRAFFIC_AREA_RULES:
        if any(kw in title for kw in keywords):
            tags.append(label)
    return tags if tags else ["その他茨城"]


def parse_feed(xml_bytes: bytes, source: dict) -> list:
    # 制御文字の混入対策
    text = xml_bytes.decode("utf-8", errors="replace")
    text = re.sub(r"[\x00-\x08\x0B\x0C\x0E-\x1F]", "", text)
    root = ET.fromstring(text.encode("utf-8"))

    # RSS 2.0 / RSS 1.0 (RDF) の item、または Atom の entry を探索
    nodes = [el for el in root.iter() if local_name(el.tag) == "item"]
    is_atom = False
    if not nodes:
        nodes = [el for el in root.iter() if local_name(el.tag) == "entry"]
        is_atom = True

    limit = int(source.get("limit", 20))
    items = []

    for node in nodes[:limit]:
        title_raw = ""
        link = ""
        date_raw = ""

        for child in node:
            lname = local_name(child.tag).lower()
            if lname == "title" and not title_raw:
                title_raw = (child.text or "").strip()
            elif lname == "link" and not link:
                if is_atom:
                    href = (child.attrib.get("href") or "").strip()
                    link = href or (child.text or "").strip()
                else:
                    link = (child.text or "").strip()
            elif lname in ("pubdate", "date", "published", "updated") and not date_raw:
                date_raw = (child.text or "").strip()

        title = clean_title(title_raw)
        if not title or not link:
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
            "category": source.get("category", "domestic"),
        }
        if item["category"] == "traffic":
            item["areas"] = detect_traffic_areas(title)
        items.append(item)

    return items


def fetch_source(source: dict) -> tuple:
    urls = [source["url"]]
    if source.get("fallback_url"):
        urls.append(source["fallback_url"])

    errors = []
    used_url = ""
    items = []

    for idx, u in enumerate(urls):
        try:
            raw = fetch_url(u, timeout=14)
            parsed = parse_feed(raw, source)
            if parsed:
                items = parsed
                used_url = "primary" if idx == 0 else "fallback"
                break
            errors.append(f"{'primary' if idx == 0 else 'fallback'}:0件")
        except Exception as e:
            errors.append(f"{'primary' if idx == 0 else 'fallback'}:{type(e).__name__}")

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

    # サムネイル未取得の公式RSS記事のみ、先頭10件まで og:image を軽量補完
    if source.get("fetch_ogp"):
        missing = [a for a in items[:10] if not a.get("thumb") and "news.google.com" not in a["link"]]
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
        "detail": f"{used_url} ({len(items)}件)",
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


def main():
    with open(SOURCES_FILE, "r", encoding="utf-8") as f:
        sources = json.load(f)

    existing_articles = load_existing_articles()
    # 既存のサムネイルキャッシュを引き継いでOGP取得を節約
    old_thumb_map = {a["link"]: a["thumb"] for a in existing_articles if a.get("link") and a.get("thumb")}

    succeeded_ids = set()
    new_articles = []
    source_statuses = {}

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as executor:
        futures = [executor.submit(fetch_source, src) for src in sources]
        for fut in concurrent.futures.as_completed(futures):
            sid, items, status = fut.result()
            source_statuses[sid] = status
            if status["ok"]:
                succeeded_ids.add(sid)
                for a in items:
                    if not a.get("thumb") and a["link"] in old_thumb_map:
                        a["thumb"] = old_thumb_map[a["link"]]
                new_articles.extend(items)

    # sources.json の並び順でステータスを整列
    ordered_statuses = [source_statuses[s["id"]] for s in sources if s["id"] in source_statuses]

    # 今回失敗した媒体は前回の記事を維持（7日以内のみ）
    cutoff_ms = int((time.time() - MAX_KEEP_DAYS * 86400) * 1000)
    valid_source_ids = {s["id"] for s in sources}
    kept_old = [
        a for a in existing_articles
        if a.get("sourceId") in valid_source_ids
        and a.get("sourceId") not in succeeded_ids
        and (not a.get("ts") or a["ts"] >= cutoff_ms)
    ]

    merged = [a for a in (new_articles + kept_old) if not a.get("ts") or a["ts"] >= cutoff_ms]

    # URL重複除去＆新着順ソート
    seen = set()
    deduped = []
    for a in sorted(merged, key=lambda x: x.get("ts", 0), reverse=True):
        link = a.get("link", "")
        if not link or link in seen:
            continue
        seen.add(link)
        deduped.append(a)
        if len(deduped) >= MAX_ARTICLES:
            break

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
