"""
Bhai SEO - Leads & Email Generation Tool
Upload scraped lead sheets -> the tool finds emails, owner names, business type, region,
an SEO score and a real observation for each business (with the source of every finding),
removes repeats and leads with no website/email, optionally writes personalised emails from
your own templates ({placeholders}), and exports to CSV, Excel, Google Sheets, PDF, JSON
or copy-paste.
"""

import base64
import functools
import io
import json
import re
import zlib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from urllib.parse import unquote, urljoin, urlparse
from xml.sax.saxutils import escape as xml_escape

import pandas as pd
import requests
import streamlit as st
import urllib3
from bs4 import BeautifulSoup

urllib3.disable_warnings()

# =====================================================================
# BRAND
# =====================================================================
BRAND = "Bhai SEO"
BRAND_SITE = "https://bhaiseo.com/"
BRAND_EMAIL = "thebhaiseo@gmail.com"
NAVY, CREAM, GOLD = "#0B1F3A", "#F7F2E8", "#B8924A"

# =====================================================================
# CRAWLER SETTINGS
# =====================================================================
HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
    "Accept-Language": "en",
}

HEADERS_ALT = dict(HEADERS, **{
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Referer": "https://www.google.com/", "Upgrade-Insecure-Requests": "1"})

LINK_KEYWORDS = ("contact", "about", "team", "our-story", "who-we-are", "meet", "owner")
FALLBACK_PATHS = ("/contact", "/contact-us", "/about", "/about-us", "/our-team", "/team")

SOCIAL_HOSTS = (
    "facebook.com", "instagram.com", "linkedin.com", "google.com", "goo.gl",
    "youtube.com", "tiktok.com", "twitter.com", "x.com", "hipages.com.au",
    "oneflare.com.au", "yellowpages.com.au", "truelocal.com.au", "yelp.com",
)

FREE_MAIL = {
    "gmail.com", "googlemail.com", "outlook.com", "hotmail.com", "live.com", "msn.com",
    "yahoo.com", "ymail.com", "icloud.com", "me.com", "proton.me", "protonmail.com",
    "aol.com", "gmx.com", "outlook.com.au", "hotmail.com.au", "yahoo.com.au",
    "live.com.au", "bigpond.com", "bigpond.net.au", "optusnet.com.au", "tpg.com.au",
    "iinet.net.au", "westnet.com.au", "internode.on.net", "hotmail.co.uk",
    "yahoo.co.uk", "outlook.co.uk", "btinternet.com", "sky.com", "rogers.com",
    "shaw.ca", "sympatico.ca", "bell.net", "telus.net",
}

# =====================================================================
# EMAIL + NAME EXTRACTION
# =====================================================================
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}")
JUNK_EMAIL_PARTS = (
    "sentry", "wixpress", "example.", "domain.com", "yourdomain", "email.com",
    "godaddy", "schema.org", "wordpress.", "yoursite", "test@", "you@", "name@",
    "user@", "@google.", "@gstatic.", "@facebook.", "@instagram.", "@wix.",
    "@squarespace.", "@cloudflare.", "@hubspot.", "@mailchimp.", "@shopify.",
    "@w3.org", "@apple.", "@microsoft.", "@yelp.", "@2x",
    ".png", ".jpg", ".jpeg", ".gif", ".svg", ".webp", ".css", ".js",
)

ROLE = (r"(?i:owner(?:\s*(?:/|&|and)\s*operator)?|co-?founder|founder|"
        r"founding\s+(?:attorney|partner|lawyer|member)|managing\s+(?:director|attorney|partner|principal)|"
        r"principal(?:\s+(?:attorney|lawyer|partner))?|director|proprietor|president|ceo)")
TOKEN = r"(?:O['’][A-Z][a-z]+|[A-Z][a-z]+(?:[A-Z][a-z]+)?(?:[\-][A-Z][a-z]+)?)"
NAME = r"(" + TOKEN + r"(?:\s" + TOKEN + r"){1,3})"
NAME_PATTERNS = [
    re.compile(ROLE + r"\s*[:\-–—|]\s*" + NAME),
    re.compile(NAME + r"\s*[,\-–—|(]\s*" + ROLE),
    re.compile(r"(?i:founded|owned|started|established|run|operated|led)\s+(?i:and\s+operated\s+)?(?i:by)\s+" + NAME),
    re.compile(r"(?i:owner\s+is|founder\s+is)\s+" + NAME),
    re.compile(r"(?i:\bowner|co-?founder|\bfounder|managing\s+(?:partner|attorney)|principal\s+attorney|"
               r"founding\s+(?:attorney|partner))\s+" + NAME),
]
NAME_STOPWORDS = {
    "meet", "hi", "hello", "about", "contact", "our", "the", "team", "by", "from",
    "your", "we", "us", "call", "email", "mr", "mrs", "ms", "dr", "licensed",
    "family", "owned", "operated", "local", "founded", "managing", "director",
    "owner", "founder", "ceo", "president", "and", "of", "at", "with", "led",
    "co", "pc", "pllc", "llp", "esq", "jr", "sr", "ii", "iii", "dds", "dmd", "md", "phd", "cpa",
    "attorney", "lawyer", "principal", "partner", "founding",
    "consultation", "consultations", "today", "now", "schedule", "book", "practice", "areas", "our",
}
NAME_BLACKLIST = {
    "roofing", "roof", "roofs", "services", "service", "company", "contractors",
    "contractor", "construction", "home", "homes", "repair", "repairs", "restoration",
    "solutions", "group", "limited", "ltd", "inc", "llc", "pty", "pty.", "builders",
    "building", "maintenance", "installation", "replacement", "commercial",
    "residential", "free", "quote", "estimate", "get", "read", "more", "years",
    "experience", "quality", "best", "top", "north", "south", "east", "west",
    "new", "old", "united", "kingdom", "states", "australia", "canada", "qatar",
    "street", "road", "avenue", "terms", "privacy", "policy", "all", "rights",
    "reserved", "copyright", "gutters", "guttering", "metal", "tile", "tiles",
    "slate", "flat", "pitched", "emergency", "specialists", "specialist",
    "experts", "expert", "professional", "trusted", "premier", "reliable",
    "professionals", "who", "care", "bio", "shield", "plumbing", "plumbers",
    "gutter", "guard", "clean", "coat", "painting", "electrical", "air",
    "conditioning", "australian", "sydney", "melbourne", "brisbane", "perth",
    "pro", "central", "wide", "skyline",
    "law", "legal", "firm", "office", "offices", "attorneys", "lawyers", "associates", "partners",
    "immigration", "injury", "clinic", "dental", "dentistry", "medical", "health", "center", "centre",
    "institute", "academy", "studio", "salon", "spa", "restaurant", "cafe", "bank", "insurance",
    "realty", "properties", "consulting", "consultants", "agency", "marketing", "design", "digital",
    "tech", "technologies", "systems", "international", "global", "national", "american", "america",
    "college", "school", "hospital", "city", "county", "state", "angeles",
}

# =====================================================================
# BUSINESS TYPE
# =====================================================================
TYPE_KEYWORDS = {
    # ---- home & trade services
    "Roofing": ["roof", "roofing", "roofer", "roofers", "re-roof", "reroof", "colorbond",
                "roof tile", "roof restoration", "roof repair", "metal roof", "slate roof"],
    "Plumbing": ["plumb", "plumber", "plumbers", "plumbing", "hot water", "blocked drain",
                 "drainage", "gas fitting", "gasfitting"],
    "Electrical": ["electric", "electrician", "electricians", "electrical", "switchboard", "wiring"],
    "Gutters & Downpipes": ["gutter", "guttering", "downpipe", "fascia", "leaf guard", "gutter guard"],
    "Air Conditioning & HVAC": ["air conditioning", "aircon", "hvac", "heating and cooling",
                                "refrigeration", "ducted"],
    "Solar": ["solar", "photovoltaic", "battery storage"],
    "Building & Construction": ["builder", "builders", "building", "construction", "renovation",
                                "renovations", "carpentry", "carpenter", "extension", "remodel",
                                "general contractor"],
    "Painting": ["painter", "painters", "painting"],
    "Cleaning": ["cleaning", "cleaner", "cleaners", "pressure wash", "pressure cleaning", "janitorial"],
    "Landscaping & Fencing": ["landscap", "garden", "fencing", "fence", "paving", "concreting", "turf"],
    "Tree Services": ["tree removal", "tree service", "arborist", "tree lopping", "stump"],
    "Pest Control": ["pest", "termite", "exterminat"],
    "Flooring & Tiling": ["tiler", "tilers", "tiling", "flooring", "carpet"],
    "Waterproofing": ["waterproof"],
    "Insulation": ["insulation"],
    "Locksmith": ["locksmith"],
    "Moving & Storage": ["removalist", "moving company", "movers", "self storage", "storage unit"],
    "Pool Services": ["swimming pool", "pool builder", "pool cleaning", "pool service"],
    "Windows, Doors & Blinds": ["window", "glazing", "shutters", "blinds", "curtain", "garage door"],
    "Kitchens & Bathrooms": ["kitchen", "bathroom", "cabinet", "joinery", "vanity"],
    "Security Systems": ["security system", "alarm", "cctv", "surveillance"],
    "Appliance Repair": ["appliance repair", "washing machine repair", "fridge repair"],
    "Handyman": ["handyman", "odd jobs"],
    # ---- legal
    "Immigration Law": ["immigration", "visa", "green card", "asylum", "naturalization",
                        "naturalisation", "deportation", "citizenship", "uscis"],
    "Family Law": ["family law", "divorce", "child custody", "custody", "child support"],
    "Criminal Defense Law": ["criminal defense", "criminal defence", "dui", "dwi", "defense attorney",
                             "criminal lawyer"],
    "Personal Injury Law": ["personal injury", "car accident", "truck accident", "slip and fall",
                            "wrongful death", "injury lawyer"],
    "Estate Planning & Probate Law": ["estate planning", "probate", "living trust", "wills and trusts",
                                      "trust attorney", "estate lawyer"],
    "Bankruptcy Law": ["bankruptcy", "debt relief"],
    "Employment Law": ["employment law", "wrongful termination", "workers compensation",
                       "workers' compensation", "employment lawyer"],
    "Real Estate Law": ["real estate attorney", "real estate law", "landlord tenant", "conveyanc"],
    "Business & Corporate Law": ["business law", "corporate law", "business attorney", "contract law",
                                 "commercial law"],
    "Intellectual Property Law": ["trademark", "patent", "copyright attorney", "intellectual property"],
    "Tax Law": ["tax attorney", "tax law", "tax lawyer"],
    "General Law Firm": ["law firm", "law office", "law offices", "attorney", "attorneys", "lawyer",
                         "lawyers", "solicitor", "solicitors", "barrister", "legal services", "advocate"],
    "Migration Agent / Consultant": ["migration agent", "immigration consultant", "visa consultant",
                                     "migration consultant", "migration services"],
    # ---- health & wellbeing
    "Dental": ["dentist", "dentistry", "dental", "orthodont", "implant dentist"],
    "Medical Clinic": ["medical clinic", "physician", "doctor", "primary care", "urgent care",
                       "family medicine", "gp clinic", "medical centre", "medical center"],
    "Chiropractic": ["chiropract"],
    "Physiotherapy": ["physiotherap", "physical therapy", "sports injury clinic"],
    "Mental Health": ["therapist", "counselling", "counseling", "psycholog", "psychiatr", "mental health"],
    "Cosmetic & Med Spa": ["dermatolog", "botox", "cosmetic surgery", "medspa", "med spa", "aesthetic clinic"],
    "Optometry": ["optometr", "eye care", "optician", "eye clinic"],
    "Veterinary": ["veterinar", "vet clinic", "animal hospital", "pet clinic"],
    "Pharmacy": ["pharmacy", "chemist"],
    "Home & Aged Care": ["home care", "caregiver", "aged care", "senior care", "disability support"],
    "Hair Salon & Barber": ["hair salon", "hairdresser", "barber", "hair studio"],
    "Beauty Salon & Spa": ["beauty salon", "nail salon", "day spa", "massage", "waxing", "lash",
                           "skincare clinic", "facial"],
    "Fitness & Gym": ["gym", "fitness", "personal trainer", "crossfit", "yoga", "pilates", "martial arts"],
    # ---- food, hospitality, travel, events
    "Restaurant & Cafe": ["restaurant", "cafe", "café", "bistro", "pizzeria", "grill", "diner",
                          "eatery", "coffee shop"],
    "Catering": ["catering", "caterer"],
    "Bakery": ["bakery", "patisserie"],
    "Hotel & Accommodation": ["hotel", "motel", "resort", "bed and breakfast", "guest house", "hostel"],
    "Bar, Brewery & Winery": ["brewery", "winery", "distillery", "taproom", "cellar door"],
    "Travel & Tours": ["travel agency", "travel agent", "tour operator", "tours", "holiday packages"],
    "Weddings & Events": ["wedding planner", "event planning", "event hire", "party hire", "wedding venue",
                          "event venue"],
    "Photography & Video": ["photograph", "videograph", "wedding photo"],
    # ---- automotive & transport
    "Auto Repair": ["auto repair", "mechanic", "car repair", "automotive", "tyre", "brake service",
                    "auto body", "collision repair"],
    "Car Dealership": ["car dealer", "dealership", "used cars", "pre-owned"],
    "Car Detailing & Wash": ["detailing", "car wash", "window tint"],
    "Towing": ["towing", "tow truck"],
    "Transport & Logistics": ["freight", "logistics", "courier", "trucking", "haulage", "shipping company"],
    # ---- money & property
    "Real Estate": ["real estate", "realtor", "property management", "estate agent", "realty"],
    "Mortgage & Lending": ["mortgage", "loan", "lending", "credit union"],
    "Accounting & Tax": ["accountant", "accounting", "bookkeep", "cpa", "tax return", "tax preparation"],
    "Financial Planning": ["financial adviser", "financial advisor", "financial planning",
                           "wealth management", "investment"],
    "Insurance": ["insurance", "insurer"],
    # ---- professional & digital
    "Marketing & Advertising": ["marketing agency", "digital marketing", "advertising", "seo agency",
                                "branding agency"],
    "Web Design & IT": ["web design", "web development", "it support", "managed it", "software development",
                        "app development", "cyber security"],
    "Architecture & Design": ["architect", "interior design", "interior designer", "landscape architect"],
    "Engineering & Surveying": ["engineering", "surveyor", "surveying"],
    "Recruitment & Staffing": ["recruitment", "staffing", "recruiter", "employment agency"],
    "Consulting": ["consulting", "consultancy", "consultant"],
    "Printing & Signage": ["printing", "signage", "print shop", "screen print"],
    "Translation": ["translation", "translator", "interpreting"],
    "Education & Tutoring": ["tutor", "tutoring", "academy", "college", "coaching", "learning centre",
                             "learning center", "training course"],
    "Childcare": ["childcare", "child care", "daycare", "preschool", "nursery school", "kindergarten"],
    # ---- retail, community, industry
    "Pet Services": ["pet grooming", "dog training", "kennel", "pet boarding", "dog groom"],
    "Funeral Services": ["funeral", "cremation", "memorial"],
    "Retail Store": ["boutique", "retail store", "shop online", "furniture", "jewel", "florist", "flowers"],
    "Manufacturing & Industrial": ["manufactur", "fabrication", "industrial supplies", "machining"],
    "Agriculture": ["farm", "agricultur", "grower", "livestock"],
    "Non-profit & Community": ["charity", "non-profit", "nonprofit", "foundation", "church", "ministry"],
}
TYPE_WEIGHT = {"General Law Firm": 0.6, "Consulting": 0.6, "Retail Store": 0.6}
TYPE_PATTERNS = {
    t: [re.compile(r"\b" + re.escape(k)) for k in kws] for t, kws in TYPE_KEYWORDS.items()
}

SCHEMA_LABELS = {
    "attorney": "General Law Firm", "legalservice": "General Law Firm", "notary": "General Law Firm",
    "dentist": "Dental", "physician": "Medical Clinic", "medicalclinic": "Medical Clinic",
    "plumber": "Plumbing", "electrician": "Electrical", "roofingcontractor": "Roofing",
    "hvacbusiness": "Air Conditioning & HVAC", "autorepair": "Auto Repair",
    "beautysalon": "Beauty Salon & Spa", "hairsalon": "Hair Salon & Barber",
    "restaurant": "Restaurant & Cafe", "cafeorcoffeeshop": "Restaurant & Cafe",
    "realestateagent": "Real Estate", "accountingservice": "Accounting & Tax",
    "financialservice": "Financial Planning", "insuranceagency": "Insurance",
    "travelagency": "Travel & Tours", "veterinarycare": "Veterinary", "childcare": "Childcare",
    "school": "Education & Tutoring", "healthclub": "Fitness & Gym",
    "sportsactivitylocation": "Fitness & Gym", "locksmith": "Locksmith",
    "movingcompany": "Moving & Storage", "generalcontractor": "Building & Construction",
    "homeandconstructionbusiness": "Building & Construction", "housepainter": "Painting",
    "autodealer": "Car Dealership", "hotel": "Hotel & Accommodation",
}
GENERIC_SCHEMA = {
    "localbusiness", "organization", "website", "webpage", "webpageelement", "breadcrumblist", "person",
    "place", "thing", "professionalservice", "store", "corporation", "imageobject", "searchaction",
    "sitenavigationelement", "wpheader", "wpfooter", "offer", "product", "service", "contactpoint",
    "postaladdress", "geocoordinates", "openinghoursspecification", "aggregaterating", "review",
    "blogposting", "article", "faqpage", "question", "answer", "listitem", "itemlist", "readaction",
    "entrypoint", "collectionpage", "aboutpage", "contactpage", "videoobject", "brand", "city", "state",
    "country", "administrativearea", "monetaryamount", "rating", "language", "audience", "linkaction",
    "potentialaction", "mapaction", "imagegallery", "blog", "newsarticle", "sitenavigationelement",
}

STOP = set("""
a an and are as at be been by for from has have home i if in into is it its of on or our out so than that
the their them then there these they this those to up us was we were what when where which who will with
you your yours welcome about contact services service company best top quality free quote quotes call near
official website site page click here learn more read get started today new all any most one two three four
five first second professional professionals experienced expert experts trusted local family owned operated
licensed insured since years year serving provide provides providing offer offers offering help helps helping
team staff work works working customer customers client clients support solutions solution group llc inc ltd
pty corp limited privacy policy terms conditions rights reserved copyright menu navigation skip content
blog news gallery faq reviews testimonials request book online appointment schedule consultation consultations
affordable reliable friendly dedicated leading premier award winning why choose make sure need needs want
every just also can how very much many well like using use used over both each other such only while after
before during without within across around through between under again further once here
""".split())


def camel_split(s):
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", s).strip()


def infer_niche(name_text, meta_text, body_text, region):
    """Best guess for niches that are not in the list: the words the site itself uses most."""
    region_words = set(re.findall(r"[a-z]+", (region or "").lower()))
    name_words = set(re.findall(r"[a-z]{4,}", (name_text or "").lower()))
    scores = Counter()
    # (text, points per mention, most mentions counted): stops one repeated word from swamping the rest
    for text, weight, cap in ((name_text, 0.5, 2), (meta_text, 3.0, 4), (body_text[:6000], 0.5, 6)):
        seen = Counter()
        for w in re.findall(r"[a-z][a-z'\-]{3,}", (text or "").lower()):
            w = w.strip("'-")
            if len(w) < 4 or w in STOP or w in region_words:
                continue
            seen[w] += 1
        for w, n in seen.items():
            scores[w] += weight * min(n, cap) * (0.5 if w in name_words and weight > 0.5 else 1.0)
    if not scores:
        return ""
    ranked = [w for w, sc in scores.most_common(4) if sc >= 5]
    if not ranked:
        return ""
    first = ranked[0]
    phrase = first
    meta_l = (meta_text or "").lower()
    for other in ranked[1:]:
        if re.search(rf"\b{re.escape(first)}\s+{re.escape(other)}\b", meta_l):
            phrase = f"{first} {other}"
            break
        if re.search(rf"\b{re.escape(other)}\s+{re.escape(first)}\b", meta_l):
            phrase = f"{other} {first}"
            break
    return phrase.title()


def classify_type(name_text, meta_text, body_text, schema_types=(), region=""):
    """Returns (type, where_the_evidence_came_from). Works for any niche."""
    schema_label, schema_raw = "", ""
    for t in schema_types:
        low = t.lower()
        if low in GENERIC_SCHEMA:
            continue
        schema_raw = t
        schema_label = SCHEMA_LABELS.get(low) or camel_split(t)
        break
    extra = f" . {schema_label}" if schema_label else ""
    name_l, meta_l, body_l = name_text.lower(), (meta_text + extra).lower(), body_text.lower()
    labels = ["Business name or category in your sheet", "Website title and headings", "Website text"]
    for general_pass in (False, True):
        best, best_total, best_parts = "", 0, (0, 0, 0)
        for t, pats in TYPE_PATTERNS.items():
            if (t in TYPE_WEIGHT) != general_pass:
                continue
            n = m = b = 0
            for p in pats:
                if p.search(name_l):
                    n += 6
                if p.search(meta_l):
                    m += 3
                b += min(len(p.findall(body_l)), 6) * 0.5
            total = n + m + b
            if total > best_total:
                best, best_total, best_parts = t, total, (n, m, b)
        if best and best_total >= 3:
            return best, labels[best_parts.index(max(best_parts))]
    if schema_label:
        return schema_label, f"Website structured data (type: {schema_raw})"
    phrase = infer_niche(name_text, meta_text, body_text, region)
    if phrase:
        return f"Other: {phrase}", "Website title, headings and description (best guess, please check)"
    return "Unknown", ""


def schema_types(blocks):
    out = []

    def walk(node):
        if isinstance(node, list):
            for n in node:
                walk(n)
        elif isinstance(node, dict):
            t = node.get("@type")
            for x in (t if isinstance(t, list) else [t]):
                if isinstance(x, str) and x not in out:
                    out.append(x)
            for v in node.values():
                if isinstance(v, (dict, list)):
                    walk(v)

    for b in blocks:
        walk(b)
    return out


def search_phrase(btype):
    """How a customer would search for this kind of business (used inside observations)."""
    if btype in TRADE:
        return TRADE[btype][1]
    if btype.startswith("Other:"):
        return btype[6:].strip().lower()
    if btype and btype != "Unknown":
        return btype.lower()
    return ""


def svc_keywords(btype):
    if btype in TRADE:
        return TRADE[btype][0]
    kws = TYPE_KEYWORDS.get(btype)
    if kws:
        return [re.sub(r"[^a-z ]", "", k.lower()) for k in kws if len(k) >= 5][:12]
    return []


# =====================================================================
# REGION
# =====================================================================
REGIONS = [
    ("Sydney, NSW", "AU", ["sydney", "parramatta", "penrith", "blacktown", "campbelltown", "hornsby",
                           "the hills district", "hills district", "northern beaches", "north shore",
                           "inner west", "sutherland shire", "st george", "eastern suburbs",
                           "bankstown", "castle hill", "baulkham hills", "chatswood", "cronulla",
                           "western sydney", "south west sydney", "north west sydney"], False),
    ("Sydney, NSW", "AU", ["liverpool"], True),
    ("Newcastle, NSW", "AU", ["newcastle", "lake macquarie", "maitland", "hunter valley"], True),
    ("Central Coast, NSW", "AU", ["central coast", "gosford", "wyong"], False),
    ("Wollongong, NSW", "AU", ["wollongong", "illawarra", "shellharbour"], False),
    ("Blue Mountains, NSW", "AU", ["blue mountains", "katoomba"], False),
    ("Melbourne, VIC", "AU", ["melbourne", "geelong", "dandenong", "frankston", "mornington peninsula"], False),
    ("Brisbane, QLD", "AU", ["brisbane", "ipswich", "logan", "moreton bay", "redcliffe"], False),
    ("Gold Coast, QLD", "AU", ["gold coast", "tweed heads"], False),
    ("Sunshine Coast, QLD", "AU", ["sunshine coast", "maroochydore", "caloundra"], False),
    ("Perth, WA", "AU", ["perth", "fremantle", "joondalup", "mandurah"], True),
    ("Adelaide, SA", "AU", ["adelaide"], False),
    ("Canberra, ACT", "AU", ["canberra", "queanbeyan"], False),
    ("Hobart, TAS", "AU", ["hobart", "launceston"], False),
    ("Darwin, NT", "AU", ["darwin"], False),
    ("London, UK", "UK", ["london"], False),
    ("Manchester, UK", "UK", ["manchester"], False),
    ("Birmingham, UK", "UK", ["birmingham"], False),
    ("Leeds, UK", "UK", ["leeds"], False),
    ("Liverpool, UK", "UK", ["liverpool"], True),
    ("Bristol, UK", "UK", ["bristol"], False),
    ("Sheffield, UK", "UK", ["sheffield"], False),
    ("Glasgow, UK", "UK", ["glasgow"], False),
    ("Edinburgh, UK", "UK", ["edinburgh"], False),
    ("Cardiff, UK", "UK", ["cardiff"], False),
    ("Newcastle, UK", "UK", ["newcastle upon tyne", "newcastle"], True),
    ("Nottingham, UK", "UK", ["nottingham"], False),
    ("Leicester, UK", "UK", ["leicester"], False),
    ("Southampton, UK", "UK", ["southampton"], False),
    ("Brighton, UK", "UK", ["brighton"], False),
    ("Toronto, ON", "CA", ["toronto", "mississauga", "brampton", "scarborough"], False),
    ("Vancouver, BC", "CA", ["vancouver", "surrey", "burnaby", "richmond bc"], False),
    ("Calgary, AB", "CA", ["calgary"], False),
    ("Edmonton, AB", "CA", ["edmonton"], False),
    ("Ottawa, ON", "CA", ["ottawa"], False),
    ("Montreal, QC", "CA", ["montreal", "montréal"], False),
    ("Winnipeg, MB", "CA", ["winnipeg"], False),
    ("Hamilton, ON", "CA", ["hamilton"], True),
    ("Halifax, NS", "CA", ["halifax"], False),
    ("Doha, Qatar", "QA", ["doha", "lusail", "al wakrah", "al rayyan"], False),
]
REGION_PATTERNS = [
    (canon, country, needs, [re.compile(r"\b" + re.escape(a) + r"\b") for a in aliases])
    for canon, country, aliases, needs in REGIONS
]


def detect_region(weighted_texts, country):
    """weighted_texts: list of (text, weight, label). Returns (main, others, source_label)."""
    counts = Counter()
    by_label = defaultdict(Counter)
    for text, weight, label in weighted_texts:
        t = text.lower()
        if not t:
            continue
        for canon, ctry, needs, pats in REGION_PATTERNS:
            if country and ctry != country:
                continue
            if needs and not country:
                continue
            n = sum(len(p.findall(t)) for p in pats)
            if n:
                counts[canon] += n * weight
                by_label[canon][label] += n * weight
    if not counts:
        return "", "", ""
    ranked = [r for r, _ in counts.most_common()]
    main = ranked[0]
    source = by_label[main].most_common(1)[0][0]
    return main, ", ".join(ranked[1:4]), source


GENERIC_TLDS = {"io", "me", "tv", "ai", "co", "ly", "cc", "fm", "gg", "vc", "sh", "gl", "ws", "nu", "to",
                "la", "so", "ms", "app", "dev"}

US_STATES = {
    "AL": "Alabama", "AK": "Alaska", "AZ": "Arizona", "AR": "Arkansas", "CA": "California",
    "CO": "Colorado", "CT": "Connecticut", "DE": "Delaware", "DC": "District of Columbia",
    "FL": "Florida", "GA": "Georgia", "HI": "Hawaii", "ID": "Idaho", "IL": "Illinois", "IN": "Indiana",
    "IA": "Iowa", "KS": "Kansas", "KY": "Kentucky", "LA": "Louisiana", "ME": "Maine", "MD": "Maryland",
    "MA": "Massachusetts", "MI": "Michigan", "MN": "Minnesota", "MS": "Mississippi", "MO": "Missouri",
    "MT": "Montana", "NE": "Nebraska", "NV": "Nevada", "NH": "New Hampshire", "NJ": "New Jersey",
    "NM": "New Mexico", "NY": "New York", "NC": "North Carolina", "ND": "North Dakota", "OH": "Ohio",
    "OK": "Oklahoma", "OR": "Oregon", "PA": "Pennsylvania", "RI": "Rhode Island",
    "SC": "South Carolina", "SD": "South Dakota", "TN": "Tennessee", "TX": "Texas", "UT": "Utah",
    "VT": "Vermont", "VA": "Virginia", "WA": "Washington", "WV": "West Virginia", "WI": "Wisconsin",
    "WY": "Wyoming",
}
STATE_BY_NAME = {v.lower(): k for k, v in US_STATES.items()}
CA_PROV = {"01": "AB", "02": "BC", "03": "MB", "04": "NB", "05": "NL", "07": "NS", "08": "ON",
           "09": "PE", "10": "QC", "11": "SK", "12": "YT", "13": "NT", "14": "NU"}
AU_STATE = {"01": "ACT", "02": "NSW", "03": "NT", "04": "QLD", "05": "SA", "06": "TAS", "07": "VIC",
            "08": "WA"}
STREET_WORDS = {
    "street", "st", "avenue", "ave", "road", "rd", "boulevard", "blvd", "drive", "dr", "lane", "ln", "way",
    "court", "ct", "place", "pl", "suite", "ste", "floor", "fl", "plaza", "parkway", "pkwy", "highway",
    "hwy", "square", "sq", "building", "bldg", "unit", "level", "north", "south", "east", "west", "n", "s",
    "e", "w", "ne", "nw", "se", "sw", "po", "box", "center", "centre", "tower", "terrace", "trail",
    "circle", "cir", "crescent", "cres", "close", "office", "offices", "address", "visit", "located",
}
NOT_CITIES = {"reading", "mobile", "normal", "nice", "orange", "surprise", "sandy", "bath", "wells",
              "derby", "hope", "union", "golden", "florence", "charity", "washington", "jackson",
              "madison", "lincoln", "jordan", "victoria", "georgia", "phoenix", "austin"}

_CITYPHRASE = r"((?:[A-Z][A-Za-z.'’\-]*\s+){0,3}[A-Z][A-Za-z.'’\-]*)"
_ST_ALT = "|".join(sorted(list(US_STATES) + [n.title() for n in STATE_BY_NAME], key=len, reverse=True))
US_ADDR_RE = re.compile(_CITYPHRASE + r",?\s+(" + _ST_ALT + r")\.?,?\s+(\d{5})(?:-\d{4})?\b")
CA_ADDR_RE = re.compile(_CITYPHRASE + r",?\s+(AB|BC|MB|NB|NL|NS|NT|NU|ON|PE|QC|SK|YT)\s+"
                        r"([A-Z]\d[A-Z]\s?\d[A-Z]\d)\b")
AU_ADDR_RE = re.compile(_CITYPHRASE + r",?\s+(NSW|VIC|QLD|WA|SA|TAS|ACT|NT)\s+(\d{4})\b")
UK_ADDR_RE = re.compile(_CITYPHRASE + r",?\s+([A-Z]{1,2}\d[A-Z\d]?\s?\d[A-Z]{2})\b")
CAP_PHRASE_RE = re.compile(r"\b[A-Z][a-z]+(?:[\-'][A-Z][a-z]+)?(?:\s+[A-Z][a-z]+){0,2}")


@functools.lru_cache(maxsize=1)
def geo():
    """World city database (offline). Returns None if the library is not installed."""
    try:
        import geonamescache
        gc = geonamescache.GeonamesCache()
        by_name = defaultdict(list)
        for c in gc.get_cities().values():
            by_name[c["name"].lower()].append(c)
        countries = gc.get_countries()
        tld = {v["tld"].lower().lstrip("."): k for k, v in countries.items() if v.get("tld")}
        return {"by_name": by_name, "countries": countries, "tld": tld}
    except Exception:
        return None


def country_from_host(host):
    host = host.lower()
    last = host.rsplit(".", 1)[-1]
    if last in GENERIC_TLDS:
        return None
    g = geo()
    cc = g["tld"].get(last) if g else None
    if cc is None:
        cc = {"au": "AU", "uk": "GB", "ca": "CA", "qa": "QA", "us": "US"}.get(last)
    return "UK" if cc == "GB" else cc


def country_code_from_text(text, host_country=None):
    t = (text or "").strip().lower()
    if not t:
        return host_country
    if t in ("us", "usa", "united states", "united states of america", "u.s.", "u.s.a."):
        return "US"
    if t in ("uk", "gb", "united kingdom", "great britain", "england", "scotland", "wales"):
        return "UK"
    g = geo()
    if g:
        for cc, v in g["countries"].items():
            if t == cc.lower() or t == v["name"].lower():
                return "UK" if cc == "GB" else cc
    return host_country


def _country_name(cc):
    if cc == "UK":
        return "UK"
    g = geo()
    return g["countries"].get(cc, {}).get("name", cc) if g else cc


def format_city(c):
    cc, adm, name = c["countrycode"], c.get("admin1code", ""), c["name"]
    if cc == "US" and adm in US_STATES:
        return f"{name}, {adm}"
    if cc == "CA" and adm in CA_PROV:
        return f"{name}, {CA_PROV[adm]}"
    if cc == "AU" and adm in AU_STATE:
        return f"{name}, {AU_STATE[adm]}"
    if cc == "GB":
        return f"{name}, UK"
    return f"{name}, {_country_name(cc)}"


def best_city(name, cc=None, state=None, min_pop=0):
    g = geo()
    if not g:
        return None
    cands = g["by_name"].get(name.lower().strip(), [])
    if cc:
        cc2 = "GB" if cc == "UK" else cc
        cands = [c for c in cands if c["countrycode"] == cc2]
    if state:
        cands = [c for c in cands if c.get("admin1code") == state]
    cands = [c for c in cands if c["population"] >= min_pop]
    return max(cands, key=lambda c: c["population"]) if cands else None


def _trim_city(phrase, state=None, cc=None):
    """Takes the words before 'State ZIP' and keeps just the city (drops street words)."""
    toks = phrase.replace(",", " ").split()
    for n in (3, 2, 1):
        if len(toks) >= n:
            cand = " ".join(toks[-n:])
            if best_city(cand, cc, state if cc == "US" else None):
                return cand
    out = []
    for t in reversed(toks):
        if t.lower().strip(".") in STREET_WORDS or len(out) == 3:
            break
        out.insert(0, t)
    return " ".join(out)


def address_matches(text):
    """Finds postal-style addresses in text. Returns [(region, snippet)]."""
    found = []
    if not text:
        return found
    for m in US_ADDR_RE.finditer(text):
        st_ = m.group(2)
        st_ = st_ if st_ in US_STATES else STATE_BY_NAME.get(st_.lower(), "")
        city = _trim_city(m.group(1), st_, "US")
        if st_ and city:
            found.append((f"{city}, {st_}", m.group(0)))
    for m in CA_ADDR_RE.finditer(text):
        city = _trim_city(m.group(1), None, "CA")
        if city:
            found.append((f"{city}, {m.group(2)}", m.group(0)))
    for m in AU_ADDR_RE.finditer(text):
        city = _trim_city(m.group(1), None, "AU")
        if city:
            found.append((f"{city}, {m.group(2)}", m.group(0)))
    for m in UK_ADDR_RE.finditer(text):
        city = _trim_city(m.group(1), None, "GB")
        if city and city.lower() not in STREET_WORDS:
            found.append((f"{city}, UK", m.group(0)))
    return [(r, s[:90]) for r, s in found]


def addresses_from_jsonld(blocks):
    """(locality, region, country) triples from structured data."""
    out = []

    def walk(node):
        if isinstance(node, list):
            for n in node:
                walk(n)
        elif isinstance(node, dict):
            loc = node.get("addressLocality")
            if isinstance(loc, str) and loc.strip():
                ctry = node.get("addressCountry")
                if isinstance(ctry, dict):
                    ctry = ctry.get("name")
                out.append((loc.strip(), str(node.get("addressRegion") or "").strip(),
                            str(ctry or "").strip()))
            for v in node.values():
                if isinstance(v, (dict, list)):
                    walk(v)

    for b in blocks:
        walk(b)
    return out


def format_ld_address(loc, region, ctry, host_country):
    cc = country_code_from_text(ctry, host_country)
    reg = region.strip()
    if reg:
        up = reg.upper().rstrip(".")
        if up in US_STATES:
            return f"{loc}, {up}"
        if reg.lower() in STATE_BY_NAME:
            return f"{loc}, {STATE_BY_NAME[reg.lower()]}"
        if cc in ("AU", "CA") and len(reg) <= 3:
            return f"{loc}, {up}"
    if cc == "US" and not reg:
        c = best_city(loc, "US")
        return format_city(c) if c else f"{loc}, US"
    if cc:
        return f"{loc}, {_country_name(cc)}"
    c = best_city(loc)
    return format_city(c) if c else loc


def gazetteer_counts(text, cc_hint):
    """City names found in free text (world database). Used only when no address is found."""
    counts = Counter()
    g = geo()
    if not g or not text:
        return counts
    for m in CAP_PHRASE_RE.finditer(text):
        words = m.group(0).split()
        for n in range(len(words), 0, -1):
            cand = " ".join(words[:n])
            low = cand.lower()
            if low in NOT_CITIES or len(low) < 4:
                continue
            min_pop = (50000 if cc_hint else 250000) if n == 1 else (15000 if cc_hint else 50000)
            c = best_city(low, cc_hint, None, min_pop)
            if c:
                counts[format_city(c)] += 1
                break
    return counts


def detect_region_world(page_texts, ld_addrs, address_hint, curated, country, meta_text, body_text):
    """Works out the working region for any country. Returns (main, others, source)."""
    cands, label = Counter(), {}

    def add(region, weight, lab):
        cands[region] += weight
        label.setdefault(region, lab)

    for loc, reg, ctry in ld_addrs:
        r = format_ld_address(loc, reg, ctry, country)
        if r:
            add(r, 10, "Website structured data (address)")
    for url, text in page_texts:
        for r, snippet in address_matches(text):
            add(r, 8, f"Address on the website: “{snippet}” ({url})")
    for r, snippet in address_matches(address_hint or ""):
        add(r, 20, "Address column in your sheet")
    if address_hint and not any(label[c] == "Address column in your sheet" for c in label):
        for r, n in gazetteer_counts(address_hint, country).items():
            add(r, 20 * n, "Address column in your sheet")

    cur_main, cur_others, cur_src = curated
    if cands:
        ranked = [r for r, _ in cands.most_common()]
        top = ranked[0]
        city = top.split(",")[0].strip().lower()
        if cur_main and (city in region_aliases(cur_main) or city == cur_main.split(",")[0].lower()):
            return cur_main, ", ".join(ranked[1:4]), label[top]
        return top, ", ".join(ranked[1:4]), label[top]
    if cur_main:
        return cur_main, cur_others, cur_src

    gz = Counter()
    for r, n in gazetteer_counts(meta_text, country).items():
        gz[r] += 3 * n
    for r, n in gazetteer_counts(body_text, country).items():
        gz[r] += n
    if gz and gz.most_common(1)[0][1] >= 3:
        ranked = [r for r, _ in gz.most_common()]
        return ranked[0], ", ".join(ranked[1:4]), "Place name found in website text (best guess, please check)"
    return "", "", ""


# =====================================================================
# FETCHING
# =====================================================================
def fetch(url, timeout):
    """Returns (html, final_url, error_reason, seconds_taken)."""
    err = "Could not open site"
    for verify in (True, False):
        try:
            r = requests.get(url, headers=HEADERS, timeout=timeout, verify=verify)
            took = r.elapsed.total_seconds() if getattr(r, "elapsed", None) else 0.0
            if r.status_code in (401, 403, 429):
                try:  # one more try that looks even more like a normal browser visit
                    r2 = requests.get(url, headers=HEADERS_ALT, timeout=timeout, verify=verify)
                    if r2.status_code < 400 and "html" in r2.headers.get("Content-Type", "").lower():
                        return r2.text, r2.url, "", (r2.elapsed.total_seconds() if getattr(r2, "elapsed", None) else took)
                except Exception:
                    pass
                return None, None, f"Blocked by site ({r.status_code})", took
            if r.status_code >= 400:
                return None, None, f"Page error ({r.status_code})", took
            if "html" not in r.headers.get("Content-Type", "").lower():
                return None, None, "Not a web page", took
            return r.text, r.url, "", took
        except requests.exceptions.SSLError:
            err = "SSL problem"
            continue
        except requests.exceptions.Timeout:
            return None, None, "Timed out", 0.0
        except requests.exceptions.ConnectionError:
            return None, None, "Site not reachable", 0.0
        except Exception:
            return None, None, "Could not open site", 0.0
    return None, None, err, 0.0


def url_variants(url):
    p = urlparse(url)
    host = p.netloc
    alt = host[4:] if host.startswith("www.") else "www." + host
    variants = [url, p._replace(netloc=alt).geturl()]
    if p.scheme == "https":
        variants.append(p._replace(scheme="http").geturl())
    return variants


def normalize_url(raw):
    raw = str(raw or "").strip()
    if not raw or raw.lower() in ("nan", "none"):
        return None
    if not raw.startswith(("http://", "https://")):
        raw = "https://" + raw
    return raw


def host_of(url):
    return urlparse(url).netloc.lower().replace("www.", "")


# =====================================================================
# PARSING HELPERS
# =====================================================================
def decode_cf_email(hexstr):
    try:
        key = int(hexstr[:2], 16)
        return "".join(chr(int(hexstr[i:i + 2], 16) ^ key) for i in range(2, len(hexstr), 2))
    except Exception:
        return ""


def clean_email(e):
    e = e.strip().strip(".,;:()<>[]\"'").lower()
    if not EMAIL_RE.fullmatch(e):
        return None
    if any(j in e for j in JUNK_EMAIL_PARTS):
        return None
    return e


def extract_emails(soup):
    """Returns a list of (email, how_it_was_found)."""
    found = []
    for a in soup.select('a[href^="mailto:"]'):
        mail = unquote(a["href"][7:].split("?")[0])
        found += [(m.strip(), "email link") for m in mail.split(",")]
    for el in soup.select("[data-cfemail]"):
        found.append((decode_cf_email(el["data-cfemail"]), "protected email link"))
    found += [(e, "page text") for e in EMAIL_RE.findall(soup.get_text(" ", strip=True))]
    out, seen = [], set()
    for e, how in found:
        e = clean_email(e)
        if e and e not in seen:
            seen.add(e)
            out.append((e, how))
    return out


def _tidy_tokens(tokens):
    tokens = list(tokens)
    while tokens and tokens[0].lower() in NAME_STOPWORDS:
        tokens.pop(0)
    while tokens and tokens[-1].lower() in NAME_STOPWORDS:
        tokens.pop()
    if not (2 <= len(tokens) <= 3):
        return None
    for t in tokens:
        low = t.lower().strip(".")
        if low in NAME_BLACKLIST or low in NAME_STOPWORDS:
            return None
        if not re.fullmatch(TOKEN, t):
            return None
    return " ".join(tokens)


def tidy_name(raw, side="left"):
    """Cleans a captured name. If extra capitalised words came along (headings run into the name),
    keep the words nearest the job title: the first ones when the title comes first, else the last."""
    tokens = raw.split()
    name = _tidy_tokens(tokens)
    if name or len(tokens) <= 2:
        return name
    for n in (2, 3):
        part = tokens[:n] if side == "left" else tokens[-n:]
        name = _tidy_tokens(part)
        if name:
            return name
    return None


def jsonld_blocks(soup):
    blocks = []
    for s in soup.find_all("script", type="application/ld+json"):
        try:
            blocks.append(json.loads(s.string or ""))
        except Exception:
            continue
    return blocks


def names_from_jsonld(blocks):
    results = []

    def walk(node, parent_key=""):
        if isinstance(node, list):
            for n in node:
                walk(n, parent_key)
        elif isinstance(node, dict):
            t = node.get("@type", "")
            t = " ".join(t) if isinstance(t, list) else str(t)
            if "Person" in t and node.get("name"):
                title = str(node.get("jobTitle", "")).lower()
                if parent_key in ("founder", "founders", "owner") or any(
                        w in title for w in ("owner", "founder", "director", "proprietor")):
                    results.append(str(node["name"]))
            for k, v in node.items():
                walk(v, k.lower())

    for b in blocks:
        walk(b)
    return results


def places_from_jsonld(blocks):
    out = []

    def walk(node):
        if isinstance(node, list):
            for n in node:
                walk(n)
        elif isinstance(node, dict):
            for key in ("addressLocality", "addressRegion"):
                if isinstance(node.get(key), str):
                    out.append(node[key])
            area = node.get("areaServed")
            if isinstance(area, str):
                out.append(area)
            elif isinstance(area, (list, dict)):
                walk(area)
            if node.get("@type") in ("City", "State", "AdministrativeArea", "Place") and node.get("name"):
                out.append(str(node["name"]))
            for v in node.values():
                if isinstance(v, (dict, list)):
                    walk(v)

    for b in blocks:
        walk(b)
    return " . ".join(out)


BIZ_OWNER_PATTERNS = [
    re.compile(r"(?i:\b(?:law\s+)?offices?\s+of|\bpractice\s+of)\s+(?:(?i:dr\.?|mr\.?|ms\.?|mrs\.?)\s+)?" + NAME),
    re.compile(r",\s*" + NAME + r"\s*$"),
    re.compile(r"^" + NAME + r",?\s+(?:Esq\.?|DDS|DMD|MD|DO|PhD|CPA|DC|DVM|JD)\b"),
    re.compile(r"^(?i:dr\.?|doctor)\s+" + NAME),
]


def is_place_name(name):
    g = geo()
    if not g:
        return False
    return any(c["population"] >= 20000 for c in g["by_name"].get(name.lower(), []))


def owner_from_business_name(name):
    """For firms named after their owner, e.g. 'Law Offices of Sabrina Li'. Returns (name, note)."""
    for pat in BIZ_OWNER_PATTERNS:
        m = pat.search(name or "")
        if m:
            nm = tidy_name(m.group(1))
            if nm and not is_place_name(nm):
                return nm, f"Business name “{name}” (the person named is usually the owner; please verify)"
    return None, None


def find_owner_name(soup, blocks):
    """Returns (name, evidence) or (None, None)."""
    for raw in names_from_jsonld(blocks):
        name = tidy_name(raw)
        if name:
            return name, "website structured data (founder/owner)"
    text = soup.get_text(" ", strip=True)
    for pat, side in zip(NAME_PATTERNS, ("left", "right", "left", "left", "left")):
        for m in pat.finditer(text):
            name = tidy_name(m.group(1), side)
            if name:
                snippet = m.group(0).strip()
                at = snippet.find(name)
                if side == "right" and at > 0:   # drop headings that ran into the name
                    snippet = snippet[at:]
                return name, "page text: “" + snippet[:80] + "”"
    return None, None


def find_links(soup, base_url):
    host = host_of(base_url)
    links = []
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if href.startswith(("mailto:", "tel:", "#", "javascript:")):
            continue
        full = urljoin(base_url, href).split("#")[0]
        p = urlparse(full)
        if p.netloc.lower().replace("www.", "") != host:
            continue
        label = (a.get_text(" ", strip=True) + " " + p.path).lower()
        if any(k in label for k in LINK_KEYWORDS) and full not in links:
            links.append(full)
    if not links:
        links = [urljoin(base_url, p) for p in FALLBACK_PATHS]
    return links


def page_meta_text(soup):
    parts = []
    if soup.title and soup.title.string:
        parts.append(soup.title.string)
    for m in soup.find_all("meta"):
        if (m.get("name") or m.get("property") or "").lower() in (
                "description", "og:title", "og:description", "og:site_name"):
            parts.append(m.get("content", ""))
    for h in soup.find_all(["h1", "h2"])[:8]:
        parts.append(h.get_text(" ", strip=True))
    return " . ".join(parts)


def related_domain(email_domain, site_host):
    return (email_domain == site_host or email_domain.endswith("." + site_host)
            or site_host.endswith("." + email_domain))


def pick_email(emails, site_host):
    """Prefer an address on the business's own domain, then a free-mail address.
    Addresses on other company domains (web developers, agencies) are skipped."""
    own = [e for e in emails if related_domain(e[0].split("@")[1], site_host)]
    free = [e for e in emails if e[0].split("@")[1] in FREE_MAIL]
    skipped = [e[0] for e in emails if e not in own and e not in free]
    best = (own or free or [(None, None)])[0]
    return best[0], best[1], skipped


# =====================================================================
# HOMEPAGE REVIEW: SEO score, observation, site content
# =====================================================================
def seo_audit(soup, final_url, elapsed, region):
    """Returns (score 0-100, list of issues). Homepage only."""
    score, issues = 0, []

    if final_url.startswith("https://"):
        score += 10
    else:
        issues.append("Site is not on HTTPS")

    title = soup.title.string.strip() if soup.title and soup.title.string else ""
    if title:
        if 25 <= len(title) <= 65:
            score += 12
        else:
            score += 6
            issues.append(f"Page title length is off ({len(title)} characters)")
    else:
        issues.append("Missing page title")

    md = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    desc = (md.get("content") or "").strip() if md else ""
    if desc:
        if 100 <= len(desc) <= 170:
            score += 12
        else:
            score += 6
            issues.append("Meta description length is off")
    else:
        issues.append("Missing meta description")

    h1s = soup.find_all("h1")
    if len(h1s) == 1:
        score += 10
    elif len(h1s) > 1:
        score += 5
        issues.append("More than one H1 heading")
    else:
        issues.append("No H1 heading")

    if soup.find("meta", attrs={"name": re.compile(r"^viewport$", re.I)}):
        score += 10
    else:
        issues.append("Not mobile-optimised (no viewport tag)")

    imgs = soup.find_all("img")
    if imgs:
        ratio = sum(1 for i in imgs if (i.get("alt") or "").strip()) / len(imgs)
        if ratio >= 0.8:
            score += 8
        elif ratio >= 0.5:
            score += 4
            issues.append("Many images have no alt text")
        else:
            issues.append("Most images have no alt text")
    else:
        score += 8

    if soup.find("link", rel="canonical"):
        score += 4
    else:
        issues.append("No canonical tag")

    if soup.find("script", type="application/ld+json"):
        score += 8
    else:
        issues.append("No structured data (schema)")

    if soup.find("meta", attrs={"property": "og:title"}):
        score += 4
    else:
        issues.append("No social sharing tags")

    words = len(" ".join(t.get_text(" ", strip=True)
                         for t in soup.find_all(["p", "h1", "h2", "h3", "h4", "li"])).split())
    if words >= 300:
        score += 8
    elif words >= 150:
        score += 4
        issues.append("Thin homepage content")
    else:
        issues.append("Very little text on the homepage")

    host = host_of(final_url)
    internal = 0
    for a in soup.find_all("a", href=True):
        h = a["href"].strip()
        if h.startswith("/") or (host and host in h):
            internal += 1
    if internal >= 5:
        score += 4
    else:
        issues.append("Few internal links")

    if elapsed and elapsed < 2.5:
        score += 6
    elif elapsed and elapsed < 5:
        score += 3
    elif elapsed:
        issues.append("Slow server response")
    else:
        score += 3

    city = region.split(",")[0].strip().lower() if region else ""
    head_text = (title + " " + " ".join(h.get_text(" ", strip=True) for h in h1s)).lower()
    if city and city in head_text:
        score += 4
    else:
        issues.append("Location not in title or main heading")

    return score, issues


def seo_rating(score):
    if score is None or score == "" or pd.isna(score):
        return ""
    return "Strong" if score >= 75 else "Average" if score >= 50 else "Weak"


def _short(text, n=70):
    text = re.sub(r"\s+", " ", (text or "")).strip()
    return text if len(text) <= n else text[:n].rsplit(" ", 1)[0] + "…"


GENERIC_TITLES = {"home", "homepage", "home page", "welcome", "untitled", "index",
                  "just another wordpress site", "default"}
GENERIC_H1 = ("welcome", "home", "homepage", "hello", "untitled")

# trade -> (words that show up in service-page URLs, how a customer would search for it)
TRADE = {
    "Roofing": (["roof", "leak", "restor", "colorbond", "slate", "tile"], "roof repairs"),
    "Plumbing": (["plumb", "drain", "hot water", "gas", "leak", "blocked"], "plumber"),
    "Electrical": (["electric", "wiring", "switchboard", "lighting", "power"], "electrician"),
    "Gutters & Downpipes": (["gutter", "downpipe", "fascia", "leaf"], "gutter repairs"),
    "Air Conditioning & HVAC": (["air con", "aircon", "air conditioning", "hvac", "heating",
                                 "cooling", "ducted"], "air conditioning"),
    "Solar": (["solar", "battery", "inverter"], "solar installation"),
    "Building & Construction": (["build", "renovat", "extension", "construct"], "builder"),
    "Painting": (["paint"], "painter"),
    "Cleaning": (["clean", "wash"], "cleaning"),
    "Landscaping & Fencing": (["landscap", "garden", "fenc", "paving"], "landscaping"),
    "Pest Control": (["pest", "termite"], "pest control"),
    "Flooring & Tiling": (["floor", "tiling", "tile"], "flooring"),
    "Waterproofing": (["waterproof"], "waterproofing"),
    "Insulation": (["insulat"], "insulation"),
}
LOCATION_SLUG_RE = re.compile(
    r"service areas?|areas? (we )?(serv|cover)|we (serv|cover)|locations?|suburbs?|"
    r"where we work|coverage")
ASSET_RE = re.compile(r"\.(jpg|jpeg|png|gif|svg|webp|pdf|css|js|zip|xml)$")


def region_aliases(region):
    out = []
    for canon, _country, aliases, _needs in REGIONS:
        if canon == region:
            out += aliases
    return out


def mentions_region(text, region):
    t = (text or "").lower()
    city = region.split(",")[0].strip().lower() if region else ""
    if city and re.search(r"\b" + re.escape(city) + r"\b", t):
        return True
    return any(re.search(r"\b" + re.escape(a) + r"\b", t) for a in region_aliases(region))


def fetch_any(url, timeout):
    """Plain text of any URL (used for sitemaps). Returns None on failure."""
    for verify in (True, False):
        try:
            r = requests.get(url, headers=HEADERS, timeout=min(timeout, 8), verify=verify)
            if r.status_code >= 400:
                return None
            return r.text[:2_000_000]
        except requests.exceptions.SSLError:
            continue
        except Exception:
            return None
    return None


def _locs(xml):
    return re.findall(r"<loc>\s*([^<\s]+)\s*</loc>", xml, flags=re.I)


def get_sitemap(final_url, timeout):
    """Returns (list_of_urls, sitemap_address). Empty if the site has no readable sitemap."""
    p = urlparse(final_url)
    root = f"{p.scheme}://{p.netloc}"
    for path in ("/sitemap.xml", "/sitemap_index.xml", "/wp-sitemap.xml", "/sitemap-index.xml"):
        txt = fetch_any(root + path, timeout)
        if not txt or "<loc" not in txt.lower():
            continue
        locs = _locs(txt)
        if not locs:
            continue
        subs = [u for u in locs if u.lower().split("?")[0].endswith(".xml")]
        urls = [u for u in locs if u not in subs]
        for sub in sorted(subs, key=lambda u: ("page" not in u.lower(), u))[:4]:
            t2 = fetch_any(sub, timeout)
            if t2:
                urls += [u for u in _locs(t2) if not u.lower().split("?")[0].endswith(".xml")]
        return urls[:600], root + path
    return [], ""


def _clean_path(url):
    path = urlparse(url).path.rstrip("/").lower()
    if not path or ASSET_RE.search(path):
        return None
    if re.search(r"/(tag|category|author|wp-content|feed)(/|$)", path):
        return None
    return path


def internal_paths(pages):
    """Paths of internal pages linked from the pages we opened. pages: [(url, soup, html)]."""
    paths = set()
    for page_url, soup, _raw in pages:
        host = host_of(page_url)
        for a in soup.find_all("a", href=True):
            h = a["href"].strip()
            if h.startswith(("mailto:", "tel:", "#", "javascript:")):
                continue
            full = urljoin(page_url, h).split("#")[0].split("?")[0]
            if urlparse(full).netloc.lower().replace("www.", "") != host:
                continue
            path = _clean_path(full)
            if path:
                paths.add(path)
    return paths


def analyze_structure(link_paths, sitemap_urls, sitemap_src, region, btype, mention_text):
    sm_paths = {p for p in (_clean_path(u) for u in sitemap_urls) if p}
    paths = set(link_paths) | sm_paths
    slugs = {p: re.sub(r"[-_/]+", " ", p) for p in paths}
    aliases = region_aliases(region) if region else []
    city = region.split(",")[0].strip().lower() if region else ""

    loc = [p for p, sl in slugs.items()
           if LOCATION_SLUG_RE.search(sl)
           or any(re.search(r"\b" + re.escape(a) + r"\b", sl) for a in aliases)
           or re.search(r"-in-[a-z]", p)]
    groups = Counter()
    for p in paths:
        toks = p.split("/")[-1].split("-")
        if len(toks) >= 3:
            groups["-".join(toks[:2])] += 1
    clustered = any(c >= 4 for c in groups.values())

    kw = svc_keywords(btype)
    svc = [p for p, sl in slugs.items() if any(k in sl for k in kw)] if kw else None

    text = (mention_text or "").lower()
    mentioned = []
    for a in aliases:
        if a != city and re.search(r"\b" + re.escape(a) + r"\b", text):
            mentioned.append(a)
    mentioned = [a for a in mentioned if not any(a != b and a in b for b in mentioned)]
    missing = [a for a in mentioned if not any(a in sl for sl in slugs.values())]

    known = bool(sm_paths) or len(link_paths) >= 8
    how = f"sitemap {sitemap_src}" if sm_paths else "homepage menu and links"
    summary = (f"{len(paths)} pages found ({'sitemap' if sm_paths else 'homepage links'}); "
               f"suburb or area pages: {len(loc) + (1 if clustered and not loc else 0)}; "
               f"service pages: {len(svc) if svc is not None else 'n/a'}")
    return {"known": known, "has_location": bool(loc) or clustered, "service_pages": svc,
            "missing_places": [m.title() for m in missing[:2]], "pages": len(paths),
            "sitemap_pages": len(sm_paths), "how": how, "summary": summary,
            "sitemap_src": sitemap_src}


def _pick(variants, seed):
    return variants[seed % len(variants)]


def build_observation(soup, final_url, elapsed, region, btype, struct, seed,
                      area_pages="city or neighborhood pages"):
    """Finds the strongest real weakness on the site. Returns (sentence, section, kind).
    Every weakness is checked against what was actually found; the most serious one wins."""
    title = soup.title.string.strip() if soup.title and soup.title.string else ""
    md = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    desc = (md.get("content") or "").strip() if md else ""
    h1s = soup.find_all("h1")
    h1 = _short(h1s[0].get_text(" ", strip=True), 70) if h1s else ""
    imgs = soup.find_all("img")
    city = region.split(",")[0].strip() if region else ""
    phrase = search_phrase(btype)
    words = len(" ".join(t.get_text(" ", strip=True)
                         for t in soup.find_all(["p", "h1", "h2", "h3", "h4", "li"])).split())
    cands = []  # (severity, kind, sentence, section)

    if final_url.startswith("http://"):
        cands.append((100, "Not on HTTPS", _pick([
            "Your site loads over http rather than https, so Chrome shows a “Not secure” warning before anyone reads a word.",
            "Your website isn’t on https, so visitors get a “Not secure” warning in the browser bar."], seed),
            f"homepage address ({final_url})"))

    if not soup.find("meta", attrs={"name": re.compile(r"^viewport$", re.I)}):
        cands.append((95, "Not mobile-friendly", _pick([
            "Your homepage isn’t set up for phones, and most local searches happen on mobile.",
            "Your site doesn’t adapt to phone screens, which is where most local searches happen."], seed),
            "homepage <head> (no viewport tag found)"))

    if struct and struct["known"] and not struct["has_location"]:
        miss = struct["missing_places"]
        if miss:
            names = " and ".join(miss)
            one = len(miss) == 1
            sentence = _pick([
                f"Your homepage mentions {names}, but I couldn’t find a page for {'it' if one else 'either of them'}, "
                "so those searches have nothing of yours to land on.",
                f"{names} {'is' if one else 'are'} named on your homepage, but {'it has' if one else 'neither has'} "
                "a page of its own, so Google has nothing to rank for the suburb."
                if one else f"{names} are named on your homepage, but neither has a page of its own."], seed)
        else:
            sentence = _pick([
                f"I couldn’t find any {area_pages} on your site, so your homepage has to win every local search on its own.",
                (f"There are no {area_pages} on your site, so a search like “{phrase} {city}” depends on your homepage alone."
                 if (city and phrase) else
                 f"There are no {area_pages} on your site, so every local search depends on your homepage alone.")],
                seed)
        cands.append((90, "No suburb pages", sentence, struct["how"]))

    if struct and struct["sitemap_pages"] and struct["sitemap_pages"] <= 6:
        n = struct["sitemap_pages"]
        cands.append((92 if n <= 4 else 85, "Thin site (few pages)", _pick([
            f"Your sitemap lists only {n} pages, so there’s very little for Google to rank beyond the homepage.",
            f"Your whole site is {n} pages, which gives Google very little to rank beyond the homepage."], seed),
            f"sitemap ({struct['sitemap_src']})"))

    if struct and struct["known"] and struct["service_pages"] is not None and not struct["service_pages"]:
        cands.append((80, "No service pages", _pick([
            "I couldn’t find separate pages for your individual services, so everything has to rank from one page.",
            "Your services don’t seem to have pages of their own, which makes it hard to rank for each one."], seed),
            struct["how"]))

    if not h1s:
        cands.append((78, "No H1", _pick([
            "Your homepage has no main heading (H1), which is the first thing Google reads to work out what the page is about.",
            "I couldn’t find a main heading (H1) on your homepage, so Google has less to go on about the page."], seed),
            "homepage headings (no H1 found)"))
    elif h1.lower().startswith(GENERIC_H1) and len(h1) < 40:
        cands.append((78, "Generic H1", (
            f"Your main heading is just “{h1}”, which tells Google nothing about what you do"
            + (" or where you work." if city else ".")), "homepage main heading (H1)"))
    elif len(h1s) > 1:
        cands.append((60, "Multiple H1s", _pick([
            f"Your homepage has {len(h1s)} H1 headings, so Google gets mixed signals about the main topic.",
            f"There are {len(h1s)} H1 headings on your homepage, and Google expects one."], seed),
            "homepage headings"))

    if not title:
        cands.append((76, "Missing page title", _pick([
            "Your homepage has no title tag, so Google has to guess what to show in search results.",
            "There’s no title tag on your homepage, which is the headline people see in Google."], seed),
            "homepage <title> tag (none found)"))
    elif title.lower().strip() in GENERIC_TITLES or len(title) < 12:
        cands.append((76, "Generic page title", (
            f"Your homepage title is just “{_short(title)}”, so in Google it says nothing about what you do"
            + (" or where you work." if city else ".")), "homepage <title> tag"))

    if city:
        h1_has = bool(h1) and mentions_region(h1, region)
        title_has = bool(title) and mentions_region(title, region)
        if h1 and not h1_has and not h1.lower().startswith(GENERIC_H1):
            cands.append((72 if not title_has else 52, "H1 missing location", _pick([
                f"Your main heading says “{h1}” but doesn’t mention {city}, so it gives Google no local signal.",
                f"Your main heading, “{h1}”, leaves out {city}, which is what local searches are built on."],
                seed), "homepage main heading (H1)"))
        if title and title.lower().strip() not in GENERIC_TITLES and len(title) >= 12 and not title_has:
            cands.append((70 if not h1_has else 50, "Title missing location", _pick([
                f"Your homepage title (“{_short(title)}”) leaves out {city}, which is the first thing people add to a search.",
                f"Your homepage title, “{_short(title)}”, doesn’t say where you work."], seed),
                "homepage <title> tag"))

    if not desc:
        cands.append((58, "No meta description", _pick([
            "Your homepage has no meta description, so Google writes the text under your listing for you.",
            "There’s no meta description on your homepage, so Google picks the snippet people see."], seed),
            "homepage <head> (meta description not found)"))

    if not soup.find("script", type="application/ld+json"):
        cands.append((55, "No local business markup", _pick([
            "Your site has no local business markup, so Google has to guess your address and service area.",
            "There’s no local business markup on your site, so Google can’t read your address and services directly."],
            seed), "homepage structured data (none found)"))

    if words < 150:
        cands.append((50, "Thin homepage text", (
            f"Your homepage has only about {words} words, which gives Google little to rank you on."),
            "homepage text"))

    if len(imgs) >= 3:
        missing = sum(1 for i in imgs if not (i.get("alt") or "").strip())
        if missing / len(imgs) >= 0.5:
            cands.append((40, "Images without alt text", (
                f"{missing} of the {len(imgs)} images on your homepage have no alt text, so Google can’t tell what they show."),
                "homepage images"))

    if elapsed and elapsed > 4:
        cands.append((35, "Slow response", (
            f"Your homepage took about {elapsed:.0f} seconds to respond when I checked."), "homepage load check"))

    if not cands:
        return "", "", ""
    cands.sort(key=lambda c: -c[0])
    sev, kind, sentence, section = cands[0]
    return sentence, section, kind


def site_snippet(soup):
    """A short description of what the site says. Returns (text, section)."""
    md = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
    desc = (md.get("content") or "").strip() if md else ""
    if len(desc) >= 40:
        return _short(desc, 220), "Homepage meta description"
    for p in soup.find_all("p"):
        t = p.get_text(" ", strip=True)
        if len(t) >= 60:
            return _short(t, 220), "Homepage first paragraph"
    h1 = soup.find("h1")
    if h1 and h1.get_text(strip=True):
        return _short(h1.get_text(" ", strip=True), 160), "Homepage main heading (H1)"
    return "", ""


def pagespeed(url, key):
    """Optional Google PageSpeed (Lighthouse). Returns (performance, seo) or (None, None)."""
    params = [("url", url), ("strategy", "mobile"), ("category", "performance"), ("category", "seo")]
    if key:
        params.append(("key", key))
    try:
        r = requests.get("https://www.googleapis.com/pagespeedonline/v5/runPagespeed",
                         params=params, timeout=70)
        if r.status_code != 200:
            return None, None
        cats = r.json()["lighthouseResult"]["categories"]
        return round(cats["performance"]["score"] * 100), round(cats["seo"]["score"] * 100)
    except Exception:
        return None, None


# =====================================================================
# EMAIL DOMAIN CHECK
# =====================================================================
_MAIL_CACHE = {}


def mail_domain_status(domain):
    """Checks that the email's domain can receive mail (it cannot confirm the mailbox itself)."""
    if domain in _MAIL_CACHE:
        return _MAIL_CACHE[domain]
    if domain in FREE_MAIL:
        return "Mail domain OK"
    status = "Unchecked"
    try:
        import dns.resolver
        try:
            dns.resolver.resolve(domain, "MX", lifetime=6)
            status = "Mail domain OK"
        except dns.resolver.NoAnswer:
            try:
                dns.resolver.resolve(domain, "A", lifetime=6)
                status = "Mail domain OK"
            except Exception:
                status = "No mail server found"
        except dns.resolver.NXDOMAIN:
            status = "Domain not found"
    except Exception:
        status = "Unchecked"
    _MAIL_CACHE[domain] = status
    return status


# =====================================================================
# ONE BUSINESS
# =====================================================================
LEAD_COLS = [
    "Owner Full Name", "Owner First Name", "Owner Last Name", "Email", "Email Check",
    "Business Type", "Working Region", "Other Regions", "SEO Score", "SEO Rating", "SEO Issues",
    "PageSpeed Performance", "PageSpeed SEO", "Observation", "Site Content", "Site Title",
    "Meta Description", "H1", "Observation Type", "Site Structure", "Name Source", "Email Source", "Business Type Source",
    "Region Source", "SEO Source", "Observation Source", "Site Content Source",
    "Skipped Emails", "Status",
]
NUMERIC_COLS = ("SEO Score", "PageSpeed Performance", "PageSpeed SEO")


AREA_PAGES = {"AU": "suburb pages", "NZ": "suburb pages", "UK": "town or area pages",
              "IE": "town or area pages"}


def process_site(name_hint, raw_url, category_hint, address_hint, timeout, max_pages,
                 psi_on=False, psi_key="", sheet_email=""):
    out = {c: ("" if c not in NUMERIC_COLS else None) for c in LEAD_COLS}

    name_text = f"{name_hint} {category_hint}"
    url = normalize_url(raw_url)
    host = host_of(url) if url else ""
    country = country_from_host(host) if host else None

    meta_text, body_text, place_text = "", "", ""
    emails, pages = [], []
    page_texts, ld_addrs, ld_types = [], [], []
    home = None  # (soup, final_url, elapsed)

    if not url:
        out["Status"] = "No website"
    elif any(host == h or host.endswith("." + h) for h in SOCIAL_HOSTS):
        out["Status"] = "Social/listing page, not a business website"
    else:
        html, final_url, first_err, took = None, None, "", 0.0
        for variant in url_variants(url):
            html, final_url, err, took = fetch(variant, timeout)
            if html:
                break
            first_err = first_err or err
        if not html:
            out["Status"] = f"Could not open site ({first_err})"
        else:
            host = host_of(final_url)
            country = country_from_host(host) or country
            home_soup = BeautifulSoup(html, "html.parser")
            home = (home_soup, final_url, took)
            pages = [(final_url, home_soup, html)]
            seen = {final_url}
            for link in find_links(home_soup, final_url):
                if len(pages) > max_pages:
                    break
                if link in seen:
                    continue
                seen.add(link)
                h, u, _, _ = fetch(link, timeout)
                if h:
                    pages.append((u, BeautifulSoup(h, "html.parser"), h))

            for page_url, soup, _raw in pages:
                blocks = jsonld_blocks(soup)
                page_texts.append((page_url, soup.get_text(" ", strip=True)[:30000]))
                ld_addrs += addresses_from_jsonld(blocks)
                ld_types += schema_types(blocks)
                place_text += " . " + places_from_jsonld(blocks)
                meta_text += " . " + page_meta_text(soup)
                if len(body_text) < 12000:
                    body_text += " " + soup.get_text(" ", strip=True)[:6000]
                for e, how in extract_emails(soup):
                    if e not in [x[0] for x in emails]:
                        emails.append((e, f"{page_url} — {how}"))
                if not out["Owner Full Name"]:
                    nm, evidence = find_owner_name(soup, blocks)
                    if nm:
                        out["Owner Full Name"] = nm
                        out["Owner First Name"] = nm.split()[0]
                        out["Owner Last Name"] = nm.split()[-1]
                        out["Name Source"] = f"{page_url} — {evidence}"

            if not emails:  # fallback: emails hidden in the page code
                for page_url, _s, raw in pages:
                    for e in EMAIL_RE.findall(unquote(raw)):
                        e = clean_email(e)
                        if e and e not in [x[0] for x in emails]:
                            emails.append((e, f"{page_url} — page code"))

            best, src, skipped = pick_email(emails, host)
            out["Email"] = best or ""
            out["Email Source"] = src or ""
            out["Skipped Emails"] = "; ".join(skipped)
            if best:
                out["Status"] = "OK"
                out["Email Check"] = mail_domain_status(best.split("@")[1])
            elif out["Owner Full Name"]:
                out["Status"] = "Name only (no usable email on site)"
            elif skipped:
                out["Status"] = "Only third-party emails found (skipped)"
            else:
                out["Status"] = "Nothing found"

    # owner named in the business itself, e.g. "Law Offices of Sabrina Li"
    if not out["Owner Full Name"]:
        nm, note = owner_from_business_name(name_hint)
        if nm:
            out["Owner Full Name"], out["Owner First Name"], out["Owner Last Name"] = nm, nm.split()[0], nm.split()[-1]
            out["Name Source"] = note

    # email from your own sheet when the website shows none
    if not out["Email"] and sheet_email:
        for cand in re.split(r"[;,\s]+", str(sheet_email)):
            e = clean_email(cand)
            if e:
                out["Email"], out["Email Source"] = e, "Your uploaded sheet"
                out["Email Check"] = mail_domain_status(e.split("@")[1])
                out["Status"] = "OK (email from your sheet)" if home else f"Email from your sheet ({out['Status']})"
                break

    curated = detect_region(
        [(address_hint, 20, "Address column in your sheet"),
         (place_text, 10, "Website structured data (address / area served)"),
         (meta_text, 3, "Website titles and headings"),
         (body_text, 1, "Website text")], country)
    region, others, region_src = detect_region_world(
        page_texts, ld_addrs, address_hint, curated, country, meta_text, body_text)
    out["Working Region"], out["Other Regions"], out["Region Source"] = region, others, region_src

    if (category_hint or "").strip():
        out["Business Type"] = re.sub(r"\s+", " ", category_hint.strip())[:60]
        out["Business Type Source"] = "Category column in your sheet"
    else:
        out["Business Type"], out["Business Type Source"] = classify_type(
            name_text, meta_text, body_text, ld_types, region)

    if home:
        soup, final_url, took = home
        score, issues = seo_audit(soup, final_url, took, region)
        out["SEO Score"] = score
        out["SEO Rating"] = seo_rating(score)
        out["SEO Issues"] = "; ".join(issues[:4])
        out["SEO Source"] = f"Homepage review of {final_url}"
        link_paths = internal_paths(pages)
        sm_urls, sm_src = get_sitemap(final_url, timeout)
        struct = analyze_structure(link_paths, sm_urls, sm_src, region, out["Business Type"],
                                   meta_text + " " + body_text)
        out["Site Structure"] = struct["summary"]
        seed = zlib.crc32(host_of(final_url).encode())
        obs, section, kind = build_observation(soup, final_url, took, region, out["Business Type"],
                                               struct, seed, AREA_PAGES.get(country, "city or neighborhood pages"))
        out["Observation"] = obs
        out["Observation Type"] = kind
        out["Observation Source"] = f"{final_url} — {section}" if obs else ""
        snippet, sec = site_snippet(soup)
        out["Site Content"] = snippet
        out["Site Content Source"] = f"{final_url} — {sec}" if snippet else ""
        out["Site Title"] = _short(soup.title.string.strip(), 120) if soup.title and soup.title.string else ""
        md = soup.find("meta", attrs={"name": re.compile(r"^description$", re.I)})
        out["Meta Description"] = _short((md.get("content") or "").strip(), 200) if md else ""
        h1 = soup.find("h1")
        out["H1"] = _short(h1.get_text(" ", strip=True), 120) if h1 else ""
        if psi_on and out["Email"]:
            out["PageSpeed Performance"], out["PageSpeed SEO"] = pagespeed(final_url, psi_key)
    return out


# =====================================================================
# EMAIL TEMPLATES ({placeholders})
# =====================================================================
TEMPLATE_LABELS = ["Initial Email", "Follow-up 1", "Follow-up 2", "Follow-up 3"]
PH_RE = re.compile(r"\{\{([^{}]+)\}\}|\{([^{}]+)\}")


def ph_inner(m):
    return (m.group(1) or m.group(2) or "").strip()


def ph_label(m):
    return "{" + ph_inner(m) + "}"


def norm_key(s):
    return re.sub(r"[^a-z0-9]", "", str(s).lower())


ALIAS_GROUPS = {
    "first_name": ["name", "firstname", "ownername", "ownerfirstname", "owner", "contactname",
                   "recipient", "recipientname", "ownersname", "fname", "ownerfirst"],
    "full_name": ["fullname", "ownerfullname", "ownersfullname", "fullownername"],
    "last_name": ["lastname", "ownerlastname", "surname", "lname"],
    "business": ["businessname", "business", "company", "companyname", "leadname"],
    "website": ["website", "websiteurl", "url", "site", "siteurl", "link", "websitelink"],
    "domain": ["domain", "websitedomain"],
    "email": ["email", "emailaddress", "leademail", "theiremail"],
    "type": ["businesstype", "type", "niche", "industry", "trade", "category"],
    "region": ["region", "workingregion", "location", "area", "serviceareas", "serviceregion"],
    "city": ["city", "town", "suburb", "primarycity"],
    "seo_score": ["seoscore", "score", "seopoints", "sitescore", "websitescore"],
    "seo_rating": ["seorating", "rating", "scorerating"],
    "seo_issues": ["seoissues", "issues", "problems", "seoproblems", "seoissue", "issue", "problem"],
    "observation": ["observation", "observations", "specificobservation", "personalizedobservation",
                    "personalisedobservation", "customobservation", "finding", "websitefinding"],
    "site_content": ["sitecontent", "websitecontent", "content", "sitesummary", "websitesummary",
                     "whattheydo", "aboutthem", "aboutcontent"],
    "site_title": ["sitetitle", "pagetitle", "title", "websitetitle"],
    "meta_description": ["metadescription", "description", "sitedescription"],
    "h1": ["h1", "mainheading", "headline", "homepageheading"],
    "sender_name": ["myname", "yourname", "sendername", "sender", "from", "signoff"],
    "agency": ["agency", "agencyname", "myagency", "youragency", "mycompany", "yourcompany",
               "mybusiness", "yourbusiness", "mybrand", "yourbrand"],
    "my_website": ["mywebsite", "yourwebsite", "myurl", "yoururl", "agencywebsite", "mysite", "yoursite"],
    "my_email": ["myemail", "youremail", "agencyemail", "senderemail", "myemailaddress"],
}
ALIAS = {a: canon for canon, aliases in ALIAS_GROUPS.items() for a in aliases}


def _s(r, col):
    v = r.get(col, "")
    if v is None or (isinstance(v, float) and pd.isna(v)):
        return ""
    return str(v).strip()


def field_value(canon, r, sender):
    """Returns (value, source). An empty value means the detail was not found."""
    if canon in ("first_name", "full_name", "last_name"):
        col = {"first_name": "Owner First Name", "full_name": "Owner Full Name",
               "last_name": "Owner Last Name"}[canon]
        v = _s(r, col)
        if v:
            return v, _s(r, "Name Source")
        return "there", "No owner name found, so “there” was used"
    if canon == "business":
        return _s(r, "Business Name"), "Your uploaded sheet"
    if canon == "website":
        return _s(r, "Website URL"), "Your uploaded sheet"
    if canon == "domain":
        u = normalize_url(_s(r, "Website URL"))
        return (host_of(u) if u else ""), "Your uploaded sheet"
    if canon == "email":
        return _s(r, "Email"), _s(r, "Email Source")
    if canon == "type":
        v = _s(r, "Business Type")
        return ("" if v == "Unknown" else v), _s(r, "Business Type Source")
    if canon == "region":
        return _s(r, "Working Region"), _s(r, "Region Source")
    if canon == "city":
        return _s(r, "Working Region").split(",")[0].strip(), _s(r, "Region Source")
    if canon == "seo_score":
        v = r.get("SEO Score")
        ok = v is not None and not (isinstance(v, float) and pd.isna(v)) and v != ""
        return (str(int(float(v))) if ok else ""), _s(r, "SEO Source")
    if canon == "seo_rating":
        return _s(r, "SEO Rating"), _s(r, "SEO Source")
    if canon == "seo_issues":
        return _s(r, "SEO Issues"), _s(r, "SEO Source")
    if canon == "observation":
        return _s(r, "Observation"), _s(r, "Observation Source")
    if canon == "site_content":
        return _s(r, "Site Content"), _s(r, "Site Content Source")
    if canon == "site_title":
        return _s(r, "Site Title"), _s(r, "SEO Source")
    if canon == "meta_description":
        return _s(r, "Meta Description"), _s(r, "SEO Source")
    if canon == "h1":
        return _s(r, "H1"), _s(r, "SEO Source")
    mine = {"sender_name": "name", "agency": "agency", "my_website": "website", "my_email": "email"}
    if canon in mine:
        return (sender.get(mine[canon], "") or "").strip(), "Your details (settings)"
    return "", ""


def lookup(ph, r, extras, sender):
    """Returns (value, source, known)."""
    k = norm_key(ph)
    canon = ALIAS.get(k)
    if canon:
        v, src = field_value(canon, r, sender)
        return v, src, True
    for col, val in (extras or {}).items():
        if norm_key(col) == k:
            return str(val).strip(), f"Your uploaded sheet (column “{col}”)", True
    return "", "", False


def render_template(tpl, r, extras, sender):
    """Replaces only {curly bracket} placeholders. Returns (text, used, missing, unknown)."""
    used, missing, unknown = {}, [], []

    def sub(m):
        ph, label = m.group(0), ph_label(m)
        inner = ph_inner(m)
        v, src, known = lookup(inner, r, extras, sender)
        if not known:
            unknown.append(ph)
            return ph
        if v == "":
            missing.append(label)
            return ph
        used[label] = (v, src)
        if ALIAS.get(norm_key(inner)) == "observation":
            before = m.string[:m.start()].rstrip()
            after = m.string[m.end():m.end() + 1]
            first = v.split(" ", 1)[0]
            if before and before[-1] not in ".!?:\n" and first in ("Your", "You", "There", "There’s", "The", "Only"):
                v = v[0].lower() + v[1:]     # mid-sentence: “still your homepage…”
            if v.endswith(".") and after == ".":
                v = v[:-1]                   # template already adds the full stop
        return v

    return PH_RE.sub(sub, tpl), used, missing, unknown


def attach_emails(df, extras_list, templates, sender):
    """Adds one column per template you provided, plus fill sources and a review flag."""
    active = [(lab, t) for lab, t in zip(TEMPLATE_LABELS, templates) if (t or "").strip()]
    if not active or df.empty:
        return df
    out = df.copy()
    cols = {lab: [] for lab, _ in active}
    fills, reviews = [], []
    for i, r in enumerate(df.to_dict("records")):
        extras = extras_list[i] if i < len(extras_list) else {}
        used_all, missing_all, unknown_all = {}, [], []
        for lab, t in active:
            text, used, missing, unknown = render_template(t, r, extras, sender)
            cols[lab].append(text)
            used_all.update(used)
            missing_all += missing
            unknown_all += unknown
        fills.append(" | ".join(
            f"{ph} → {_short(v, 60)} (source: {src or 'n/a'})" for ph, (v, src) in used_all.items()))
        notes = []
        if missing_all:
            notes.append("Not found for this lead: " + ", ".join(dict.fromkeys(missing_all)))
        if unknown_all:
            notes.append("Placeholder not recognised: " + ", ".join(dict.fromkeys(unknown_all)))
        reviews.append("; ".join(notes))
    for lab, vals in cols.items():
        out[lab] = vals
    out["Email Fill Sources"] = fills
    out["Needs Review"] = reviews
    return out


def fill_table(r, extras, templates, sender):
    """Per-lead breakdown of every placeholder: what it became and where it came from."""
    rows, seen = [], set()
    for lab, t in zip(TEMPLATE_LABELS, templates):
        if not (t or "").strip():
            continue
        for m in PH_RE.finditer(t):
            ph = ph_label(m)
            if ph.lower() in seen:
                continue
            seen.add(ph.lower())
            v, src, known = lookup(ph_inner(m), r, extras, sender)
            if not known:
                rows.append({"Placeholder": ph, "Filled with": "(not recognised, left as is)", "Source": ""})
            elif v == "":
                rows.append({"Placeholder": ph, "Filled with": "(not found, left as is)", "Source": ""})
            else:
                rows.append({"Placeholder": ph, "Filled with": _short(v, 120), "Source": src})
    return pd.DataFrame(rows, columns=["Placeholder", "Filled with", "Source"])


def template_status_line(templates):
    parts = []
    for lab, t in zip(TEMPLATE_LABELS, templates):
        parts.append(f"{lab} {'✓' if (t or '').strip() else '–'}")
    return "  ·  ".join(parts)


# =====================================================================
# SHEET HANDLING
# =====================================================================
def read_any(file):
    name = file.name.lower()
    if name.endswith((".xlsx", ".xls")):
        df = pd.read_excel(file, dtype=str)
    else:
        try:
            df = pd.read_csv(file, dtype=str, encoding="utf-8-sig")
        except UnicodeDecodeError:
            file.seek(0)
            df = pd.read_csv(file, dtype=str, encoding="latin-1")
    df = df.fillna("")
    df.columns = [str(c).strip() for c in df.columns]
    return df


def guess_col(cols, keywords, exclude=()):
    for kw in keywords:
        for c in cols:
            low = c.lower()
            if kw in low and not any(x in low for x in exclude):
                return c
    return None


def dedupe_key(name, raw_url):
    url = normalize_url(raw_url)
    if url:
        host = host_of(url)
        if any(host == h or host.endswith("." + h) for h in SOCIAL_HOSTS):
            return "url:" + url.lower().rstrip("/")
        return "site:" + host
    n = re.sub(r"[^a-z0-9]", "", str(name).lower())
    return "name:" + n if n else None


def safe_cell(v):
    if v is None or (isinstance(v, float) and pd.isna(v)):
        return ""
    if isinstance(v, float) and v.is_integer():
        return str(int(v))
    v = str(v)
    return "'" + v if v[:1] in ("=", "@") else v


# =====================================================================
# EXPORTS
# =====================================================================
def to_xlsx(df):
    from openpyxl.styles import Alignment, Font, PatternFill
    from openpyxl.utils import get_column_letter
    wide = set(TEMPLATE_LABELS) | {"Email Fill Sources", "Needs Review", "SEO Issues", "Observation",
                                   "Name Source", "Email Source", "Observation Source",
                                   "Site Content", "Site Content Source", "Region Source",
                                   "Business Type Source", "SEO Source"}
    buf = io.BytesIO()
    with pd.ExcelWriter(buf, engine="openpyxl") as writer:
        df.to_excel(writer, index=False, sheet_name="Leads")
        ws = writer.sheets["Leads"]
        for cell in ws[1]:
            cell.font = Font(bold=True, color="F7F2E8")
            cell.fill = PatternFill("solid", fgColor="0B1F3A")
            cell.alignment = Alignment(vertical="center")
        ws.freeze_panes = "A2"
        ws.auto_filter.ref = ws.dimensions
        for i, col in enumerate(df.columns, start=1):
            letter = get_column_letter(i)
            if col in wide:
                ws.column_dimensions[letter].width = 60 if col in TEMPLATE_LABELS else 42
                for row in ws.iter_rows(min_row=2, min_col=i, max_col=i):
                    for c in row:
                        c.alignment = Alignment(wrap_text=True, vertical="top")
            else:
                longest = max([len(str(col))] + [len(str(v)) for v in df[col].head(300)])
                ws.column_dimensions[letter].width = min(max(12, longest + 2), 40)
    return buf.getvalue()


def to_pdf(df):
    from reportlab.lib import colors
    from reportlab.lib.pagesizes import A4, landscape
    from reportlab.lib.styles import ParagraphStyle
    from reportlab.platypus import PageBreak, Paragraph, SimpleDocTemplate, Spacer, Table, TableStyle

    navy, cream, gold = colors.HexColor(NAVY), colors.HexColor(CREAM), colors.HexColor(GOLD)
    grey = colors.HexColor("#5B6B80")
    cell = ParagraphStyle("cell", fontName="Helvetica", fontSize=7.5, leading=9.5, textColor=navy)
    head = ParagraphStyle("head", fontName="Helvetica-Bold", fontSize=8, leading=10, textColor=cream)
    title = ParagraphStyle("title", fontName="Helvetica-Bold", fontSize=18, leading=22, textColor=navy)
    sub = ParagraphStyle("sub", fontName="Helvetica", fontSize=9, leading=12, textColor=gold)
    h2 = ParagraphStyle("h2", fontName="Helvetica-Bold", fontSize=14, leading=18, textColor=navy)
    lab = ParagraphStyle("lab", fontName="Helvetica-Bold", fontSize=8, leading=11, textColor=gold)
    body = ParagraphStyle("body", fontName="Helvetica", fontSize=8.5, leading=11.5, textColor=navy)
    small = ParagraphStyle("small", fontName="Helvetica-Oblique", fontSize=7, leading=9, textColor=grey)

    def para(text, style):
        return Paragraph(xml_escape(safe_cell(text)).replace("\n", "<br/>"), style)

    wanted = [("Business Name", 150), ("Business Type", 90), ("Working Region", 90),
              ("Owner Full Name", 100), ("Email", 150), ("Website URL", 150), ("SEO Score", 40)]
    cols = [(c, w) for c, w in wanted if c in df.columns]

    data = [[para(c, head) for c, _ in cols]]
    for _, row in df.iterrows():
        data.append([para(row[c], cell) for c, _ in cols])

    buf = io.BytesIO()
    doc = SimpleDocTemplate(buf, pagesize=landscape(A4), leftMargin=24, rightMargin=24,
                            topMargin=28, bottomMargin=28, title=f"{BRAND} lead list")
    table = Table(data, colWidths=[w for _, w in cols], repeatRows=1)
    table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), navy),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, colors.HexColor("#F3ECDD")]),
        ("LINEBELOW", (0, 0), (-1, -1), 0.25, colors.HexColor("#D9CFBA")),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("TOPPADDING", (0, 0), (-1, -1), 5),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
    ]))
    story = [Paragraph(f"{xml_escape(BRAND)} · Lead list", title),
             Paragraph(f"{len(df)} businesses · prepared {datetime.now():%d %B %Y} · "
                       f"{xml_escape(BRAND_SITE)}", sub),
             Spacer(1, 12), table]

    email_cols = [c for c in TEMPLATE_LABELS if c in df.columns]
    has_obs = "Observation" in df.columns
    if email_cols or has_obs:
        story += [PageBreak(), Paragraph("Lead details", h2), Spacer(1, 6)]
        for _, row in df.iterrows():
            parts = [[Paragraph(
                xml_escape(f"{safe_cell(row.get('Business Name'))}  ·  {safe_cell(row.get('Working Region'))}"
                           f"  ·  {safe_cell(row.get('Email'))}"), head)]]
            if has_obs and safe_cell(row.get("Observation")):
                parts.append([Paragraph("OBSERVATION", lab)])
                parts.append([para(row["Observation"], body)])
                if safe_cell(row.get("Observation Source")):
                    parts.append([para("Source: " + row["Observation Source"], small)])
            for c in email_cols:
                parts.append([Paragraph(xml_escape(c.upper()), lab)])
                parts.append([para(row[c], body)])
            for key, label in (("Email Fill Sources", "Where the details came from"),
                               ("Needs Review", "Needs review")):
                if key in df.columns and safe_cell(row.get(key)):
                    parts.append([para(f"{label}: {row[key]}", small)])
            t = Table(parts, colWidths=[794])
            t.setStyle(TableStyle([
                ("BACKGROUND", (0, 0), (-1, 0), navy),
                ("BOX", (0, 0), (-1, -1), 0.4, colors.HexColor("#D9CFBA")),
                ("LEFTPADDING", (0, 0), (-1, -1), 8), ("RIGHTPADDING", (0, 0), (-1, -1), 8),
                ("TOPPADDING", (0, 0), (-1, -1), 3), ("BOTTOMPADDING", (0, 0), (-1, -1), 3),
            ]))
            story += [t, Spacer(1, 10)]
    doc.build(story)
    return buf.getvalue()


def sheets_configured():
    try:
        return "gcp_service_account" in st.secrets
    except Exception:
        return False


def push_to_sheets(df, sheet_url):
    import gspread
    from google.oauth2.service_account import Credentials
    creds = Credentials.from_service_account_info(
        dict(st.secrets["gcp_service_account"]),
        scopes=["https://www.googleapis.com/auth/spreadsheets",
                "https://www.googleapis.com/auth/drive"])
    gc = gspread.authorize(creds)
    sh = gc.open_by_url(sheet_url)
    title = f"Leads {datetime.now():%d %b %H:%M}"
    rows = [df.columns.tolist()] + [[safe_cell(v) for v in r] for r in df.itertuples(index=False)]
    ws = sh.add_worksheet(title=title, rows=len(rows) + 5, cols=len(df.columns) + 1)
    ws.update(range_name="A1", values=rows, value_input_option="RAW")
    return f"{sh.url}#gid={ws.id}", title


# =====================================================================
# LOGOS (simple inline icons)
# =====================================================================
def _svg_img(svg, size=28):
    b64 = base64.b64encode(svg.encode()).decode()
    return f'<img src="data:image/svg+xml;base64,{b64}" width="{size}" height="{size}" alt=""/>'


_PAGE = '<path d="M6 2h10l6 6v14a2 2 0 0 1-2 2H6a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2z" fill="{c}"/>' \
        '<path d="M16 2l6 6h-4a2 2 0 0 1-2-2z" fill="{c2}"/>'

LOGOS = {
    "CSV": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
           + _PAGE.format(c="#2E7D5B", c2="#8CC5AB")
           + '<text x="13" y="20" text-anchor="middle" font-family="Arial" font-size="6.5" '
             'font-weight="700" fill="#fff">CSV</text></svg>',
    "Excel": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
             '<rect x="2" y="2" width="22" height="22" rx="4" fill="#1D6F42"/>'
             '<path d="M8 8l10 10M18 8L8 18" stroke="#fff" stroke-width="2.4" stroke-linecap="round"/></svg>',
    "Google Sheets": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
                     + _PAGE.format(c="#0F9D58", c2="#87CEAC")
                     + '<rect x="8" y="12" width="10" height="8" fill="#fff"/>'
                       '<path d="M8 14.7h10M8 17.3h10M12.2 12v8" stroke="#0F9D58" stroke-width="1"/></svg>',
    "PDF": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
           + _PAGE.format(c="#E2231A", c2="#F5A19D")
           + '<text x="13" y="20" text-anchor="middle" font-family="Arial" font-size="6.5" '
             'font-weight="700" fill="#fff">PDF</text></svg>',
    "JSON": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
            '<rect x="2" y="2" width="22" height="22" rx="5" fill="#2B2B2B"/>'
            '<text x="13" y="18" text-anchor="middle" font-family="Arial" font-size="12" '
            'font-weight="700" fill="#F5C542">{ }</text></svg>',
    "Copy": '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 26 26">'
            '<rect x="4" y="5" width="16" height="19" rx="3" fill="#0B1F3A"/>'
            '<rect x="8" y="2" width="8" height="5" rx="2" fill="#B8924A"/>'
            '<path d="M8 12h8M8 15.5h8M8 19h5" stroke="#F7F2E8" stroke-width="1.4" '
            'stroke-linecap="round"/></svg>',
}
BRAND_LOGO = ('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 44 44">'
              '<circle cx="22" cy="22" r="20" fill="none" stroke="#B8924A" stroke-width="1.6"/>'
              '<text x="22" y="30" text-anchor="middle" font-family="Georgia, serif" font-size="23" '
              'font-weight="700" fill="#F7F2E8">B</text></svg>')


# =====================================================================
# DESIGN
# =====================================================================
CSS = """
<style>
@import url('https://fonts.googleapis.com/css2?family=Fraunces:opsz,wght@9..144,400;9..144,500;9..144,600&family=Inter:wght@400;500;600&display=swap');

:root { --navy:#0B1F3A; --navy2:#14304F; --cream:#F7F2E8; --cream2:#EFE7D6;
        --gold:#B8924A; --line:#D9CFBA; --muted:#5B6B80; }

html, body, .stApp, .stApp p, .stApp label, .stApp input, .stApp textarea, .stApp button,
.stApp li, .stApp td, .stApp th { font-family: 'Inter', -apple-system, sans-serif; }
[data-testid="stIconMaterial"], .material-symbols-rounded, .material-icons {
        font-family: 'Material Symbols Rounded', 'Material Icons' !important; }
.stApp { background: var(--cream); color: var(--navy); }
.block-container { max-width: 1180px; padding-top: 1.6rem; padding-bottom: 3rem; }
header[data-testid="stHeader"] { background: transparent; }
footer { visibility: hidden; }

h1, h2, h3, h4 { font-family: 'Fraunces', Georgia, serif !important; color: var(--navy);
                 letter-spacing: -0.01em; font-weight: 500; }

.hero { background: linear-gradient(135deg, #0B1F3A 0%, #14304F 100%);
        border-radius: 22px; padding: 34px 52px 46px 52px; margin-bottom: 34px;
        box-shadow: 0 18px 40px rgba(11,31,58,.18); position: relative; overflow: hidden; }
.hero:after { content:""; position:absolute; right:-80px; bottom:-120px; width:300px; height:300px;
              border-radius:50%; border:1px solid rgba(184,146,74,.45); }
.hero .bar { display:flex; align-items:center; justify-content:space-between; gap:20px;
             margin-bottom: 38px; flex-wrap: wrap; }
.hero .brand { display:flex; align-items:center; gap:12px; }
.hero .brand .wm { color: var(--cream); font-family:'Fraunces',serif; font-size: 19px;
                   letter-spacing: .18em; text-transform: uppercase; font-weight: 500; }
.hero .links { display:flex; gap: 22px; font-size: 13.5px; }
.hero .links a { color: #E6D3A8 !important; text-decoration: none; border-bottom: 1px solid rgba(230,211,168,.35); }
.hero .links a:hover { color: #fff !important; border-color: #fff; }
.hero .eyebrow { color: var(--gold); font-size: 12px; letter-spacing: .22em; font-weight: 600;
                 text-transform: uppercase; margin-bottom: 14px; }
.hero h1 { font-family:'Fraunces',serif !important; color: var(--cream) !important; font-size: 44px;
           line-height: 1.1; margin: 0 0 14px 0; font-weight: 500; }
.hero p { color: #D9D2C0; font-size: 16px; max-width: 660px; line-height: 1.6; margin: 0; }

.sec { display:flex; align-items:baseline; gap:16px; margin: 42px 0 14px 0;
       border-bottom: 1px solid var(--line); padding-bottom: 12px; }
.sec .num { font-family:'Fraunces',serif; color: var(--gold); font-size: 15px; letter-spacing: .12em; }
.sec .ttl { font-family:'Fraunces',serif; font-size: 27px; color: var(--navy); font-weight: 500; }
.sec .sub { color: var(--muted); font-size: 14px; margin-left: auto; }

[data-testid="stFileUploader"] section { background: #FBF8F1; border: 1.5px dashed var(--gold);
        border-radius: 16px; padding: 26px; }
[data-testid="stFileUploader"] section:hover { background: #fff; }

.stButton > button, .stDownloadButton > button, .stLinkButton > a {
        background: var(--navy) !important; color: var(--cream) !important; border: 1px solid var(--navy) !important;
        border-radius: 12px !important; padding: .7rem 1.4rem !important; font-weight: 600 !important;
        letter-spacing: .01em; transition: all .18s ease; box-shadow: 0 6px 16px rgba(11,31,58,.16); }
.stButton > button:hover, .stDownloadButton > button:hover, .stLinkButton > a:hover {
        background: var(--gold) !important; border-color: var(--gold) !important; color: var(--navy) !important;
        transform: translateY(-1px); }
.stButton > button p, .stDownloadButton > button p, .stLinkButton > a p { color: inherit !important; }

[data-testid="stMetric"] { background: #FBF8F1; border: 1px solid var(--line); border-radius: 16px;
        padding: 18px 20px; }
[data-testid="stMetricLabel"] p { color: var(--muted); font-size: 12px; letter-spacing: .08em;
        text-transform: uppercase; font-weight: 600; }
[data-testid="stMetricValue"] { font-family: 'Fraunces', serif; color: var(--navy); font-weight: 500; }

[data-testid="stExpander"] { background: #FBF8F1; border: 1px solid var(--line); border-radius: 14px; }
[data-baseweb="select"] > div, .stTextInput input, .stTextArea textarea { background: #FBF8F1 !important;
        border-color: var(--line) !important; border-radius: 10px !important; }
[data-testid="stDataFrame"] { border: 1px solid var(--line); border-radius: 14px; overflow: hidden; }
.stAlert { border-radius: 12px; }
.note { color: var(--muted); font-size: 13px; line-height: 1.6; }
.chips { color: var(--navy); font-size: 14px; background:#FBF8F1; border:1px solid var(--line);
         border-radius: 12px; padding: 12px 16px; margin-top: 12px; }
.chips b { color: var(--gold); letter-spacing:.06em; font-size: 12px; text-transform: uppercase; margin-right: 10px; }

.xcard { display:flex; align-items:center; gap:12px; background:#FBF8F1; border:1px solid var(--line);
         border-radius: 14px 14px 0 0; padding: 14px 16px; margin-top: 10px; }
.xcard .xn { font-weight:600; font-size:15px; color: var(--navy); }
.xcard .xs { font-size:12px; color: var(--muted); }
.xbody { border:1px solid var(--line); border-top: none; border-radius: 0 0 14px 14px;
         background:#FBF8F1; padding: 4px 16px 16px 16px; margin-bottom: 8px; }

.foot { text-align:center; color: var(--muted); font-size: 13px; margin-top: 56px; padding-top: 22px;
        border-top: 1px solid var(--line); }
.foot a { color: var(--navy) !important; text-decoration: none; border-bottom: 1px solid var(--gold); }
</style>
"""


def section(num, title, sub=""):
    st.markdown(
        f'<div class="sec"><span class="num">{num}</span><span class="ttl">{title}</span>'
        f'<span class="sub">{sub}</span></div>', unsafe_allow_html=True)


def export_card(logo_key, name, sub):
    st.markdown(f'<div class="xcard">{_svg_img(LOGOS[logo_key], 30)}'
                f'<div><div class="xn">{name}</div><div class="xs">{sub}</div></div></div>',
                unsafe_allow_html=True)


# =====================================================================
# TEMPLATE POP-UP
# =====================================================================
def _templates():
    if "templates" not in st.session_state:
        st.session_state["templates"] = ["", "", "", ""]
    return st.session_state["templates"]


def _step_key():
    # A fresh widget key for every screen of the pop-up, so no old widget state can leak in.
    return f"tpl_in_{st.session_state.get('tpl_nav', 0)}"


def _save_current(step):
    k = _step_key()
    if k in st.session_state:
        st.session_state["templates"][step] = st.session_state[k]


def _on_tpl_change(step):
    _save_current(step)


def _go(step_to):
    st.session_state["tpl_step"] = step_to
    st.session_state["tpl_nav"] = st.session_state.get("tpl_nav", 0) + 1
    st.rerun(scope="fragment")


def _finish():
    st.session_state["tpl_decided"] = True
    if st.session_state.pop("tpl_start_after", False):
        st.session_state["start_requested"] = True
    st.rerun()


@st.dialog("Your email templates", width="large")
def template_dialog():
    templates = _templates()
    step = st.session_state.get("tpl_step", 0)

    st.progress((step + 1) / 4, text=f"Step {step + 1} of 4")
    st.markdown(f"### Enter your {TEMPLATE_LABELS[step].lower()}")
    st.caption("Paste your email here, with the subject line if you like. Anything inside { } or {{ }} is "
               "filled in for each business. Text without curly brackets is never changed. "
               "Leave a step empty if you don’t need it.")
    st.text_area("Template", value=templates[step], key=_step_key(), height=280,
                 label_visibility="collapsed", placeholder="Hi {name},\n\n{observation}\n\n...",
                 on_change=_on_tpl_change, args=(step,))
    with st.expander("Placeholders you can use"):
        st.markdown(
            "Single `{name}` or double `{{name}}` curly brackets both work.  \n"
            "`{name}` `{first name}` `{full name}` `{last name}` (becomes “there” if no owner name is found)  \n"
            "`{business name}` `{business type}` `{region}` `{website}` `{email}`  \n"
            "`{seo score}` `{seo rating}` `{seo issues}` `{observation}` `{site content}` "
            "`{site title}` `{meta description}`  \n"
            "`{my name}` `{agency}` `{my website}` `{my email}` (from “Your details” in Advanced settings)  \n"
            "Any column in your uploaded sheet also works, for example `{phone}`.")

    c1, c2, c3 = st.columns([1, 1.4, 1])
    if c1.button("Back", disabled=step == 0, key=f"tpl_back_{step}"):
        _save_current(step)
        _go(step - 1)
    if c2.button("Skip (leads only)", key=f"tpl_skip_{step}"):
        st.session_state["templates"] = ["", "", "", ""]
        _finish()
    if c3.button("Next" if step < 3 else "Finish", key=f"tpl_next_{step}"):
        _save_current(step)
        if step < 3:
            _go(step + 1)
        else:
            _finish()


def open_template_dialog(start_after):
    st.session_state["tpl_step"] = 0
    st.session_state["tpl_nav"] = st.session_state.get("tpl_nav", 0) + 1
    st.session_state["tpl_start_after"] = start_after
    template_dialog()


# =====================================================================
# APP
# =====================================================================
st.set_page_config(page_title=f"{BRAND} · Leads & Email Generation Tool", page_icon="📈", layout="wide")
st.markdown(CSS, unsafe_allow_html=True)
st.markdown(
    '<div class="hero"><div class="bar"><div class="brand">' + _svg_img(BRAND_LOGO, 44)
    + f'<span class="wm">{BRAND}</span></div><div class="links">'
      f'<a href="{BRAND_SITE}" target="_blank">bhaiseo.com</a>'
      f'<a href="mailto:{BRAND_EMAIL}">{BRAND_EMAIL}</a></div></div>'
      f'<div class="eyebrow">{BRAND} · Lead Intelligence</div>'
      '<h1>Bhai SEO Leads &amp; Email<br>Generation Tool</h1>'
      '<p>Upload your scraped sheets. We find each business’s email and owner, score its homepage, '
      'spot a real observation, and write your emails from your own templates, with the source of '
      'every detail so you can double-check it.</p></div>', unsafe_allow_html=True)

section("01", "Upload", "CSV or Excel · several files at once")
files = st.file_uploader("Upload your sheets", type=["csv", "xlsx", "xls"],
                         accept_multiple_files=True, label_visibility="collapsed")

with st.expander("Advanced settings"):
    a1, a2, a3 = st.columns(3)
    workers = a1.slider("Sites processed at once", 2, 16, 8)
    max_pages = a2.slider("Extra pages checked per site", 1, 6, 4,
                          help="Contact, About and Team pages.")
    timeout = a3.slider("Seconds to wait per page", 5, 30, 12)
    drop_unreachable = st.checkbox(
        "Remove leads with no website or no email", value=True,
        help="Leads are never removed for a good SEO score or a good-looking site.")
    psi_on = st.checkbox(
        "Also run Google PageSpeed on each lead (slower)", value=False,
        help="Adds Google's mobile performance and SEO scores. Roughly 10 extra minutes per 200 leads.")
    psi_key = st.text_input("Google PageSpeed API key (optional)", type="password",
                            help="Free from Google Cloud. Without a key, Google limits how many checks you can run.")
    st.markdown("**Your details** (used for `{my name}`, `{agency}`, `{my website}`, `{my email}` in templates)")
    d1, d2 = st.columns(2)
    sender = {
        "name": d1.text_input("Your name", value=""),
        "agency": d2.text_input("Agency name", value=BRAND),
        "website": d1.text_input("Your website", value=BRAND_SITE),
        "email": d2.text_input("Your email", value=BRAND_EMAIL),
    }

if files:
    frames, read_errors = [], []
    for f in files:
        try:
            frames.append(read_any(f))
        except Exception as e:
            read_errors.append(f"{f.name}: {e}")
    for msg in read_errors:
        st.error(f"Could not read {msg}")

    if frames:
        raw = pd.concat(frames, ignore_index=True).fillna("")
        cols = list(raw.columns)

        section("02", "Check the columns", f"{len(raw)} rows loaded from {len(frames)} file(s)")
        none_opt = "(none)"
        opts = [none_opt] + cols

        def idx(guess):
            return opts.index(guess) if guess in opts else 0

        g_name = guess_col(cols, ["business name", "company", "business", "title", "name"],
                           exclude=("full", "first", "last"))
        g_url = guess_col(cols, ["website url", "webiste", "website", "url", "web", "site"])
        g_cat = guess_col(cols, ["category", "industry", "type"])
        g_addr = guess_col(cols, ["address", "location", "suburb", "city", "region"])
        g_mail = guess_col(cols, ["email", "e-mail"], exclude=("check", "source"))

        c1, c2, c3, c4, c5 = st.columns(5)
        col_name = c1.selectbox("Business name", opts, index=idx(g_name))
        col_url = c2.selectbox("Website URL", opts, index=idx(g_url))
        col_cat = c3.selectbox("Category (optional)", opts, index=idx(g_cat))
        col_addr = c4.selectbox("Address (optional)", opts, index=idx(g_addr))
        col_mail = c5.selectbox("Email (optional)", opts, index=idx(g_mail))

        if col_name == none_opt or col_url == none_opt:
            st.warning("Please choose the Business name and Website URL columns.")
        else:
            work = pd.DataFrame({
                "Business Name": raw[col_name].astype(str).str.strip(),
                "Website URL": raw[col_url].astype(str).str.strip(),
                "_cat": raw[col_cat].astype(str) if col_cat != none_opt else "",
                "_addr": raw[col_addr].astype(str) if col_addr != none_opt else "",
                "_semail": raw[col_mail].astype(str) if col_mail != none_opt else "",
            })
            work["_row"] = raw.index
            work = work[(work["Business Name"] != "") | (work["Website URL"] != "")]
            work["_key"] = [dedupe_key(n, u) for n, u in zip(work["Business Name"], work["Website URL"])]
            before = len(work)
            work = work[work["_key"].isna() | ~work["_key"].duplicated(keep="first")]
            removed_pre = before - len(work)
            work = work.reset_index(drop=True)

            section("03", "Process", f"{len(work)} unique businesses · {removed_pre} repeats removed")
            b1, b2, _sp = st.columns([1, 1, 2])
            start_clicked = b1.button("Start processing")
            tpl_clicked = b2.button("✉  Email templates")
            tpl = _templates()
            if st.session_state.get("tpl_decided"):
                chip = template_status_line(tpl) if any(t.strip() for t in tpl) else "Skipped: leads only"
            else:
                chip = "Not set yet. You’ll be asked when you click Start (you can skip)."
            st.markdown(f'<div class="chips"><b>Email templates</b>{chip}</div>', unsafe_allow_html=True)

            should_start = False
            if tpl_clicked:
                open_template_dialog(start_after=False)
            elif start_clicked:
                if st.session_state.get("tpl_decided"):
                    should_start = True
                else:
                    open_template_dialog(start_after=True)
            if st.session_state.pop("start_requested", False):
                should_start = True

            if should_start:
                total = len(work)
                results = {}
                progress = st.progress(0.0, text="Starting...")
                with ThreadPoolExecutor(max_workers=workers) as ex:
                    futs = {
                        ex.submit(process_site, r["Business Name"], r["Website URL"], r["_cat"],
                                  r["_addr"], timeout, max_pages, psi_on, psi_key, r["_semail"]): i
                        for i, r in work.iterrows()
                    }
                    for n, fut in enumerate(as_completed(futs), start=1):
                        i = futs[fut]
                        try:
                            results[i] = fut.result()
                        except Exception as e:  # one bad site never stops the run
                            results[i] = {"Status": f"Error: {e}"}
                        progress.progress(n / total, text=f"{n} of {total} businesses done")
                progress.empty()

                for c in LEAD_COLS:
                    work[c] = [results.get(i, {}).get(c, None) for i in range(len(work))]
                for c in LEAD_COLS:
                    if c not in NUMERIC_COLS:
                        work[c] = work[c].fillna("")
                for c in NUMERIC_COLS:
                    work[c] = pd.to_numeric(work[c], errors="coerce")

                before2 = len(work)
                dup_email = (work["Email"] != "") & work["Email"].duplicated(keep="first")
                work = work[~dup_email].reset_index(drop=True)
                removed_post = before2 - len(work)

                has_site = work["Website URL"].str.strip() != ""
                has_email = work["Email"] != ""
                keep = (has_site & has_email) if drop_unreachable else pd.Series(True, index=work.index)
                kept_full = work[keep].reset_index(drop=True)
                dropped = work[~keep].reset_index(drop=True)

                extras = [raw.loc[r].to_dict() for r in kept_full["_row"]]
                hidden = ["_cat", "_addr", "_semail", "_key", "_row"]
                st.session_state["results"] = kept_full.drop(columns=hidden)
                st.session_state["extras"] = extras
                st.session_state["removed"] = dropped.drop(columns=hidden)
                st.session_state["stats"] = {
                    "uploaded": before, "dupes": removed_pre + removed_post, "noemail": len(dropped),
                }
                st.rerun()

if "results" in st.session_state:
    base_df = st.session_state["results"]
    extras_list = st.session_state.get("extras", [])
    dropped = st.session_state["removed"]
    stats = st.session_state["stats"]
    templates = _templates()
    df = attach_emails(base_df, extras_list, templates, sender)
    df["_pos"] = range(len(df))
    email_cols = [c for c in TEMPLATE_LABELS if c in df.columns]

    section("04", "Your leads", "Filter, review and export")

    m1, m2, m3, m4, m5 = st.columns(5)
    m1.metric("Rows uploaded", stats["uploaded"])
    m2.metric("Repeats removed", stats["dupes"])
    m3.metric("No email / website", stats["noemail"])
    m4.metric("Leads ready", len(df))
    m5.metric("With owner name", int((df["Owner Full Name"] != "").sum()))
    st.write("")

    f1, f2, f3 = st.columns(3)
    types = sorted(df["Business Type"].unique())
    regions = sorted([r for r in df["Working Region"].unique() if r])
    ratings = [r for r in ["Weak", "Average", "Strong"] if r in set(df["SEO Rating"])]
    pick_types = f1.multiselect("Business type", types, default=types)
    pick_regions = f2.multiselect("Working region (empty = all)", regions)
    pick_ratings = f3.multiselect("SEO rating (empty = all)", ratings)
    show_details = st.checkbox("Show sources and checks (to verify results)")

    mask = df["Business Type"].isin(pick_types)
    if pick_regions:
        mask &= df["Working Region"].isin(pick_regions)
    if pick_ratings:
        mask &= df["SEO Rating"].isin(pick_ratings)
    full_view = df[mask].reset_index(drop=True)

    main_cols = ["Business Name", "Business Type", "Working Region", "Owner Full Name",
                 "Owner First Name", "Owner Last Name", "Email", "Website URL",
                 "SEO Score", "SEO Rating", "SEO Issues", "Observation"]
    source_cols = ["Observation Type", "Site Structure", "Name Source", "Email Source", "Email Check",
                   "Business Type Source",
                   "Region Source", "SEO Source", "Observation Source", "Site Content",
                   "Site Content Source", "Other Regions", "Skipped Emails", "Status"]
    if df["PageSpeed Performance"].notna().any():
        source_cols = ["PageSpeed Performance", "PageSpeed SEO"] + source_cols
    review_cols = [c for c in ["Email Fill Sources", "Needs Review"] if c in df.columns]
    show_cols = main_cols + (source_cols + review_cols if show_details else [])
    view = full_view[show_cols]

    st.dataframe(
        view, hide_index=True,
        column_config={
            "Website URL": st.column_config.LinkColumn(
                "Website URL", display_text=r"https?://(?:www\.)?([^/]+)"),
            "SEO Score": st.column_config.ProgressColumn(
                "SEO Score", min_value=0, max_value=100, format="%d"),
        })
    st.markdown(
        f'<div class="note">Showing {len(view)} of {len(df)} leads. The SEO score is a 100-point check of '
        'each homepage (title, description, headings, mobile tag, schema, speed and more). It is a guide, '
        'not a ranking. The observation is a real finding from the homepage, and its source page and '
        'section are listed under “Show sources and checks”. No lead is removed for a good score.</div>',
        unsafe_allow_html=True)

    if len(dropped):
        st.write("")
        with st.expander(f"Removed leads ({len(dropped)}): no usable email or website"):
            blocked = int(dropped["Status"].str.contains("Blocked").sum())
            if blocked:
                st.info(f"{blocked} sites blocked automatic access. They may still have an email, "
                        "so open those by hand if you want them.")
            st.dataframe(dropped[["Business Name", "Website URL", "Status"]], hide_index=True)

    # ------------------------------------------------------------------ emails
    section("05", "Emails", "Written from your templates")
    e1, e2 = st.columns([1, 3])
    if e1.button("✉  Add or edit templates", key="edit_templates_results"):
        open_template_dialog(start_after=False)
    e2.markdown(f'<div class="chips" style="margin-top:0"><b>Templates</b>'
                f'{template_status_line(templates) if any(t.strip() for t in templates) else "None added. Leads only."}'
                '</div>', unsafe_allow_html=True)

    if email_cols and len(full_view):
        need = int((full_view["Needs Review"] != "").sum())
        st.markdown(f'<div class="note">{len(full_view)} leads have emails written. '
                    f'{need} need a quick review (a detail the template asked for was not found). '
                    'Only text inside { } was changed.</div>', unsafe_allow_html=True)
        names = [f"{i + 1}. {n}" for i, n in enumerate(full_view["Business Name"])]
        pick = st.selectbox("Preview a lead", names)
        i = names.index(pick)
        row = full_view.iloc[i]
        pos = int(row["_pos"])
        ext = extras_list[pos] if pos < len(extras_list) else {}
        for lab in email_cols:
            st.markdown(f"**{lab}**")
            try:
                st.code(row[lab], language=None, wrap_lines=True)
            except TypeError:
                st.code(row[lab], language=None)
        st.markdown("**Where each detail came from**")
        st.dataframe(fill_table(row.to_dict(), ext, templates, sender), hide_index=True)
        if row["Needs Review"]:
            st.warning(row["Needs Review"])
    elif not email_cols:
        st.markdown('<div class="note">Click “Add or edit templates” to write emails for these leads. '
                    'Your leads stay exactly as they are.</div>', unsafe_allow_html=True)

    # ------------------------------------------------------------------ export
    section("06", "Export", "Choose a format")
    include_sources = st.checkbox("Include sources and checks in the export", value=True)
    export_cols = main_cols + email_cols
    if email_cols:
        export_cols += ["Needs Review"]
    if include_sources:
        export_cols += source_cols + [c for c in ["Email Fill Sources"] if c in df.columns]
    export_cols = list(dict.fromkeys(export_cols))
    export_df = full_view[export_cols].copy()
    clean = export_df.apply(lambda col: col.map(safe_cell))
    stamp = f"{datetime.now():%Y-%m-%d}"
    XLSX_MIME = "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet"

    r1 = st.columns(3)
    with r1[0]:
        export_card("CSV", "CSV", "Opens anywhere")
        st.download_button("Download CSV", clean.to_csv(index=False).encode("utf-8-sig"),
                           file_name=f"bhai-seo-leads_{stamp}.csv", mime="text/csv", key="dl_csv")
    with r1[1]:
        export_card("Excel", "Excel", "Formatted workbook")
        st.download_button("Download Excel", to_xlsx(clean), file_name=f"bhai-seo-leads_{stamp}.xlsx",
                           mime=XLSX_MIME, key="dl_xlsx")
    with r1[2]:
        export_card("Google Sheets", "Google Sheets", "Import in 3 clicks")
        st.download_button("Download for Sheets", to_xlsx(clean),
                           file_name=f"bhai-seo-leads-for-sheets_{stamp}.xlsx", mime=XLSX_MIME,
                           key="dl_sheets")
        st.link_button("Open a blank Google Sheet", "https://sheets.new")
    r2 = st.columns(3)
    with r2[0]:
        export_card("PDF", "PDF", "Table + email pages")
        st.download_button("Download PDF", to_pdf(export_df), file_name=f"bhai-seo-leads_{stamp}.pdf",
                           mime="application/pdf", key="dl_pdf")
    with r2[1]:
        export_card("JSON", "JSON", "For developers and tools")
        st.download_button(
            "Download JSON",
            export_df.where(export_df.notna(), None).to_json(orient="records", indent=2, force_ascii=False),
            file_name=f"bhai-seo-leads_{stamp}.json", mime="application/json", key="dl_json")
    with r2[2]:
        export_card("Copy", "Copy & paste", "Straight into Sheets or Excel")
        show_copy = st.toggle("Show copy box", key="show_copy")

    st.markdown('<div class="note">Google Sheets: download the file, open a blank Google Sheet, then choose '
                'File, Import, Upload.</div>', unsafe_allow_html=True)
    if show_copy:
        tsv = clean.to_csv(sep="\t", index=False)
        st.code(tsv, language=None)
        st.markdown('<div class="note">Use the copy icon at the top right of the box, then paste into '
                    'Google Sheets or Excel.</div>', unsafe_allow_html=True)
    if sheets_configured():
        with st.expander("One-click send to Google Sheets"):
            sheet_url = st.text_input("Paste the link of your Google Sheet",
                                      placeholder="https://docs.google.com/spreadsheets/d/...")
            if st.button("Send to Google Sheets"):
                if not sheet_url.strip():
                    st.warning("Paste your Google Sheet link first.")
                else:
                    try:
                        link, tab = push_to_sheets(clean, sheet_url.strip())
                        st.success(f"Sent. A new tab called “{tab}” was added.")
                        st.markdown(f"[Open the sheet]({link})")
                    except Exception as e:
                        st.error(f"Could not send to Google Sheets: {e}")

    st.write("")
    if st.button("Clear results and start over"):
        for k in ("results", "removed", "stats", "extras"):
            st.session_state.pop(k, None)
        st.rerun()

st.markdown(
    f'<div class="foot">{BRAND} · <a href="{BRAND_SITE}" target="_blank">bhaiseo.com</a> · '
    f'<a href="mailto:{BRAND_EMAIL}">{BRAND_EMAIL}</a></div>', unsafe_allow_html=True)
