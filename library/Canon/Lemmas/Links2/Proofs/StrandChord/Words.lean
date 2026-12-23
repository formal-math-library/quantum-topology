import Canon.Lemmas.StrandChord.Lifts
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Inclusion

/-!
# Chord diagrams on strands drawn by words

The official chord diagrams on strands (`StrandChord.Diagram`) are finite sets of chords, whose ends
are points with a strand and a height. The proofs write a chord diagram by words: along each strand
they list the names of the chords that end there. Here a family of words gives a diagram, and every
diagram comes from a family of words, unique up to the names of the chords.

## Main statements

* `Published2.Links.StrandWords.ofWords`: the diagram of a family of words, with its chords
  (`mk_mem_chords_ofWords`), end points (`count_ofWords`) and degree (`degree_ofWords`).
* `Published2.Links.StrandWords.ofRaw_joined_marks`: the letters may be put at any increasing
  heights.
* `Published2.Links.StrandWords.exists_ofWords_eq`: every diagram is drawn by words.
* `Published2.Links.StrandWords.exists_equiv_of_ofWords_eq`: two families of words with the same
  diagram differ by a renaming of the chords.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- The chords that join two different places with the same letter, for a finite set of places
with letters. -/
def joined (E : Finset ((ι × ℕ) × α)) : Finset (Sym2 (ι × ℕ)) :=
  ((E ×ˢ E).filter fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 = q.2.2).image fun q => s(q.1.1, q.2.1)

theorem mk_mem_joined {E : Finset ((ι × ℕ) × α)} {x y : ι × ℕ} :
    s(x, y) ∈ joined E ↔ x ≠ y ∧ ∃ a, (x, a) ∈ E ∧ (y, a) ∈ E := by
  simp only [joined, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨u, a⟩, v, b⟩, ⟨⟨hu, hv⟩, huv, hab⟩, h⟩
    simp only at hab huv h
    subst hab
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huv, a, hu, hv⟩
    · exact ⟨huv.symm, a, hv, hu⟩
  · rintro ⟨hxy, a, hx, hy⟩
    exact ⟨⟨⟨x, a⟩, y, a⟩, ⟨⟨hx, hy⟩, hxy, rfl⟩, rfl⟩

/-- Every place carries one letter, and no letter is carried by three places. -/
structure IsPaired (E : Finset ((ι × ℕ) × α)) : Prop where
  /-- A place carries one letter. -/
  letter_eq : ∀ {x a b}, (x, a) ∈ E → (x, b) ∈ E → a = b
  /-- A letter is carried by at most two places. -/
  place_eq : ∀ {a x y z}, (x, a) ∈ E → (y, a) ∈ E → (z, a) ∈ E → x ≠ y → x ≠ z → y = z

theorem IsPaired.isValid {E : Finset ((ι × ℕ) × α)} (h : IsPaired E) : Raw.IsValid (joined E) := by
  constructor
  · intro c hc
    induction c using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff]
      exact (mk_mem_joined.1 hc).1
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Sym2.mem_toFinset] at hx hx'
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := hx'
    obtain ⟨hxy, a, hxa, hya⟩ := mk_mem_joined.1 hc
    obtain ⟨hxz, b, hxb, hzb⟩ := mk_mem_joined.1 hc'
    obtain rfl := h.letter_eq hxa hxb
    exact hne (by rw [h.place_eq hxa hya hzb hxy hxz])

/-- Moving the places by a map that is injective on them moves the chords. -/
theorem joined_image {E : Finset ((ι × ℕ) × α)} {φ : ι × ℕ → κ × ℕ}
    (hφ : ∀ p ∈ E, ∀ q ∈ E, φ p.1 = φ q.1 → p.1 = q.1) :
    joined (E.image (Prod.map φ id)) = (joined E).image (Sym2.map φ) := by
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_joined, Finset.mem_image]
    constructor
    · rintro ⟨hxy, a, hx, hy⟩
      obtain ⟨⟨u, a'⟩, hu, hux⟩ := Finset.mem_image.1 hx
      obtain ⟨⟨v, a''⟩, hv, hvy⟩ := Finset.mem_image.1 hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hux
      obtain ⟨rfl, h⟩ := Prod.mk.inj hvy
      simp only [id] at h hv
      subst h
      exact ⟨s(u, v), mk_mem_joined.2 ⟨fun h => hxy (congrArg φ h), _, hu, hv⟩, rfl⟩
    · rintro ⟨d, hd, hdc⟩
      induction d using Sym2.ind with
      | _ u v =>
        obtain ⟨huv, a, hu, hv⟩ := mk_mem_joined.1 hd
        have hu' : (φ u, a) ∈ E.image (Prod.map φ id) := Finset.mem_image_of_mem (Prod.map φ id) hu
        have hv' : (φ v, a) ∈ E.image (Prod.map φ id) := Finset.mem_image_of_mem (Prod.map φ id) hv
        have hne : φ u ≠ φ v := fun h => huv (hφ _ hu _ hv h)
        rw [Sym2.map_mk, Sym2.eq_iff] at hdc
        rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, a, hu', hv'⟩
        · exact ⟨hne.symm, a, hv', hu'⟩

omit [DecidableEq α] in
theorem mem_rename {E : Finset ((ι × ℕ) × α)} {e : α → β} {x : ι × ℕ} {b : β} :
    (x, b) ∈ E.image (Prod.map id e) ↔ ∃ a, (x, a) ∈ E ∧ e a = b := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, a⟩, hu, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨a, hu, rfl⟩
  · rintro ⟨a, hx, rfl⟩
    exact ⟨(x, a), hx, rfl⟩

/-- Renaming the letters injectively does not change the chords. -/
theorem joined_rename {E : Finset ((ι × ℕ) × α)} {e : α → β} (he : Function.Injective e) :
    joined (E.image (Prod.map id e)) = joined E := by
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_joined, mk_mem_joined]
    refine and_congr_right fun _ => ?_
    simp only [mem_rename]
    constructor
    · rintro ⟨b, ⟨a, hx, rfl⟩, a', hy, h⟩
      exact ⟨a, hx, he h ▸ hy⟩
    · rintro ⟨a, hx, hy⟩
      exact ⟨e a, ⟨a, hx, rfl⟩, a, hy, rfl⟩

/-- A new place with the letter of exactly one of the given places adds one chord. -/
theorem joined_insert {E : Finset ((ι × ℕ) × α)} {x y : ι × ℕ} {a : α} (hx : (x, a) ∈ E)
    (hu : ∀ z, (z, a) ∈ E → z = x) (hxy : x ≠ y) :
    joined (insert (y, a) E) = insert s(x, y) (joined E) := by
  ext c
  induction c using Sym2.ind with
  | _ u v =>
    rw [mk_mem_joined, Finset.mem_insert, mk_mem_joined]
    simp only [Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, b, ⟨rfl, rfl⟩ | hub, ⟨rfl, hb⟩ | hvb⟩
      · exact absurd rfl huv
      · exact Or.inl (by rw [hu v hvb, Sym2.eq_swap])
      · subst hb
        exact Or.inl (by rw [hu u hub])
      · exact Or.inr ⟨huv, b, hub, hvb⟩
    · rintro (h | ⟨huv, b, hub, hvb⟩)
      · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hxy, a, Or.inr hx, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hxy.symm, a, Or.inl ⟨rfl, rfl⟩, Or.inr hx⟩
      · exact ⟨huv, b, Or.inr hub, Or.inr hvb⟩

/-- A new place with a new letter adds no chord. -/
theorem joined_insert_new {E : Finset ((ι × ℕ) × α)} {y : ι × ℕ} {a : α} (ha : ∀ z, (z, a) ∉ E) :
    joined (insert (y, a) E) = joined E := by
  ext c
  induction c using Sym2.ind with
  | _ u v =>
    rw [mk_mem_joined, mk_mem_joined]
    simp only [Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, b, ⟨rfl, rfl⟩ | hub, ⟨rfl, hb⟩ | hvb⟩
      · exact absurd rfl huv
      · exact absurd hvb (ha v)
      · exact absurd (hb ▸ hub) (ha u)
      · exact ⟨huv, b, hub, hvb⟩
    · rintro ⟨huv, b, hub, hvb⟩
      exact ⟨huv, b, Or.inr hub, Or.inr hvb⟩

section Marks

variable [Fintype ι]

/-- The places with letters of a family of words, one on each strand, whose letters come with
heights. -/
def marks (L : ι → List (ℕ × α)) : Finset ((ι × ℕ) × α) :=
  Finset.univ.biUnion fun s => ((L s).map fun p => ((s, p.1), p.2)).toFinset

theorem mem_marks {L : ι → List (ℕ × α)} {x : ι × ℕ} {a : α} :
    (x, a) ∈ marks L ↔ (x.2, a) ∈ L x.1 := by
  simp only [marks, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨s, h, b, hb, rfl, rfl⟩
    exact hb
  · intro h
    exact ⟨x.1, x.2, a, h, rfl, rfl⟩

/-- The heights increase strictly along every word. -/
def Increasing (L : ι → List (ℕ × α)) : Prop :=
  ∀ s, ((L s).map Prod.fst).Pairwise (· < ·)

omit [DecidableEq ι] [DecidableEq α] [Fintype ι] in
theorem Increasing.nodup {L : ι → List (ℕ × α)} (hL : Increasing L) (s : ι) :
    ((L s).map Prod.fst).Nodup :=
  (hL s).imp fun h => h.ne

theorem card_filter_marks {L : ι → List (ℕ × α)} (hL : Increasing L) (a : α) :
    ((marks L).filter fun q => q.2 = a).card = ∑ s, ((L s).map Prod.snd).count a := by
  rw [marks, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hn : ((L s).map fun p => ((s, p.1), p.2)).Nodup := by
      refine List.Nodup.of_map (fun q : (ι × ℕ) × α => q.1.2) ?_
      rw [List.map_map]
      exact hL.nodup s
    have h := List.toFinset_filter ((L s).map fun p => ((s, p.1), p.2)) fun q => decide (q.2 = a)
    simp only [decide_eq_true_eq] at h
    rw [← h, List.toFinset_card_of_nodup (hn.filter _), ← List.countP_eq_length_filter,
      List.countP_map, List.count_eq_countP, List.countP_map]
    refine List.countP_congr fun p _ => ?_
    simp
  · intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hq hq'
    obtain ⟨⟨p, -, rfl⟩, -⟩ := hq
    obtain ⟨⟨p', -, h⟩, -⟩ := hq'
    exact hst (congrArg (fun q => q.1.1) h).symm

/-- Words with increasing heights in which no letter occurs three times. -/
theorem isPaired_marks {L : ι → List (ℕ × α)} (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a ≤ 2) : IsPaired (marks L) where
  letter_eq {x a b} ha hb := by
    rw [mem_marks] at ha hb
    exact congrArg Prod.snd (List.inj_on_of_nodup_map (hL.nodup x.1) ha hb rfl)
  place_eq {a x y z} hx hy hz hxy hxz := by
    by_contra hyz
    have h := hc a
    rw [← card_filter_marks hL] at h
    refine absurd (Finset.two_lt_card.2 ⟨(x, a), ?_, (y, a), ?_, (z, a), ?_, ?_, ?_, ?_⟩) h.not_gt
    · exact Finset.mem_filter.2 ⟨hx, rfl⟩
    · exact Finset.mem_filter.2 ⟨hy, rfl⟩
    · exact Finset.mem_filter.2 ⟨hz, rfl⟩
    · exact fun h => hxy (congrArg Prod.fst h)
    · exact fun h => hxz (congrArg Prod.fst h)
    · exact fun h => hyz (congrArg Prod.fst h)

/-- A letter that occurs twice is carried by a second place. -/
theorem exists_other {L : ι → List (ℕ × α)} (hL : Increasing L) {a : α}
    (hc : ∑ s, ((L s).map Prod.snd).count a = 2) (x : ι × ℕ) :
    ∃ y, y ≠ x ∧ (y, a) ∈ marks L := by
  rw [← card_filter_marks hL] at hc
  obtain ⟨⟨y, b⟩, hy, hne⟩ := Finset.exists_mem_ne (hc ▸ Nat.one_lt_two) (x, a)
  obtain ⟨hy', hb⟩ := Finset.mem_filter.1 hy
  obtain rfl : b = a := hb
  exact ⟨y, fun h => hne (by rw [h]), hy'⟩

/-- The letters of a family of words, with their positions as heights. -/
def places (w : ι → List α) (s : ι) : List (ℕ × α) :=
  (w s).zipIdx.map Prod.swap

omit [DecidableEq ι] [DecidableEq α] [Fintype ι] in
theorem mem_places {w : ι → List α} {s : ι} {i : ℕ} {a : α} :
    (i, a) ∈ places w s ↔ (w s)[i]? = some a := by
  rw [places, List.mem_map, ← show (a, i) ∈ (w s).zipIdx ↔ (w s)[i]? = some a from
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨b, j⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact h
  · exact fun h => ⟨(a, i), h, rfl⟩

omit [DecidableEq ι] [DecidableEq α] [Fintype ι] in
theorem map_snd_places (w : ι → List α) (s : ι) : (places w s).map Prod.snd = w s := by
  rw [places, List.map_map]
  exact List.zipIdx_map_fst 0 (w s)

omit [DecidableEq ι] [DecidableEq α] [Fintype ι] in
theorem map_fst_places (w : ι → List α) (s : ι) :
    (places w s).map Prod.fst = List.range (w s).length := by
  rw [places, List.map_map, List.range_eq_range']
  exact List.zipIdx_map_snd 0 (w s)

omit [DecidableEq ι] [DecidableEq α] [Fintype ι] in
theorem increasing_places (w : ι → List α) : Increasing (places w) := fun s => by
  rw [map_fst_places]
  exact List.pairwise_lt_range

/-- The diagram of a family of words, one on each strand: the chords join the places with equal
letters. -/
def ofWords (w : ι → List α) : Diagram ι :=
  ofRaw (joined (marks (places w)))

/-- The diagram of a family of words may be read off any increasing heights of its letters. -/
theorem ofRaw_joined_marks {L : ι → List (ℕ × α)} (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a ≤ 2) :
    ofRaw (joined (marks L)) = ofWords fun s => (L s).map Prod.snd := by
  set w : ι → List α := fun s => (L s).map Prod.snd with hw
  let φ : ι × ℕ → ι × ℕ := fun x => (x.1, (((L x.1).map Prod.fst)[x.2]?).getD 0)
  have hφ : ∀ {s i h a}, (L s)[i]? = some (h, a) → φ (s, i) = (s, h) := by
    intro s i h a hi
    simp [φ, hi]
  have hmem : ∀ {x : ι × ℕ} {a}, (x, a) ∈ marks (places w) → ∃ h, (L x.1)[x.2]? = some (h, a) := by
    intro x a hx
    rw [mem_marks, mem_places, hw, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨⟨h, b⟩, hb, rfl⟩ := hx
    exact ⟨h, hb⟩
  have hlt : ∀ {s} {i j h k : ℕ} {a b}, (L s)[i]? = some (h, a) → (L s)[j]? = some (k, b) → i < j →
      h < k := by
    intro s i j h k a b hi hj hij
    obtain ⟨hi', ei⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.1 hj
    have := List.pairwise_iff_getElem.1 (hL s) i j (by simpa using hi') (by simpa using hj') hij
    simpa [ei, ej] using this
  have himg : marks L = (marks (places w)).image (Prod.map φ id) := by
    ext ⟨x, a⟩
    rw [mem_marks, Finset.mem_image]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      refine ⟨((x.1, i), a), ?_, ?_⟩
      · rw [mem_marks, mem_places, hw, List.getElem?_map, hi]
        rfl
      · rw [Prod.map_apply, hφ hi]
        rfl
    · rintro ⟨⟨y, b⟩, hy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨k, hk⟩ := hmem hy
      rw [hφ (s := y.1) (i := y.2) hk]
      exact List.mem_of_getElem? hk
  have hp : IsPaired (marks (places w)) :=
    isPaired_marks (increasing_places w) fun a => by simpa only [map_snd_places] using hc a
  have hmono : ∀ x ∈ Raw.points (joined (marks (places w))),
      ∃ a, (x, a) ∈ marks (places w) := by
    intro x hx
    obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 hx
    obtain ⟨-, a, ha, -⟩ := mk_mem_joined.1 hc
    exact ⟨a, ha⟩
  rw [himg, joined_image]
  · refine ofRaw_image hp.isValid (fun _ _ => rfl) fun x hx y hy h1 h2 => ?_
    obtain ⟨a, ha⟩ := hmono x hx
    obtain ⟨b, hb⟩ := hmono y hy
    obtain ⟨h, hh⟩ := hmem ha
    obtain ⟨k, hk⟩ := hmem hb
    rw [hφ (s := x.1) (i := x.2) hh, hφ (s := y.1) (i := y.2) hk]
    rw [← h1] at hk
    exact hlt hh hk h2
  · rintro ⟨x, a⟩ hx ⟨y, b⟩ hy hxy
    obtain ⟨h, hh⟩ := hmem hx
    obtain ⟨k, hk⟩ := hmem hy
    simp only at hxy hh hk ⊢
    rw [hφ (s := x.1) (i := x.2) hh, hφ (s := y.1) (i := y.2) hk] at hxy
    obtain ⟨h1, rfl⟩ := Prod.mk.inj hxy
    rw [← h1] at hk
    rcases lt_trichotomy x.2 y.2 with h2 | h2 | h2
    · exact absurd (hlt hh hk h2) (lt_irrefl _)
    · exact Prod.ext h1 h2
    · exact absurd (hlt hk hh h2) (lt_irrefl _)

theorem exists_mem_marks {L : ι → List (ℕ × α)} {x : ι × ℕ}
    (hx : x ∈ Raw.points (joined (marks L))) : ∃ a, (x, a) ∈ marks L := by
  obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 hx
  obtain ⟨-, a, ha, -⟩ := mk_mem_joined.1 hc
  exact ⟨a, ha⟩

/-- Every place of words with increasing heights whose letters occur twice is an end point. -/
theorem mem_points_joined {L : ι → List (ℕ × α)} (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) {x : ι × ℕ} :
    x ∈ Raw.points (joined (marks L)) ↔ ∃ a, (x, a) ∈ marks L := by
  refine ⟨exists_mem_marks, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨y, hyx, hy⟩ := exists_other hL (hc a) x
  exact Raw.mem_points.2 ⟨s(x, y), mk_mem_joined.2 ⟨hyx.symm, a, ha, hy⟩, Sym2.mem_mk_left x y⟩

variable {w : ι → List α}

theorem isPaired_places (hw : ∀ a, ∑ s, (w s).count a = 2) : IsPaired (marks (places w)) :=
  isPaired_marks (increasing_places w) fun a => by simp only [map_snd_places, hw a, le_refl]

theorem mem_points_places (hw : ∀ a, ∑ s, (w s).count a = 2) {x : ι × ℕ} :
    x ∈ Raw.points (joined (marks (places w))) ↔ x.2 < (w x.1).length := by
  rw [mem_points_joined (increasing_places w) fun a => by simp only [map_snd_places, hw a]]
  simp only [mem_marks, mem_places]
  constructor
  · rintro ⟨a, ha⟩
    exact (List.getElem?_eq_some_iff.1 ha).1
  · exact fun h => ⟨(w x.1)[x.2], List.getElem?_eq_getElem h⟩

/-- The chords of the diagram of a family of words. -/
theorem chords_ofWords (hw : ∀ a, ∑ s, (w s).count a = 2) :
    (ofWords w).chords = joined (marks (places w)) := by
  refine chords_ofRaw (isPaired_places hw).isValid fun x hx h hh => ?_
  rw [mem_points_places hw] at hx ⊢
  exact hh.trans hx

theorem mk_mem_chords_ofWords (hw : ∀ a, ∑ s, (w s).count a = 2) {x y : ι × ℕ} :
    s(x, y) ∈ (ofWords w).chords ↔
      x ≠ y ∧ ∃ a, (w x.1)[x.2]? = some a ∧ (w y.1)[y.2]? = some a := by
  rw [chords_ofWords hw, mk_mem_joined]
  simp only [mem_marks, mem_places]

/-- The end points of the diagram of a family of words on a strand are the letters of its word. -/
theorem count_ofWords (hw : ∀ a, ∑ s, (w s).count a = 2) (s : ι) :
    (ofWords w).count s = (w s).length := by
  refine eq_of_forall_lt_iff fun h => ?_
  rw [← mem_points_iff, chords_ofWords hw, mem_points_places hw]

/-- Renaming the letters does not change the diagram. -/
theorem ofWords_map {e : α → β} (he : Function.Injective e) (w : ι → List α) :
    ofWords (fun s => (w s).map e) = ofWords w := by
  unfold ofWords
  rw [← joined_rename he (E := marks (places w))]
  refine congrArg _ (congrArg _ (Finset.ext fun ⟨x, b⟩ => ?_))
  rw [mem_marks, mem_places, mem_rename, List.getElem?_map, Option.map_eq_some_iff]
  simp only [mem_marks, mem_places]

/-- Words whose letters occur twice join as many chords as there are letters. -/
theorem card_joined_marks [Fintype α] {L : ι → List (ℕ × α)} (hL : Increasing L)
    (hc : ∀ a, ∑ s, ((L s).map Prod.snd).count a = 2) :
    (joined (marks L)).card = Fintype.card α := by
  have hp : IsPaired (marks L) := isPaired_marks hL fun a => (hc a).le
  have h1 : (Raw.points (joined (marks L))).card = 2 * (joined (marks L)).card := by
    unfold Raw.points
    rw [Finset.card_biUnion hp.isValid.2, Finset.sum_congr rfl fun c hc =>
      Sym2.card_toFinset_of_not_isDiag c (hp.isValid.1 c hc), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have h2 : Raw.points (joined (marks L)) = (marks L).image Prod.fst := by
    ext x
    rw [mem_points_joined hL hc, Finset.mem_image]
    exact ⟨fun ⟨a, ha⟩ => ⟨(x, a), ha, rfl⟩, fun ⟨⟨y, a⟩, hy, hyx⟩ => ⟨a, hyx ▸ hy⟩⟩
  have h3 : ((marks L).image Prod.fst).card = (marks L).card := by
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x, a⟩ hx ⟨y, b⟩ hy hxy
    obtain rfl : x = y := hxy
    rw [hp.letter_eq hx hy]
  have h4 : (marks L).card = ∑ _a : α, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun a _ => (card_filter_marks hL a).trans (hc a)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h4
  rw [h2, h3, h4] at h1
  omega

/-- The diagram of a family of words has one chord for every letter. -/
theorem degree_ofWords [Fintype α] (hw : ∀ a, ∑ s, (w s).count a = 2) :
    (ofWords w).degree = Fintype.card α := by
  unfold degree
  rw [chords_ofWords hw]
  exact card_joined_marks (increasing_places w) fun a => by simp only [map_snd_places, hw a]

/-- A finite set of places with one letter each is read off a family of words. -/
theorem exists_marks_eq {E : Finset ((ι × ℕ) × α)}
    (hE : ∀ {x a b}, (x, a) ∈ E → (x, b) ∈ E → a = b) :
    ∃ L : ι → List (ℕ × α), Increasing L ∧ marks L = E := by
  let P : ι → Finset ℕ := fun s => (E.filter fun q => q.1.1 = s).image fun q => q.1.2
  have hP : ∀ {s h}, h ∈ P s ↔ ∃ a, ((s, h), a) ∈ E := by
    intro s h
    simp only [P, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨t, k⟩, a⟩, ⟨hq, rfl⟩, rfl⟩
      exact ⟨a, hq⟩
    · rintro ⟨a, ha⟩
      exact ⟨((s, h), a), ⟨ha, rfl⟩, rfl⟩
  have hl : ∀ s (h : {h // h ∈ (P s).sort}), ∃ a, ((s, h.1), a) ∈ E := fun s h =>
    hP.1 ((Finset.mem_sort _).1 h.2)
  choose l hl using hl
  refine ⟨fun s => (P s).sort.attach.map fun h => (h.1, l s h), fun s => ?_, ?_⟩
  · rw [List.map_map]
    have : (Prod.fst ∘ fun h : {h // h ∈ (P s).sort} => (h.1, l s h)) = Subtype.val := rfl
    rw [this, List.attach_map_subtype_val]
    exact (Finset.sortedLT_sort _).pairwise
  · ext ⟨⟨s, h⟩, a⟩
    rw [mem_marks, List.mem_map]
    constructor
    · rintro ⟨k, -, hk⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      simp only at h1 h2
      rw [← h1, ← h2]
      exact hl s k
    · intro ha
      have hk : h ∈ (P s).sort := (Finset.mem_sort _).2 (hP.2 ⟨a, ha⟩)
      exact ⟨⟨h, hk⟩, List.mem_attach _ _, Prod.ext rfl (hE (hl s ⟨h, hk⟩) ha)⟩

omit [Fintype ι] in
/-- The ends of the chords of a chord set, each with its chord as letter. -/
def chordMarks (T : Finset (Sym2 (ι × ℕ))) : Finset ((ι × ℕ) × {c // c ∈ T}) :=
  T.attach.biUnion fun c => c.1.toFinset.image fun x => (x, c)

omit [Fintype ι] in
theorem mem_chordMarks {T : Finset (Sym2 (ι × ℕ))} {x : ι × ℕ} {c : {c // c ∈ T}} :
    (x, c) ∈ chordMarks T ↔ x ∈ c.1 := by
  simp only [chordMarks, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Sym2.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨d, y, hy, rfl, rfl⟩
    exact hy
  · exact fun h => ⟨c, x, h, rfl, rfl⟩

omit [Fintype ι] in
theorem chordMarks_letter_eq {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {x : ι × ℕ}
    {c d : {c // c ∈ T}} (hc : (x, c) ∈ chordMarks T) (hd : (x, d) ∈ chordMarks T) : c = d :=
  Subtype.ext (hT.eq_of_mem c.2 d.2 (mem_chordMarks.1 hc) (mem_chordMarks.1 hd))

omit [Fintype ι] in
theorem joined_chordMarks {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    joined (chordMarks T) = T := by
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_joined]
    simp only [mem_chordMarks]
    constructor
    · rintro ⟨hxy, c, hx, hy⟩
      rw [← (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩]
      exact c.2
    · intro h
      exact ⟨fun e => hT.1 _ h (Sym2.mk_isDiag_iff.2 e), ⟨_, h⟩, Sym2.mem_mk_left x y,
        Sym2.mem_mk_right x y⟩

omit [Fintype ι] in
theorem card_filter_chordMarks {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (c : {c // c ∈ T}) : ((chordMarks T).filter fun q => q.2 = c).card = 2 := by
  have h : (chordMarks T).filter (fun q => q.2 = c) = c.1.toFinset.image fun x => (x, c) := by
    ext ⟨x, d⟩
    rw [Finset.mem_filter, mem_chordMarks, Finset.mem_image]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, Sym2.mem_toFinset.2 hx, rfl⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨Sym2.mem_toFinset.1 hy, rfl⟩
  rw [h, Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
    Sym2.card_toFinset_of_not_isDiag _ (hT.1 _ c.2)]

omit [Fintype ι] in
theorem card_filter_rename {E : Finset ((ι × ℕ) × α)} {e : α → β} (he : Function.Injective e)
    (a : α) : ((E.image (Prod.map id e)).filter fun q => q.2 = e a).card =
      (E.filter fun q => q.2 = a).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (Function.injective_id.prodMap he)]
  exact congrArg _ (Finset.filter_congr fun q _ => he.eq_iff)

/-- Every diagram is the diagram of a family of words. -/
theorem exists_ofWords_eq {n : ℕ} (D : Diagram ι) (hD : D.degree = n) :
    ∃ w : ι → List (Fin n), (∀ c, ∑ s, (w s).count c = 2) ∧ ofWords w = D := by
  let e : {c // c ∈ D.chords} ≃ Fin n := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hD)
  obtain ⟨L, hL, hm⟩ := exists_marks_eq (E := (chordMarks D.chords).image (Prod.map id e)) <| by
    intro x a b ha hb
    obtain ⟨c, hc, rfl⟩ := mem_rename.1 ha
    obtain ⟨d, hd, rfl⟩ := mem_rename.1 hb
    rw [chordMarks_letter_eq D.isValid_chords hc hd]
  have hc : ∀ c, ∑ s, ((L s).map Prod.snd).count c = 2 := fun c => by
    obtain ⟨d, rfl⟩ := e.surjective c
    rw [← card_filter_marks hL, hm, card_filter_rename e.injective,
      card_filter_chordMarks D.isValid_chords]
  refine ⟨fun s => (L s).map Prod.snd, hc, ?_⟩
  rw [← ofRaw_joined_marks hL fun c => (hc c).le, hm, joined_rename e.injective,
    joined_chordMarks D.isValid_chords, ofRaw_chords]

omit [DecidableEq ι] [DecidableEq β] in
/-- A letter that occurs in words stands somewhere, and other words of the same lengths have a
letter there too. -/
theorem exists_letter {v : ι → List β} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (hlen : ∀ s, (w s).length = (v s).length) (a : α) :
    ∃ (x : ι × ℕ) (b : β), (w x.1)[x.2]? = some a ∧ (v x.1)[x.2]? = some b := by
  have h : ∃ s ∈ Finset.univ, (w s).count a ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw a]; decide)
  obtain ⟨s, -, hs⟩ := h
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero hs))
  exact ⟨(s, i), (v s)[i]'(hlen s ▸ hi), List.getElem?_eq_some_iff.2 ⟨hi, hia⟩,
    List.getElem?_eq_getElem _⟩

/-- Two families of words with the same diagram differ by a renaming of their letters. -/
theorem exists_equiv_of_ofWords_eq {v : ι → List β} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (hv : ∀ b, ∑ s, (v s).count b = 2) (h : ofWords w = ofWords v) :
    ∃ e : α ≃ β, ∀ s, (w s).map e = v s := by
  have hlen : ∀ s, (w s).length = (v s).length := fun s => by
    rw [← count_ofWords hw, ← count_ofWords hv, h]
  have hsame : ∀ {x y : ι × ℕ} {a b a' b'}, (w x.1)[x.2]? = some a → (w y.1)[y.2]? = some b →
      (v x.1)[x.2]? = some a' → (v y.1)[y.2]? = some b' → (a = b ↔ a' = b') := by
    intro x y a b a' b' ha hb ha' hb'
    rcases eq_or_ne x y with rfl | hxy
    · rw [ha, Option.some_inj] at hb
      rw [ha', Option.some_inj] at hb'
      exact iff_of_true hb hb'
    · have h1 := mk_mem_chords_ofWords hw (x := x) (y := y)
      have h2 := mk_mem_chords_ofWords hv (x := x) (y := y)
      rw [h, h2] at h1
      simp only [ha, hb, ha', hb', Option.some_inj, hxy, ne_eq, not_false_eq_true, true_and,
        exists_eq_left'] at h1
      exact ⟨fun e => (h1.2 e.symm).symm, fun e => (h1.1 e.symm).symm⟩
  choose x f hx hf using exists_letter hw hlen
  choose y g hy hg using exists_letter hv fun s => (hlen s).symm
  have hfv : ∀ {s i a b}, (w s)[i]? = some a → (v s)[i]? = some b → f a = b :=
    fun {s i a b} ha hb => (hsame (x := x a) (y := (s, i)) (hx a) ha (hf a) hb).1 rfl
  refine ⟨⟨f, g, fun a => ?_, fun b => hfv (hg b) (hy b)⟩, fun s => List.ext_getElem? fun i => ?_⟩
  · exact ((hsame (x := x a) (y := y (f a)) (hx a) (hg _) (hf a) (hy _)).2 rfl).symm
  · rcases lt_or_ge i (w s).length with hi | hi
    · have hi' : i < (v s).length := hlen s ▸ hi
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
      exact congrArg some (hfv (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi'))
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (hlen s ▸ hi)]

end Marks

end Published2.Links.StrandWords
