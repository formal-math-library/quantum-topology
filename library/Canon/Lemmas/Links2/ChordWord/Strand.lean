/-
The chord diagrams that words on lines describe, as diagrams on strands.
-/
import Canon.Lemmas.StrandChord.Monoid
import Canon.Published2.ChordWord
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Words on lines and chord diagrams on strands

Words along lines in which every letter occurs twice describe a chord diagram on these lines. In the
library a chord diagram on lines is a `StrandChord.Diagram`: a set of chords between points of
strands. Here the diagram with given words is built, and both descriptions are shown to be the same.

## Main results

* `Published2.ChordWord.strand w`: the diagram on strands with the words `w`.
* `Published2.ChordWord.strand_eq_strand_iff`: words have the same diagram on strands exactly when
  they belong to the same chord diagram.
* `Published2.ChordWord.exists_strand_eq`: every diagram on strands is described by words.
-/

namespace Published2.ChordWord

open StrandChord

section Places

variable {L α : Type*}

/-- The letter at the place `x.2` of the word of the line `x.1`. -/
def letter (v : L → List α) (x : L × ℕ) : Option α :=
  (v x.1)[x.2]?

/-- The places of a word are the numbers below its length. -/
theorem lt_length_iff {v : L → List α} {x : L × ℕ} :
    x.2 < (v x.1).length ↔ ∃ a, letter v x = some a := by
  simp [letter, ← Option.isSome_iff_exists]

variable [DecidableEq L] [DecidableEq α] [Fintype L]

/-- The places of a letter in the words of the lines. -/
def places (v : L → List α) (a : α) : Finset (L × ℕ) :=
  Finset.univ.biUnion fun l =>
    ((Finset.range (v l).length).filter fun i => (v l)[i]? = some a).image (Prod.mk l)

theorem mem_places {v : L → List α} {a : α} {x : L × ℕ} :
    x ∈ places v a ↔ letter v x = some a := by
  obtain ⟨l, i⟩ := x
  simp only [places, letter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, ⟨_, h⟩, rfl, rfl⟩
    exact h
  · exact fun h => ⟨l, i, ⟨(List.getElem?_eq_some_iff.1 h).1, h⟩, rfl, rfl⟩

omit [DecidableEq L] [Fintype L] in
/-- The number of the places of a letter in a word is its number of occurrences. -/
theorem card_filter_range (v : List α) (a : α) :
    ((Finset.range v.length).filter fun i => v[i]? = some a).card = v.count a := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    have h : (Finset.range v.length).filter (fun i => (v ++ [b])[i]? = some a) =
        (Finset.range v.length).filter fun i => v[i]? = some a :=
      Finset.filter_congr fun i hi => by rw [List.getElem?_append_left (Finset.mem_range.1 hi)]
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert, h]
    by_cases hb : b = a
    · subst hb
      rw [if_pos (by simp), Finset.card_insert_of_notMem (by simp), ih, List.count_append]
      simp
    · rw [if_neg (by simpa using hb), ih, List.count_append, List.count_singleton]
      simp [hb]

/-- The number of the places of a letter is its number of occurrences in all the words together. -/
theorem card_places (v : L → List α) (a : α) : (places v a).card = ∑ l, (v l).count a := by
  rw [places, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective l), card_filter_range]
  · intro l _ l' _ h
    rw [Function.onFun, Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨i, -, rfl⟩ j - e
    exact h (Prod.ext_iff.1 e).1.symm

/-- The chords of a family of words on lines: each joins two places of a letter. -/
def chordSet [Fintype α] (v : L → List α) : Finset (Sym2 (L × ℕ)) :=
  Finset.univ.biUnion fun a => (places v a).offDiag.image Sym2.mk.uncurry

theorem mk_mem_chordSet [Fintype α] {v : L → List α} {x y : L × ℕ} :
    s(x, y) ∈ chordSet v ↔ x ≠ y ∧ ∃ a, letter v x = some a ∧ letter v y = some a := by
  simp only [chordSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_offDiag, mem_places, Prod.exists]
  constructor
  · rintro ⟨a, i, j, i', j', ⟨h, h', hne⟩, e⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hne, a, h, h'⟩, ⟨hne.symm, a, h', h⟩]
  · rintro ⟨hne, a, h, h'⟩
    exact ⟨a, x.1, x.2, y.1, y.2, ⟨h, h', hne⟩, rfl⟩

/-- When no letter has more than two places, different chords have no common end. -/
theorem isValid_chordSet [Fintype α] {v : L → List α} (h : ∀ a, (places v a).card ≤ 2) :
    Raw.IsValid (chordSet v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ hxy e
    exact (mk_mem_chordSet.1 hxy).1 e
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨u, rfl⟩ := Sym2.mem_toFinset.1 hz
    obtain ⟨u', rfl⟩ := Sym2.mem_toFinset.1 hz'
    obtain ⟨hzu, a, hza, hua⟩ := mk_mem_chordSet.1 hc
    obtain ⟨hzu', a', hza', hua'⟩ := mk_mem_chordSet.1 hc'
    obtain rfl := Option.some_inj.1 (hza.symm.trans hza')
    have hu : u ≠ u' := fun e => hne (e ▸ rfl)
    refine (h a).not_gt ((Finset.card_eq_three.2 ⟨z, u, u', hzu, hzu', hu, rfl⟩).symm.le.trans
      (Finset.card_le_card fun x hx => ?_))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [mem_places.2 hza, mem_places.2 hua, mem_places.2 hua']

end Places

variable {L C α : Type*} [Fintype L] [Fintype C] [IsEmpty C] [DecidableEq L] [DecidableEq α]

/-- Each letter has two places. -/
theorem card_places_inl (w : ChordWord L C α) (a : α) : (places (w.word ∘ .inl) a).card = 2 := by
  rw [card_places, ← w.count_eq_two a, Fintype.sum_sum_type,
    Fintype.sum_empty fun c : C => (w.word (.inr c)).count a, add_zero]
  rfl

/-- Each end of a chord has one other end. -/
theorem exists_other (w : ChordWord L C α) {x : L × ℕ} {a : α}
    (h : letter (w.word ∘ .inl) x = some a) : ∃ y ≠ x, letter (w.word ∘ .inl) y = some a ∧
      ∀ z, letter (w.word ∘ .inl) z = some a → z = x ∨ z = y := by
  obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.1 (w.card_places_inl a)
  have hm : ∀ u, letter (w.word ∘ .inl) u = some a ↔ u = y ∨ u = z := fun u => by
    rw [← mem_places, he, Finset.mem_insert, Finset.mem_singleton]
  rcases (hm x).1 h with rfl | rfl
  · exact ⟨z, hyz.symm, (hm z).2 (.inr rfl), fun u hu => (hm u).1 hu⟩
  · exact ⟨y, hyz, (hm y).2 (.inl rfl), fun u hu => ((hm u).1 hu).symm⟩

variable [Fintype α]

/-- The ends of the chords are the places of the letters. -/
theorem mem_points_chordSet (w : ChordWord L C α) {x : L × ℕ} :
    x ∈ Raw.points (chordSet (w.word ∘ .inl)) ↔ x.2 < (w.word (.inl x.1)).length := by
  refine Iff.trans ?_ (lt_length_iff (v := w.word ∘ .inl)).symm
  rw [Raw.mem_points]
  constructor
  · rintro ⟨⟨y, z⟩, h, hx⟩
    obtain ⟨-, a, hy, hz⟩ := mk_mem_chordSet.1 h
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [⟨a, hy⟩, ⟨a, hz⟩]
  · rintro ⟨a, h⟩
    obtain ⟨y, hy, hya, -⟩ := w.exists_other h
    exact ⟨s(x, y), mk_mem_chordSet.2 ⟨hy.symm, a, h, hya⟩, Sym2.mem_mk_left x y⟩

/-- The chord diagram on the strands `L` with given words, each read from the start of its
strand. -/
def strand (w : ChordWord L C α) : Diagram L where
  chords := chordSet (w.word ∘ .inl)
  not_isDiag := (isValid_chordSet fun a => (w.card_places_inl a).le).1
  disjoint := (isValid_chordSet fun a => (w.card_places_inl a).le).2
  lower := by
    intro c hc x hx i hi
    have h1 := w.mem_points_chordSet.1 (Raw.mem_points.2 ⟨c, hc, Sym2.mem_toFinset.1 hx⟩)
    exact Raw.mem_points.1 (w.mem_points_chordSet.2 (hi.trans h1))

theorem mk_mem_chords_strand {w : ChordWord L C α} {x y : L × ℕ} : s(x, y) ∈ w.strand.chords ↔
    x ≠ y ∧ ∃ a, letter (w.word ∘ .inl) x = some a ∧ letter (w.word ∘ .inl) y = some a :=
  mk_mem_chordSet

/-- There is one chord for each letter. -/
theorem degree_strand (w : ChordWord L C α) : w.strand.degree = Fintype.card α := by
  have h : ∀ a, ((places (w.word ∘ .inl) a).offDiag.image Sym2.mk.uncurry).card = 1 := fun a => by
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 (w.card_places_inl a)
    rw [he, Finset.card_eq_one]
    refine ⟨s(x, y), Finset.ext fun c => ?_⟩
    simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, hne⟩, rfl⟩
      change u = x ∨ u = y at hu
      change v = x ∨ v = y at hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [absurd rfl hne, rfl, Sym2.eq_swap, absurd rfl hne]
    · rintro rfl
      exact ⟨(x, y), ⟨.inl rfl, .inr rfl, hxy⟩, rfl⟩
  refine (Finset.card_biUnion ?_).trans ((Finset.sum_congr rfl fun a _ => h a).trans (by simp))
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_offDiag, mem_places, not_exists, not_and]
  rintro _ ⟨⟨x, y⟩, ⟨hx, -, -⟩, rfl⟩ ⟨u, v⟩ ⟨hu, hv, -⟩ e
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab (Option.some_inj.1 (hx.symm.trans hu))
  · exact hab (Option.some_inj.1 (hx.symm.trans hv))

/-- **Words on lines have the same diagram on strands exactly when they belong to the same chord
diagram.** -/
theorem strand_eq_strand_iff {w v : ChordWord L C α} : w.strand = v.strand ↔ w.Equivalent v := by
  constructor
  · intro h
    have hlen : ∀ l, (w.word (.inl l)).length = (v.word (.inl l)).length := fun l => by
      refine eq_of_forall_lt_iff fun i => ?_
      rw [← w.mem_points_chordSet (x := (l, i)), ← v.mem_points_chordSet (x := (l, i))]
      exact iff_of_eq (congrArg (fun D : Diagram L => (l, i) ∈ Raw.points D.chords) h)
    have hsome : ∀ x, (∃ a, letter (w.word ∘ .inl) x = some a) ↔
        ∃ a, letter (v.word ∘ .inl) x = some a := fun x => by
      rw [← lt_length_iff, ← lt_length_iff]
      exact iff_of_eq (congrArg _ (hlen x.1))
    have hx : ∀ a, ∃ x, letter (w.word ∘ .inl) x = some a := fun a => by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 ((w.card_places_inl a).symm ▸ Nat.two_pos)
      exact ⟨x, mem_places.1 hx⟩
    choose x hx using hx
    choose σ hσ using fun a => (hsome (x a)).1 ⟨a, hx a⟩
    have key : ∀ y a, letter (w.word ∘ .inl) y = some a → letter (v.word ∘ .inl) y = some (σ a) :=
      fun y a hy => by
        by_cases hya : y = x a
        · rw [hya, hσ]
        · have h1 := mk_mem_chords_strand.2 ⟨hya, a, hy, hx a⟩
          rw [h] at h1
          obtain ⟨-, b, hb, hb'⟩ := mk_mem_chords_strand.1 h1
          rw [hb, ← hb', hσ]
    have hinj : Function.Injective σ := fun a b hab => by
      by_cases he : x a = x b
      · exact Option.some_inj.1 ((hx a).symm.trans (he ▸ hx b))
      · have h1 := mk_mem_chords_strand.2 ⟨he, σ a, hσ a, hab ▸ hσ b⟩
        rw [← h] at h1
        obtain ⟨-, c, hc, hc'⟩ := mk_mem_chords_strand.1 h1
        exact Option.some_inj.1 ((hx a).symm.trans (hc.trans (hc'.symm.trans (hx b))))
    refine ⟨.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun l => ?_, fun c =>
      isEmptyElim c⟩
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    rcases he : letter (w.word ∘ .inl) (l, i) with _ | a
    · rcases he' : letter (v.word ∘ .inl) (l, i) with _ | b
      · exact (congrArg _ he).trans he'.symm
      · obtain ⟨a, ha⟩ := (hsome (l, i)).2 ⟨b, he'⟩
        exact absurd (he.symm.trans ha) nofun
    · exact (congrArg _ he).trans (key _ _ he).symm
  · rintro ⟨σ, h, -⟩
    refine Diagram.ext_chords (Finset.ext ?_)
    rintro ⟨x, y⟩
    refine mk_mem_chordSet.trans (Iff.trans ?_ mk_mem_chordSet.symm)
    have hl : ∀ x, letter (v.word ∘ .inl) x = (letter (w.word ∘ .inl) x).map σ := fun x => by
      simp [letter, ← h]
    simp only [hl, Option.map_eq_some_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, ha, ha'⟩
      exact ⟨σ a, ⟨a, ha, rfl⟩, a, ha', rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩
      exact ⟨a, ha, σ.injective e ▸ hb⟩

variable (C) in
/-- **Every chord diagram on strands is described by words**, with any names for the chords. -/
theorem exists_strand_eq (D : Diagram L) (h : D.degree = Fintype.card α) :
    ∃ w : ChordWord L C α, w.strand = D := by
  obtain ⟨e⟩ : Nonempty (D.chords ≃ α) := Fintype.card_eq.1 ((Fintype.card_coe _).trans h)
  have hc : ∀ l (i : Fin (D.count l)), ∃ c : D.chords, (l, (i : ℕ)) ∈ c.1 := fun l i => by
    obtain ⟨c, hc, hi⟩ := Raw.mem_points.1 ((D.mem_points_iff l i).2 i.2)
    exact ⟨⟨c, hc⟩, hi⟩
  choose c hc using hc
  let v : L → List α := fun l => List.ofFn fun i => e (c l i)
  have hv : ∀ x a, letter v x = some a ↔ x ∈ (e.symm a).1 := fun x a => by
    rw [letter, List.getElem?_eq_some_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      rw [List.length_ofFn] at h1
      simpa [v] using hc x.1 ⟨x.2, h1⟩
    · intro hx
      have h1 := (D.mem_points_iff x.1 x.2).1 (Raw.mem_points.2 ⟨_, (e.symm a).2, hx⟩)
      refine ⟨by simpa [v] using h1, ?_⟩
      have h2 := D.isValid_chords.eq_of_mem (c x.1 ⟨x.2, h1⟩).2 (e.symm a).2 (hc x.1 ⟨x.2, h1⟩) hx
      simp only [v, List.getElem_ofFn]
      rw [← e.eq_symm_apply]
      exact Subtype.ext h2
  refine ⟨⟨Sum.elim v isEmptyElim, fun a => ?_⟩, Diagram.ext_chords (Finset.ext ?_)⟩
  · have h1 : places v a = (e.symm a).1.toFinset := Finset.ext fun x => by
      rw [mem_places, hv, Sym2.mem_toFinset]
    rw [Fintype.sum_sum_type, Fintype.sum_empty fun c : C => _, add_zero]
    refine (card_places v a).symm.trans ?_
    rw [h1, Sym2.card_toFinset_of_not_isDiag _ (D.not_isDiag _ (e.symm a).2)]
  · rintro ⟨x, y⟩
    refine mk_mem_chordSet.trans ?_
    change (x ≠ y ∧ ∃ a, letter v x = some a ∧ letter v y = some a) ↔ s(x, y) ∈ D.chords
    simp only [hv]
    constructor
    · rintro ⟨hxy, a, hx, hy⟩
      rw [← (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩]
      exact (e.symm a).2
    · intro h1
      exact ⟨D.not_isDiag _ h1, e ⟨_, h1⟩, by simp⟩

end Published2.ChordWord
