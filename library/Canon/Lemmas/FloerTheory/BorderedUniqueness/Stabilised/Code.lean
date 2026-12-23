/-
Bordered codes inside larger codes with the same structure.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction

/-!
# Codes inside larger codes

A code lies in a second one when its crossings and their ends are among those of the second, the
ends possibly turned by a half turn, every other crossing has its four corners in the region of
the base point and is the only crossing on two further circles.  Stabilising a diagram in that
region does this to its code, as does renaming.  Then the generators correspond, each taking up
all further crossings, and the structure matrices agree.

## Main definitions

* `FloerTheory.BorderedUniqueness.Stabilised.cornerMap`: the names of the corners in the second code.
* `FloerTheory.BorderedUniqueness.Stabilised.IsCodeEmbedding`: a code inside another.
* `FloerTheory.BorderedUniqueness.Stabilised.IsCodeEmbedding.generatorEquiv`: the generators
  correspond.

## Main results

* `IsCodeEmbedding.hasSmallFaces`: small faces stay small.
* `IsCodeEmbedding.typeDMatrix_apply`: the structure matrices agree.
* `IsCodeEmbedding.exists_typeD`: so do the structures, up to homotopy equivalence.
-/

open Function HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {m m' g g' : ℕ}

/-- The name in the second code of a corner, or of an end, of the first. -/
def cornerMap (ι : Fin m → Fin m') (r : Fin m → ZMod 4) (d : Fin m × ZMod 4) :
    Fin m' × ZMod 4 :=
  (ι d.1, d.2 + r d.1)

/-- The code `(p₀, edge, low, up, P)` is the code `(p₀', edge', low', up', P')` without some
crossings at which only the region of the base point comes in and which lie alone on their two
circles.  The crossings are renamed by `ι`, their ends turned by `r`, the circles renamed by `τ`
and `υ`. -/
structure IsCodeEmbedding (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4))
    (p₀' : Fin m') (edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4)
    (low' : Fin m' → Fin g' ⊕ Fin 2) (up' : Fin m' → Fin (g' + 1))
    (P' : Finset (Fin m' × ZMod 4)) (ι : Fin m → Fin m') (r : Fin m → ZMod 4)
    (τ : Fin g → Fin g') (υ : Fin (g + 1) → Fin (g' + 1)) : Prop where
  /-- Crossings keep apart. -/
  injective : Injective ι
  /-- So do α-circles. -/
  low_injective : Injective τ
  /-- So do β-circles. -/
  up_injective : Injective υ
  /-- The extra point goes to the extra point. -/
  extra : ι p₀ = p₀'
  /-- Its ends are not turned. -/
  turn_extra : r p₀ = 0
  /-- Ends are turned by half turns only. -/
  turn : ∀ p, r p = 0 ∨ r p = 2
  /-- The arcs correspond. -/
  edge_eq : ∀ d, edge' (cornerMap ι r d) = cornerMap ι r (edge d)
  /-- The corners of the region of the base point correspond. -/
  mem_iff : ∀ d, cornerMap ι r d ∈ P' ↔ d ∈ P
  /-- Those of further crossings are all in that region. -/
  further_mem : ∀ d, d.1 ∉ Set.range ι → d ∈ P'
  /-- The α-curves correspond. -/
  low_eq : ∀ p, p ≠ p₀ → low' (ι p) = Sum.map τ id (low p)
  /-- The β-circles correspond. -/
  up_eq : ∀ p, p ≠ p₀ → up' (ι p) = υ (up p)
  /-- A further crossing is on a further α-circle. -/
  further_low : ∀ p, p ∉ Set.range ι → ∃ i, i ∉ Set.range τ ∧ low' p = Sum.inl i
  /-- It is on a further β-circle. -/
  further_up : ∀ p, p ∉ Set.range ι → up' p ∉ Set.range υ
  /-- A further α-circle has one crossing. -/
  unique_low : ∀ i, i ∉ Set.range τ → ∃! p, p ∉ Set.range ι ∧ low' p = Sum.inl i
  /-- A further β-circle has one crossing. -/
  unique_up : ∀ j, j ∉ Set.range υ → ∃! p, p ∉ Set.range ι ∧ up' p = j

namespace IsCodeEmbedding

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
  {low' : Fin m' → Fin g' ⊕ Fin 2} {up' : Fin m' → Fin (g' + 1)}
  {P' : Finset (Fin m' × ZMod 4)} {ι : Fin m → Fin m'} {r : Fin m → ZMod 4}
  {τ : Fin g → Fin g'} {υ : Fin (g + 1) → Fin (g' + 1)}
  (h : IsCodeEmbedding p₀ edge low up P p₀' edge' low' up' P' ι r τ υ)

/-! ### Corners and faces -/

include h in
/-- Corners keep apart. -/
theorem cornerMap_injective : Injective (cornerMap ι r) := fun d e hde => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hde
  have hp : d.1 = e.1 := h.injective h1
  refine Prod.ext hp (add_right_cancel (h2.trans ?_))
  rw [show (cornerMap ι r e).2 = e.2 + r e.1 from rfl, hp]

theorem cornerMap_add (x : Fin m × ZMod 4) (k : ZMod 4) :
    ((cornerMap ι r x).1, (cornerMap ι r x).2 + k) = cornerMap ι r (x.1, x.2 + k) :=
  Prod.ext rfl (add_right_comm _ _ _)

theorem cornerMap_sub (x : Fin m × ZMod 4) (k : ZMod 4) :
    ((cornerMap ι r x).1, (cornerMap ι r x).2 - k) = cornerMap ι r (x.1, x.2 - k) := by
  simpa [sub_eq_add_neg] using cornerMap_add (ι := ι) (r := r) x (-k)

/-- A corner at a renamed crossing is a renamed corner. -/
theorem eq_cornerMap {p : Fin m} {j : ZMod 4} :
    ((ι p, j) : Fin m' × ZMod 4) = cornerMap ι r (p, j - r p) :=
  Prod.ext rfl (sub_add_cancel _ _).symm

include h in
/-- The extra point keeps the numbers of its corners. -/
theorem cornerMap_extra (j : ZMod 4) : cornerMap ι r (p₀, j) = (p₀', j) := by
  simp [cornerMap, h.extra, h.turn_extra]

include h in
/-- A renamed corner is in a renamed set exactly when it is in the set. -/
theorem mem_image_iff {S : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} :
    cornerMap ι r d ∈ S.image (cornerMap ι r) ↔ d ∈ S :=
  h.cornerMap_injective.mem_finset_image

/-- A renamed set has no corner at a further crossing. -/
theorem notMem_image {S : Finset (Fin m × ZMod 4)} {p : Fin m'} (hp : p ∉ Set.range ι)
    (j : ZMod 4) : ((p, j) : Fin m' × ZMod 4) ∉ S.image (cornerMap ι r) := fun hm => by
  obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hm
  exact hp ⟨d.1, congrArg Prod.fst hd⟩

include h in
/-- Passing to the next corner is respected. -/
theorem faceNext_cornerMap (d : Fin m × ZMod 4) :
    faceNext edge' (cornerMap ι r d) = cornerMap ι r (faceNext edge d) := by
  rw [faceNext, h.edge_eq, cornerMap_sub]
  rfl

include h in
/-- Iterated passing is respected. -/
theorem iterate_cornerMap (n : ℕ) (d : Fin m × ZMod 4) :
    (faceNext edge')^[n] (cornerMap ι r d) = cornerMap ι r ((faceNext edge)^[n] d) :=
  ((show Semiconj (cornerMap ι r) (faceNext edge) (faceNext edge') from
    fun d => (h.faceNext_cornerMap d).symm).iterate_right n d).symm

section Faces

variable (hedge : ∀ d, edge (edge d) = d) (hedge' : ∀ d, edge' (edge' d) = d)
include h hedge hedge'

/-- The boundary circuits are renamed. -/
theorem faceOf_cornerMap (d : Fin m × ZMod 4) :
    faceOf edge' (cornerMap ι r d) = (faceOf edge d).image (cornerMap ι r) := by
  ext e
  rw [mem_faceOf_iff hedge', Finset.mem_image]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, (mem_faceOf_iff hedge).2 ⟨n, rfl⟩, (h.iterate_cornerMap n d).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff hedge).1 hc
    exact ⟨n, h.iterate_cornerMap n d⟩

/-- The faces away from the base point are the renamed ones. -/
theorem faces_eq : faces edge' P' = (faces edge P).image (Finset.image (cornerMap ι r)) := by
  ext Φ
  simp only [faces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨p, hp⟩ : d.1 ∈ Set.range ι := by_contra fun hn => hd (h.further_mem d hn)
    have hdd : d = cornerMap ι r (p, d.2 - r p) := by rw [← eq_cornerMap, hp]
    rw [hdd] at hd ⊢
    exact ⟨_, ⟨_, fun hm => hd ((h.mem_iff _).2 hm), rfl⟩,
      (h.faceOf_cornerMap hedge hedge' _).symm⟩
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨_, fun hm => hd ((h.mem_iff d).1 hm), h.faceOf_cornerMap hedge hedge' d⟩

/-- **Small faces stay small.** -/
theorem hasSmallFaces (hs : HasSmallFaces p₀ edge P) : HasSmallFaces p₀' edge' P' := by
  intro d hd
  obtain ⟨p, hp⟩ : d.1 ∈ Set.range ι := by_contra fun hn => hd (h.further_mem d hn)
  have hdd : d = cornerMap ι r (p, d.2 - r p) := by rw [← eq_cornerMap, hp]
  rw [hdd] at hd ⊢
  set c := ((p, d.2 - r p) : Fin m × ZMod 4)
  have e1 : (faceOf edge' (cornerMap ι r c)).image Prod.fst =
      ((faceOf edge c).image Prod.fst).image ι := by
    rw [h.faceOf_cornerMap hedge hedge', Finset.image_image, Finset.image_image]
    rfl
  have e2 : ((faceOf edge' (cornerMap ι r c)).filter fun e => e.1 = p₀') =
      ((faceOf edge c).filter fun e => e.1 = p₀).image (cornerMap ι r) := by
    rw [h.faceOf_cornerMap hedge hedge', Finset.filter_image]
    simp only [cornerMap, ← h.extra, h.injective.eq_iff]
  rw [e1, e2, h.faceOf_cornerMap hedge hedge',
    Finset.card_image_of_injective _ h.cornerMap_injective,
    Finset.card_image_of_injective _ h.cornerMap_injective]
  have := hs c fun hm => hd ((h.mem_iff c).2 hm)
  simpa only [← h.extra, h.injective.mem_finset_image] using this

end Faces

/-! ### Generators -/

include h

omit h in
/-- The set of crossings of the second code made of renamed crossings and all further ones. -/
theorem mem_extend {x : Finset (Fin m)} {p : Fin m'} :
    p ∈ x.image ι ∪ (Finset.univ.filter fun q => q ∉ Set.range ι) ↔
      (∃ q ∈ x, ι q = p) ∨ p ∉ Set.range ι := by
  simp

theorem low_ne_extra {p : Fin m} (hp : p ≠ p₀) : ι p ≠ p₀' := fun e =>
  hp (h.injective (e.trans h.extra.symm))

/-- A renamed crossing is not the extra point. -/
theorem extra_mem_range : p₀' ∈ Set.range ι := ⟨p₀, h.extra⟩

/-- The further crossings are in every generator of the second code. -/
theorem further_mem_generator {y : Finset (Fin m')} (hy : IsBorderedGenerator p₀' low' up' y)
    {p : Fin m'} (hp : p ∉ Set.range ι) : p ∈ y := by
  obtain ⟨i, hi, hlow⟩ := h.further_low p hp
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hy.2.2.1 i)
  obtain ⟨hqy, hql⟩ := Finset.mem_filter.1 (hq.symm ▸ Finset.mem_singleton_self q : q ∈ _)
  by_cases hqr : q ∈ Set.range ι
  · obtain ⟨q, rfl⟩ := hqr
    have hne : q ≠ p₀ := fun e => hy.1 (by rwa [e, h.extra] at hqy)
    rw [h.low_eq q hne] at hql
    rcases hl : low q with j | s <;> rw [hl] at hql
    · exact absurd ⟨j, Sum.inl_injective hql⟩ hi
    · simp at hql
  · obtain ⟨u, -, hu⟩ := h.unique_low i hi
    rwa [hu p ⟨hp, hlow⟩, ← hu q ⟨hqr, hql⟩]

/-- A renamed set of crossings with all further ones is a generator exactly when the set is. -/
theorem isBorderedGenerator_extend_iff (x : Finset (Fin m)) :
    IsBorderedGenerator p₀' low' up'
        (x.image ι ∪ (Finset.univ.filter fun q => q ∉ Set.range ι)) ↔
      IsBorderedGenerator p₀ low up x := by
  classical
  set N := Finset.univ.filter fun q => q ∉ Set.range ι with hN
  have h0 : p₀' ∈ x.image ι ∪ N ↔ p₀ ∈ x := by
    rw [mem_extend, or_iff_left fun hn => hn h.extra_mem_range]
    exact ⟨fun ⟨q, hq, e⟩ => h.injective (e.trans h.extra.symm) ▸ hq, fun hm => ⟨p₀, hm, h.extra⟩⟩
  by_cases hx : p₀ ∈ x
  · exact iff_of_false (fun H => H.1 (h0.2 hx)) fun H => H.1 hx
  have hne : ∀ q ∈ x, q ≠ p₀ := fun q hq e => hx (e ▸ hq)
  have hcard : ∀ (A : Fin m' → Prop) (B : Fin m → Prop) [DecidablePred A] [DecidablePred B],
      (∀ q ∈ x, A (ι q) ↔ B q) →
      ((x.image ι ∪ N).filter A).card = (x.filter B).card + (N.filter A).card := by
    intro A B _ _ hAB
    rw [Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
      Finset.card_image_of_injective _ h.injective, Finset.filter_congr hAB]
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.filter_subset _ _ hp)
    exact (Finset.mem_filter.1 (Finset.filter_subset _ _ hp')).2 ⟨q, rfl⟩
  have hup : ∀ j', ((∃ j, υ j = j') → (N.filter fun p => up' p = j').card = 0) ∧
      (j' ∉ Set.range υ → ((x.image ι ∪ N).filter fun p => up' p = j').card = 1) := by
    intro j'
    refine ⟨?_, fun hj => ?_⟩
    · rintro ⟨j, rfl⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun p hp e => h.further_up p (Finset.mem_filter.1 hp).2 ⟨j, e.symm⟩
    · obtain ⟨u, hu, huu⟩ := h.unique_up j' hj
      refine Finset.card_eq_one.2 ⟨u, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨mem_extend.2 (Or.inr hu.1), hu.2⟩, fun p hp => ?_⟩⟩
      obtain ⟨hp, hpu⟩ := Finset.mem_filter.1 hp
      rcases mem_extend.1 hp with ⟨q, hq, rfl⟩ | hn
      · exact absurd ⟨up q, (h.up_eq q (hne q hq)).symm.trans hpu⟩ hj
      · exact huu p ⟨hn, hpu⟩
  have hlow : ∀ i', ((∃ i, τ i = i') → (N.filter fun p => low' p = Sum.inl i').card = 0) ∧
      (i' ∉ Set.range τ →
        ((x.image ι ∪ N).filter fun p => low' p = Sum.inl i').card = 1) := by
    intro i'
    refine ⟨?_, fun hi => ?_⟩
    · rintro ⟨i, rfl⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp e
      obtain ⟨k, hk, hk'⟩ := h.further_low p (Finset.mem_filter.1 hp).2
      exact hk ⟨i, Sum.inl_injective (e.symm.trans hk')⟩
    · obtain ⟨u, hu, huu⟩ := h.unique_low i' hi
      refine Finset.card_eq_one.2 ⟨u, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨mem_extend.2 (Or.inr hu.1), hu.2⟩, fun p hp => ?_⟩⟩
      obtain ⟨hp, hpu⟩ := Finset.mem_filter.1 hp
      rcases mem_extend.1 hp with ⟨q, hq, rfl⟩ | hn
      · rw [h.low_eq q (hne q hq)] at hpu
        rcases hl : low q with j | s <;> rw [hl] at hpu
        · exact absurd ⟨j, Sum.inl_injective hpu⟩ hi
        · simp at hpu
      · exact huu p ⟨hn, hpu⟩
  have hupOld : ∀ j, ((x.image ι ∪ N).filter fun p => up' p = υ j).card =
      (x.filter fun p => up p = j).card := fun j => by
    rw [hcard (fun p => up' p = υ j) (fun p => up p = j) fun q hq => by
      rw [h.up_eq q (hne q hq), h.up_injective.eq_iff], (hup _).1 ⟨j, rfl⟩, add_zero]
  have hlowOld : ∀ i, ((x.image ι ∪ N).filter fun p => low' p = Sum.inl (τ i)).card =
      (x.filter fun p => low p = Sum.inl i).card := fun i => by
    rw [hcard (fun p => low' p = Sum.inl (τ i)) (fun p => low p = Sum.inl i) fun q hq => by
      rw [h.low_eq q (hne q hq), ← Sum.map_inl (g := id),
        (h.low_injective.sumMap injective_id).eq_iff], (hlow _).1 ⟨i, rfl⟩, add_zero]
  have hloop : ((x.image ι ∪ N).filter fun p => ∃ s, low' p = Sum.inr s).card =
      (x.filter fun p => ∃ s, low p = Sum.inr s).card := by
    rw [hcard (fun p => ∃ s, low' p = Sum.inr s) (fun p => ∃ s, low p = Sum.inr s) fun q hq => by
      rw [h.low_eq q (hne q hq)]
      rcases low q with i | s <;> simp, add_eq_left, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro p hp ⟨s, hs⟩
    obtain ⟨k, -, hk⟩ := h.further_low p (Finset.mem_filter.1 hp).2
    simp [hk] at hs
  unfold IsBorderedGenerator
  rw [h0, hloop]
  refine and_congr_right fun _ => and_congr ⟨fun H j => (hupOld j) ▸ H (υ j), fun H j => ?_⟩
    (and_congr ⟨fun H i => (hlowOld i) ▸ H (τ i), fun H i => ?_⟩ Iff.rfl)
  · by_cases hj : j ∈ Set.range υ
    · obtain ⟨j, rfl⟩ := hj
      exact (hupOld j).trans (H j)
    · exact (hup j).2 hj
  · by_cases hi : i ∈ Set.range τ
    · obtain ⟨i, rfl⟩ := hi
      exact (hlowOld i).trans (H i)
    · exact (hlow i).2 hi

/-- **The generators correspond**, each taking up all further crossings. -/
def generatorEquiv : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃
    {y : Finset (Fin m') // IsBorderedGenerator p₀' low' up' y} where
  toFun x := ⟨x.1.image ι ∪ Finset.univ.filter (fun q => q ∉ Set.range ι),
    (h.isBorderedGenerator_extend_iff x.1).2 x.2⟩
  invFun y := ⟨y.1.preimage ι h.injective.injOn, by
    refine (h.isBorderedGenerator_extend_iff _).1 ?_
    convert y.2 using 1
    ext p
    rw [mem_extend]
    refine ⟨?_, fun hp => ?_⟩
    · rintro (⟨q, hq, rfl⟩ | hn)
      exacts [by simpa using hq, h.further_mem_generator y.2 hn]
    · by_cases hr : p ∈ Set.range ι
      · obtain ⟨q, rfl⟩ := hr
        exact Or.inl ⟨q, by simpa using hp, rfl⟩
      · exact Or.inr hr⟩
  left_inv x := by
    refine Subtype.ext (Finset.ext fun q => ?_)
    rw [Finset.mem_preimage, mem_extend, or_iff_left (fun hn => hn ⟨q, rfl⟩)]
    exact ⟨fun ⟨u, hu, e⟩ => h.injective e ▸ hu, fun hq => ⟨q, hq, rfl⟩⟩
  right_inv y := by
    refine Subtype.ext (Finset.ext fun p => ?_)
    rw [mem_extend]
    refine ⟨?_, fun hp => ?_⟩
    · rintro (⟨q, hq, rfl⟩ | hn)
      exacts [by simpa using hq, h.further_mem_generator y.2 hn]
    · by_cases hr : p ∈ Set.range ι
      · obtain ⟨q, rfl⟩ := hr
        exact Or.inl ⟨q, by simpa using hp, rfl⟩
      · exact Or.inr hr

/-- The points of a generator in the second code. -/
theorem mem_generatorEquiv (x : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x})
    {p : Fin m'} :
    p ∈ (h.generatorEquiv x).1 ↔ (∃ q ∈ x.1, ι q = p) ∨ p ∉ Set.range ι := by
  show p ∈ x.1.image ι ∪ Finset.univ.filter (fun q => q ∉ Set.range ι) ↔ _
  exact mem_extend

/-- A renamed crossing is in a renamed generator exactly when it is in the generator. -/
theorem apply_mem_generatorEquiv (x : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x})
    (q : Fin m) : ι q ∈ (h.generatorEquiv x).1 ↔ q ∈ x.1 := by
  rw [h.mem_generatorEquiv, or_iff_left (fun hn => hn ⟨q, rfl⟩)]
  exact ⟨fun ⟨u, hu, e⟩ => h.injective e ▸ hu, fun hq => ⟨q, hq, rfl⟩⟩

/-- **The idempotents agree.** -/
theorem generatorIdem_generatorEquiv
    (x : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    generatorIdem low' (h.generatorEquiv x).1 = generatorIdem low x.1 := by
  unfold generatorIdem
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨p, hp, hl⟩
    rcases (h.mem_generatorEquiv x).1 hp with ⟨q, hq, rfl⟩ | hn
    · rw [h.low_eq q fun e => x.2.1 (e ▸ hq)] at hl
      refine ⟨q, hq, ?_⟩
      rcases hlq : low q with i | s <;> rw [hlq] at hl
      · simp at hl
      · simpa using hl
    · obtain ⟨i, -, hi⟩ := h.further_low p hn
      simp [hi] at hl
  · rintro ⟨q, hq, hl⟩
    exact ⟨ι q, (h.apply_mem_generatorEquiv x q).2 hq, by
      rw [h.low_eq q fun e => x.2.1 (e ▸ hq), hl]
      rfl⟩

/-! ### Polygons and the structure matrix -/

/-- The corners of a renamed set at a crossing are counted as in the set. -/
theorem cornerCount_image (S : Finset (Fin m × ZMod 4)) (q : Fin m) :
    cornerCount (S.image (cornerMap ι r)) (ι q) = cornerCount S q := by
  unfold cornerCount
  refine Finset.card_equiv (Equiv.subRight (r q)) fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
  rw [eq_cornerMap (r := r), h.mem_image_iff]

omit h in
/-- A renamed set has no corners at further crossings. -/
theorem cornerCount_further (S : Finset (Fin m × ZMod 4)) {p : Fin m'} (hp : p ∉ Set.range ι) :
    cornerCount (S.image (cornerMap ι r)) p = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => notMem_image hp j)

/-- A step of the search is renamed. -/
theorem grow_image (S T : Finset (Fin m × ZMod 4)) :
    grow edge' (S.image (cornerMap ι r)) (T.image (cornerMap ι r)) =
      (grow edge S T).image (cornerMap ι r) := by
  rw [grow, grow, Finset.filter_image]
  refine congrArg _ (Finset.filter_congr fun d _ => ?_)
  have hnext : (∃ e ∈ T.image (cornerMap ι r), faceNext edge' e = cornerMap ι r d) ↔
      ∃ e ∈ T, faceNext edge e = d := by
    simp only [Finset.exists_mem_image, h.faceNext_cornerMap, h.cornerMap_injective.eq_iff]
  rw [hnext, cornerMap_add, cornerMap_sub]
  simp only [h.mem_image_iff]

/-- An embedded disc stays one, and only then. -/
theorem isEmbeddedDisc_image_iff (hedge : ∀ d, edge (edge d) = d)
    (hedge' : ∀ d, edge' (edge' d) = d) (S : Finset (Fin m × ZMod 4)) :
    IsEmbeddedDisc edge' (S.image (cornerMap ι r)) ↔ IsEmbeddedDisc edge S := by
  have hinj := h.cornerMap_injective
  have hit : ∀ d n, (grow edge' (S.image (cornerMap ι r)))^[n] {cornerMap ι r d} =
      ((grow edge S)^[n] {d}).image (cornerMap ι r) := by
    intro d n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h.grow_image]
  have e1 : (S.image (cornerMap ι r)).image Prod.fst = (S.image Prod.fst).image ι := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  have e2 : (S.image (cornerMap ι r)).image (faceOf edge') =
      (S.image (faceOf edge)).image (Finset.image (cornerMap ι r)) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => h.faceOf_cornerMap hedge hedge' x
  have e3 : (Finset.univ.filter fun x : Fin m' × ZMod 4 =>
      x ∈ S.image (cornerMap ι r) ∨ (x.1, x.2 - 1) ∈ S.image (cornerMap ι r)) =
      (Finset.univ.filter fun x : Fin m × ZMod 4 => x ∈ S ∨ (x.1, x.2 - 1) ∈ S).image
        (cornerMap ι r) := by
    ext y
    constructor
    · intro hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨p, hp⟩ : y.1 ∈ Set.range ι := by
        by_contra hn
        exact hy.elim (fun hh => notMem_image hn y.2 hh) (notMem_image hn _)
      have hyy : y = cornerMap ι r (p, y.2 - r p) := by rw [← eq_cornerMap, hp]
      rw [hyy] at hy ⊢
      rw [cornerMap_sub, h.mem_image_iff, h.mem_image_iff] at hy
      exact Finset.mem_image_of_mem _ (by simpa using hy)
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [cornerMap_sub, h.mem_image_iff, h.mem_image_iff]
  unfold IsEmbeddedDisc
  rw [e1, e2, e3, Finset.card_image_of_injective _ h.injective,
    Finset.card_image_of_injective _ (Finset.image_injective hinj),
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  refine and_congr_right fun _ => and_congr ⟨fun H q j hj hj2 => ?_, fun H p j hj hj2 => ?_⟩ ?_
  · have hj' := h.mem_image_iff.2 hj
    have := H (ι q) (j + r q) hj' (by
      have := h.mem_image_iff.2 hj2
      rwa [← cornerMap_add (x := (q, j))] at this)
    rw [show (ι q, j + r q + 1) = cornerMap ι r (q, j + 1) from cornerMap_add (q, j) 1,
      show (ι q, j + r q + 3) = cornerMap ι r (q, j + 3) from cornerMap_add (q, j) 3,
      h.mem_image_iff, h.mem_image_iff] at this
    exact this
  · obtain ⟨⟨q, i⟩, hi, e⟩ := Finset.mem_image.1 hj
    obtain ⟨rfl, rfl⟩ : ι q = p ∧ i + r q = j := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    have hadd := fun k : ZMod 4 => cornerMap_add (ι := ι) (r := r) (q, i) k
    simp only [cornerMap] at hadd
    simp only [hadd] at hj2 ⊢
    exact (H q i hi (h.mem_image_iff.1 hj2)).imp h.mem_image_iff.2 h.mem_image_iff.2
  · simp only [Finset.exists_mem_image, hit]
    exact exists_congr fun d => and_congr_right fun _ =>
      (Finset.image_injective hinj).eq_iff

/-- **Counted polygons correspond.** -/
theorem isCountedPolygon_image_iff (hedge : ∀ d, edge (edge d) = d)
    (hedge' : ∀ d, edge' (edge' d) = d) (S : Finset (Fin m × ZMod 4))
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    IsCountedPolygon p₀' edge' (S.image (cornerMap ι r)) (h.generatorEquiv x).1
        (h.generatorEquiv y).1 ↔
      IsCountedPolygon p₀ edge S x.1 y.1 := by
  classical
  have hfilter : ∀ (A : Fin m' → Prop) (B : Fin m → Prop) [DecidablePred A] [DecidablePred B],
      (∀ q, A (ι q) ↔ B q) → (∀ p, p ∉ Set.range ι → ¬A p) →
      Finset.univ.filter A = (Finset.univ.filter B).image ι := by
    intro A B _ _ hAB hA
    ext p
    by_cases hp : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hp
      simp [hAB q, h.injective.mem_finset_image]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact iff_of_false (hA p hp) fun ⟨q, _, e⟩ => hp ⟨q, e⟩
  have hone : Finset.univ.filter (fun p => cornerCount (S.image (cornerMap ι r)) p = 1) =
      (Finset.univ.filter fun q => cornerCount S q = 1).image ι :=
    hfilter _ _ (fun q => by rw [h.cornerCount_image]) fun p hp => by
      rw [cornerCount_further S hp]
      simp
  have hone' : Finset.univ.filter
        (fun p => p ≠ p₀' ∧ cornerCount (S.image (cornerMap ι r)) p = 1) =
      (Finset.univ.filter fun q => q ≠ p₀ ∧ cornerCount S q = 1).image ι :=
    hfilter _ _ (fun q => by rw [h.cornerCount_image, ← h.extra, h.injective.ne_iff]) fun p hp => by
      rw [cornerCount_further S hp]
      simp
  have hmem : ∀ (q : Fin m) (j : ZMod 4),
      ((ι q, j) : Fin m' × ZMod 4) ∈ S.image (cornerMap ι r) ↔ (q, j - r q) ∈ S :=
    fun q j => by rw [eq_cornerMap (r := r), h.mem_image_iff]
  have h13 : ∀ q, (if ((ι q, 1) : Fin m' × ZMod 4) ∈ S.image (cornerMap ι r) then 1 else 0) +
        (if ((ι q, 3) : Fin m' × ZMod 4) ∈ S.image (cornerMap ι r) then 1 else 0) -
        (if ((ι q, 0) : Fin m' × ZMod 4) ∈ S.image (cornerMap ι r) then 1 else 0) -
        (if ((ι q, 2) : Fin m' × ZMod 4) ∈ S.image (cornerMap ι r) then (1 : ℤ) else 0) =
      (if (q, 1) ∈ S then 1 else 0) + (if (q, 3) ∈ S then 1 else 0) -
        (if (q, 0) ∈ S then 1 else 0) - (if (q, 2) ∈ S then (1 : ℤ) else 0) := by
    intro q
    simp only [hmem]
    rcases h.turn q with e | e <;> rw [e]
    · simp only [sub_zero]
    · rw [show (1 : ZMod 4) - 2 = 3 by decide, show (3 : ZMod 4) - 2 = 1 by decide,
        show (0 : ZMod 4) - 2 = 2 by decide, show (2 : ZMod 4) - 2 = 0 by decide]
      ring
  unfold IsCountedPolygon
  refine and_congr ⟨fun H q hq => ?_, fun H p hp => ?_⟩
    (and_congr ⟨fun H q hq => ?_, fun H p hp => ?_⟩
    (and_congr ⟨fun H q hq => ?_, fun H p hp => ?_⟩
      (and_congr (h.isEmbeddedDisc_image_iff hedge hedge' S) (and_congr ?_ ?_))))
  · have := H (ι q) (h.low_ne_extra hq)
    simp only [h.apply_mem_generatorEquiv] at this
    rwa [h13] at this
  · by_cases hr : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hr
      simp only [h.apply_mem_generatorEquiv]
      rw [h13]
      exact H q fun e => hp (by rw [e, h.extra])
    · have hx := (h.mem_generatorEquiv x (p := p)).2 (Or.inr hr)
      have hy := (h.mem_generatorEquiv y (p := p)).2 (Or.inr hr)
      simp [notMem_image hr, hx, hy]
  · exact h.cornerCount_image S q ▸ H (ι q) (h.low_ne_extra hq)
  · by_cases hr : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hr
      rw [h.cornerCount_image]
      exact H q fun e => hp (by rw [e, h.extra])
    · rw [cornerCount_further S hr]
      decide
  · refine h.cornerCount_image S q ▸ H (ι q) (Finset.mem_union.2 ?_)
    simp only [h.apply_mem_generatorEquiv]
    exact Finset.mem_union.1 hq
  · by_cases hr : p ∈ Set.range ι
    · obtain ⟨q, rfl⟩ := hr
      rw [h.cornerCount_image]
      refine H q (Finset.mem_union.2 ?_)
      simpa only [h.apply_mem_generatorEquiv] using Finset.mem_union.1 hp
    · rw [cornerCount_further S hr]
      decide
  · rw [← h.cornerMap_extra 0, h.mem_image_iff]
  · rw [hone, hone', ← h.extra, h.cornerCount_image, Finset.card_image_of_injective _ h.injective,
      Finset.card_image_of_injective _ h.injective]

/-- **The structure matrices agree.** -/
theorem typeDMatrix_apply (hedge : ∀ d, edge (edge d) = d)
    (hedge' : ∀ d, edge' (edge' d) = d)
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}) :
    typeDMatrix p₀' edge' low' up' P' (h.generatorEquiv x) (h.generatorEquiv y) =
      typeDMatrix p₀ edge low up P x y := by
  classical
  unfold typeDMatrix
  rw [h.generatorIdem_generatorEquiv, h.generatorIdem_generatorEquiv, h.faces_eq hedge hedge']
  congr 2
  symm
  refine Finset.sum_bij (fun F _ => F.image (Finset.image (cornerMap ι r))) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    refine ⟨Finset.image_subset_image hF.1, ?_⟩
    rw [Finset.image_biUnion]
    simp only [id_eq]
    rw [← Finset.biUnion_image, h.isCountedPolygon_image_iff hedge hedge']
    exact hF.2
  · intro F _ G _ hFG
    exact Finset.image_injective (Finset.image_injective h.cornerMap_injective) hFG
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_powerset] at hG
    obtain ⟨F, hF, rfl⟩ := Finset.subset_image_iff.1 hG.1
    refine ⟨F, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hF, ?_⟩, rfl⟩
    have := hG.2
    rw [Finset.image_biUnion] at this
    simp only [id_eq] at this
    rwa [← Finset.biUnion_image, h.isCountedPolygon_image_iff hedge hedge'] at this
  · intro F _
    rw [Finset.image_biUnion]
    simp only [id_eq]
    rw [← Finset.biUnion_image, ← h.extra, h.cornerCount_image]
    refine if_congr Iff.rfl rfl (congrArg _ (Finset.filter_congr fun j _ => ?_))
    rw [h.extra, ← h.cornerMap_extra j, h.mem_image_iff]
    rfl

/-- **The structures agree up to homotopy equivalence.** -/
theorem exists_typeD (hedge : ∀ d, edge (edge d) = d)
    (hedge' : ∀ d, edge' (edge' d) = d)
    {N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
    (hi : ∀ x, N.idem x = generatorIdem low x.1) (hδ : N.δ = typeDMatrix p₀ edge low up P) :
    ∃ N' : TypeD {y : Finset (Fin m') // IsBorderedGenerator p₀' low' up' y},
      (∀ y, N'.idem y = generatorIdem low' y.1) ∧
      N'.δ = typeDMatrix p₀' edge' low' up' P' ∧ N.IsHomotopyEquivalent N' := by
  set Φ := h.generatorEquiv
  refine ⟨{ idem := N.idem ∘ Φ.symm
            δ := N.δ.submatrix Φ.symm Φ.symm
            idem_mul_δ_mul_idem := fun x y => N.idem_mul_δ_mul_idem _ _
            δ_mul_δ := by
              rw [Matrix.submatrix_mul_equiv, N.δ_mul_δ]
              rfl }, fun y => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Φ.surjective y
    simp [Φ, hi, h.generatorIdem_generatorEquiv]
  · refine Matrix.ext fun a b => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective a
    obtain ⟨y, rfl⟩ := Φ.surjective b
    simp [Φ, hδ, h.typeDMatrix_apply hedge hedge']
  · have hid : ∀ u v, TorusAlgebra.ι (N.idem u) * N.idMatrix u v * TorusAlgebra.ι (N.idem v) =
        N.idMatrix u v := fun u v => CurveClassification.isCompatible_idMatrix (N := N) u v
    have hleft : N.idMatrix * N.δ = N.δ := CurveExistence.idMatrix_mul
      (CurveClassification.isCompatible_δ (N := N))
    have hright : N.δ * N.idMatrix = N.δ := CurveExistence.mul_idMatrix
      (CurveClassification.isCompatible_δ (N := N))
    refine ⟨N.idMatrix.submatrix id Φ.symm, N.idMatrix.submatrix Φ.symm id, 0, 0,
      fun u a => hid u (Φ.symm a), fun a u => hid (Φ.symm a) u, fun u v => by simp,
      fun u v => by simp, ?_, ?_, ?_, ?_⟩
    · show N.δ * N.idMatrix.submatrix id Φ.symm +
        N.idMatrix.submatrix id Φ.symm * N.δ.submatrix Φ.symm Φ.symm = 0
      rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_id_id N.δ,
        ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id, hright,
        hleft, CurveExistence.add_self]
    · show N.δ.submatrix Φ.symm Φ.symm * N.idMatrix.submatrix Φ.symm id +
        N.idMatrix.submatrix Φ.symm id * N.δ = 0
      rw [Matrix.submatrix_mul_equiv, ← Matrix.submatrix_id_id N.δ,
        ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id, hright,
        hleft, CurveExistence.add_self]
    · rw [Matrix.submatrix_mul_equiv, CurveExistence.idMatrix_mul
        (CurveClassification.isCompatible_idMatrix (N := N))]
      simp
    · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        CurveExistence.idMatrix_mul (CurveClassification.isCompatible_idMatrix (N := N))]
      simp [TypeD.idMatrix, Matrix.submatrix_diagonal_equiv, Function.comp_def]

end IsCodeEmbedding

end FloerTheory.BorderedUniqueness.Stabilised

end
