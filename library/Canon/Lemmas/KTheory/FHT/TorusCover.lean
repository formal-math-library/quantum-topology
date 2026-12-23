/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LatticeBoxes
import Canon.Lemmas.KTheory.FHT.TorusPieces
import Mathlib.Topology.LocalAtTarget

/-!
# The cells of a torus in its universal cover

A map `p` from a coordinate space that identifies exactly the points differing by integers cuts
its target along the images of the integral coordinate hyperplanes.  The open cell of a face is
carried homeomorphically onto its piece, and the closed segments over a cell and their ends map
properly to theirs.

## Main definitions

* `KTheory.IsLatticeQuotient`: the map `p`.
* `KTheory.axisBox`: the cells and subspaces of the faces.

## Main results

* `KTheory.IsLatticeQuotient.isOpenEmbedding_cell`: a cell is its piece.
* `KTheory.IsLatticeQuotient.isProperMap_segment`: a closed segment over a cell.
-/

open Topology Function Set

noncomputable section

namespace KTheory

variable {G ι X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [DecidableEq ι]

/-- The set in `A` at the coordinates of `Z` and in `B` at the others. -/
def axisBox (Z : Finset ι) (B : Set ℝ) : ι → Set ℝ :=
  fun i => if i ∈ Z then {0} else B

theorem update_axisBox_singleton (Z : Finset ι) (i : ι) (B : Set ℝ) :
    update (axisBox Z B) i {0} = axisBox (insert i Z) B := by
  funext k
  rcases eq_or_ne k i with rfl | hk <;> simp [axisBox, *]

theorem update_axisBox_self {Z : Finset ι} {i : ι} (hi : i ∉ Z) (B : Set ℝ) :
    update (axisBox Z B) i B = axisBox Z B := by
  funext k
  rcases eq_or_ne k i with rfl | hk <;> simp [axisBox, *]

theorem isCellCoord_axisBox {Z : Finset ι} {B : Set ℝ} (hB : IsOpen B ∧ B.OrdConnected) (i : ι) :
    IsCellCoord (axisBox Z B i) := by
  unfold axisBox
  split
  exacts [Or.inl ⟨0, rfl⟩, Or.inr hB]

theorem isCellCoord_axisBox_Ioo (Z : Finset ι) (i : ι) : IsCellCoord (axisBox Z (Ioo 0 1) i) :=
  isCellCoord_axisBox ⟨isOpen_Ioo, ordConnected_Ioo⟩ i

theorem isCellCoord_axisBox_univ (Z : Finset ι) (i : ι) : IsCellCoord (axisBox Z univ i) :=
  isCellCoord_axisBox ⟨isOpen_univ, ordConnected_univ⟩ i

theorem eq_zero_or_eq_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hm : ∃ m : ℤ, r = m) :
    r = 0 ∨ r = 1 := by
  obtain ⟨m, rfl⟩ := hm
  have h0 : (0 : ℤ) ≤ m := by exact_mod_cast hr.1
  have h1 : m ≤ 1 := by exact_mod_cast hr.2
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

/-- The map `p` identifies exactly the points differing by integers, and `K i` is the image of
the points whose coordinate `i` is an integer. -/
structure IsLatticeQuotient (p : WithTrivialAction G (ι → ℝ) → X) (K : ι → SubMulAction G X) :
    Prop where
  continuous_map : Continuous p
  isClosed : ∀ i, IsClosed (K i : Set X)
  surjective : Surjective p
  eq_iff : ∀ x y, p x = p y ↔ ∀ i, ∃ m : ℤ, x.out i - y.out i = m
  mem_iff : ∀ x i, p x ∈ K i ↔ ∃ m : ℤ, x.out i = m

namespace IsLatticeQuotient

variable {p : WithTrivialAction G (ι → ℝ) → X} {K : ι → SubMulAction G X}
  (hp : IsLatticeQuotient p K)

include hp

omit [DecidableEq ι] in
theorem not_mem_of_mem_Ioo {x : WithTrivialAction G (ι → ℝ)} {i : ι}
    (hx : x.out i ∈ Ioo (0 : ℝ) 1) : p x ∉ K i := fun h => by
  rcases eq_zero_or_eq_one (Ioo_subset_Icc_self hx) ((hp.mem_iff x i).1 h) with e | e <;>
    rw [e] at hx
  exacts [lt_irrefl _ hx.1, lt_irrefl _ hx.2]

omit [DecidableEq ι] in
theorem mem_of_eq_int {x : WithTrivialAction G (ι → ℝ)} {i : ι} (hx : x.out i = 0 ∨ x.out i = 1) :
    p x ∈ K i := by
  rcases hx with h | h
  exacts [(hp.mem_iff x i).2 ⟨0, by simpa using h⟩, (hp.mem_iff x i).2 ⟨1, by simpa using h⟩]

omit [DecidableEq ι] in
/-- A box in the closed cube that is the trace of a piece maps properly to the piece. -/
theorem isProperMap_restrict [Finite ι] [T2Space X] {C Z : Finset ι} {s t : ι → Set ℝ}
    (ht : ∀ i, IsCompact (t i)) (hst : ∀ i, s i ⊆ t i)
    (h : MapsTo p (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) (piece K C Z : Set X))
    (hback : ∀ x, (∀ i, x.out i ∈ t i) → p x ∈ piece K C Z → ∀ i, x.out i ∈ s i) :
    IsProperMap (h.restrict p (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      (piece K C Z : Set X)) := by
  have hcpt : IsCompact (coordBox (G := G) t : Set (WithTrivialAction G (ι → ℝ))) :=
    (isCompact_pi_infinite ht : IsCompact {x : ι → ℝ | ∀ i, x i ∈ t i})
  have : CompactSpace (coordBox (G := G) t : Set (WithTrivialAction G (ι → ℝ))) :=
    isCompact_iff_compactSpace.1 hcpt
  let q : (coordBox (G := G) t : Set (WithTrivialAction G (ι → ℝ))) → X := fun x => p x.1
  have hq : IsProperMap q := (hp.continuous_map.comp continuous_subtype_val).isProperMap
  let e : (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) ≃ₜ
      q ⁻¹' (piece K C Z : Set X) :=
    { toFun := fun x => ⟨⟨x.1, fun i => hst i (x.2 i)⟩, h x.2⟩
      invFun := fun x => ⟨x.1.1, hback x.1.1 x.1.2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine IsProperMap.comp (g := (piece K C Z : Set X).restrictPreimage q)
    (isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hq.continuous.restrictPreimage, IsClosedMap.restrictPreimage hq.isClosedMap _,
      fun y => Subtype.isCompact_iff.2 ?_⟩) e.isProperMap
  rw [show Subtype.val '' ((piece K C Z : Set X).restrictPreimage q ⁻¹' {y}) = q ⁻¹' {y.1} from
    Set.ext fun x => ⟨fun ⟨z, hz, hx⟩ => hx ▸ (congrArg Subtype.val hz : q z.1 = y.1),
      fun hx => ⟨⟨x, show q x ∈ (piece K C Z : Set X) by rw [show q x = y.1 from hx]; exact y.2⟩,
        Subtype.ext hx, rfl⟩⟩]
  exact hq.isCompact_preimage isCompact_singleton

/-- The cell maps into its piece. -/
theorem mapsTo_cell (Z : Finset ι) :
    MapsTo p (coordBox (G := G) (axisBox Z (Ioo 0 1)) : Set (WithTrivialAction G (ι → ℝ)))
      (piece K ∅ Z : Set X) := fun x hx => by
  refine ⟨fun i hi => hp.mem_of_eq_int (Or.inl ?_), fun i _ hi => hp.not_mem_of_mem_Ioo ?_⟩
  · simpa [axisBox, hi] using hx i
  · simpa [axisBox, hi] using hx i

/-- The cell is carried bijectively onto its piece. -/
theorem bijective_cell (Z : Finset ι) :
    Bijective ((hp.mapsTo_cell Z).restrict p
      (coordBox (G := G) (axisBox Z (Ioo 0 1)) : Set (WithTrivialAction G (ι → ℝ)))
      (piece K ∅ Z : Set X)) := by
  refine ⟨fun x y h => Subtype.ext (funext fun i => ?_), fun q => ?_⟩
  · obtain ⟨m, hm⟩ := (hp.eq_iff _ _).1 (congrArg Subtype.val h) i
    by_cases hi : i ∈ Z
    · have hx : x.1.out i = 0 := by simpa [axisBox, hi] using x.2 i
      have hy : y.1.out i = 0 := by simpa [axisBox, hi] using y.2 i
      exact hx.trans hy.symm
    · have hx : x.1.out i ∈ Ioo (0 : ℝ) 1 := by simpa [axisBox, hi] using x.2 i
      have hy : y.1.out i ∈ Ioo (0 : ℝ) 1 := by simpa [axisBox, hi] using y.2 i
      have h1 : -1 < m := by exact_mod_cast (by linarith [hx.1, hy.2] : (-1 : ℝ) < m)
      have h2 : m < 1 := by exact_mod_cast (by linarith [hx.2, hy.1] : (m : ℝ) < 1)
      obtain rfl : m = 0 := by omega
      exact sub_eq_zero.1 (hm.trans Int.cast_zero)
  · obtain ⟨y, hy⟩ := hp.surjective q.1
    set x : WithTrivialAction G (ι → ℝ) :=
      WithTrivialAction.mk fun i => Int.fract (y.out i) with hxdef
    have hxy : p x = q.1 := hy ▸ (hp.eq_iff x y).2 fun i =>
      ⟨-⌊y.out i⌋, by
        show Int.fract (y.out i) - y.out i = _
        rw [Int.fract, Int.cast_neg]; ring⟩
    refine ⟨⟨x, fun i => ?_⟩, Subtype.ext hxy⟩
    have h0 : x.out i = 0 ↔ p x ∈ K i := ⟨fun h => hp.mem_of_eq_int (Or.inl h), fun h => by
      rcases eq_zero_or_eq_one ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        ((hp.mem_iff x i).1 h) with e | e
      exacts [e, absurd e (Int.fract_lt_one _).ne]⟩
    by_cases hi : i ∈ Z
    · simp only [axisBox, hi, if_true, mem_singleton_iff]
      exact h0.2 (hxy ▸ q.2.1 i hi)
    · simp only [axisBox, hi, if_false]
      refine ⟨(Int.fract_nonneg _).lt_of_ne fun h => ?_, Int.fract_lt_one _⟩
      exact q.2.2 i (Finset.notMem_empty i) hi (hxy ▸ h0.1 h.symm)

variable [Finite ι] [T2Space X]

theorem isProperMap_cell (Z : Finset ι) :
    IsProperMap ((hp.mapsTo_cell Z).restrict p
      (coordBox (G := G) (axisBox Z (Ioo 0 1)) : Set (WithTrivialAction G (ι → ℝ)))
      (piece K ∅ Z : Set X)) := by
  refine hp.isProperMap_restrict (t := axisBox Z (Icc 0 1)) (fun i => ?_) (fun i => ?_) _
    fun x hx hpx i => ?_
  · unfold axisBox; split
    exacts [isCompact_singleton, isCompact_Icc]
  · unfold axisBox; split
    exacts [subset_rfl, Ioo_subset_Icc_self]
  · have hx' := hx i
    by_cases hi : i ∈ Z
    · simpa [axisBox, hi] using hx'
    · simp only [axisBox, hi, if_false] at hx' ⊢
      refine ⟨hx'.1.lt_of_ne fun h => hpx.2 i (Finset.notMem_empty i) hi ?_,
        hx'.2.lt_of_ne fun h => hpx.2 i (Finset.notMem_empty i) hi ?_⟩
      exacts [hp.mem_of_eq_int (Or.inl h.symm), hp.mem_of_eq_int (Or.inr h)]

theorem isOpenEmbedding_cell (Z : Finset ι) :
    IsOpenEmbedding ((hp.mapsTo_cell Z).restrict p
      (coordBox (G := G) (axisBox Z (Ioo 0 1)) : Set (WithTrivialAction G (ι → ℝ)))
      (piece K ∅ Z : Set X)) :=
  IsEmbedding.isOpenEmbedding_of_surjective
    (IsClosedEmbedding.of_continuous_injective_isClosedMap (hp.isProperMap_cell Z).continuous
      (hp.bijective_cell Z).1 (hp.isProperMap_cell Z).isClosedMap).isEmbedding
    (hp.bijective_cell Z).2

variable {i : ι} {Z : Finset ι} (hi : i ∉ Z)
include hi

omit [Finite ι] [T2Space X] in
theorem mapsTo_segment :
    MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i (Icc 0 1)) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K (insert i ∅) Z : Set X) := fun x hx => by
  refine ⟨fun k hk => hp.mem_of_eq_int (Or.inl ?_), fun k hk hk' => hp.not_mem_of_mem_Ioo ?_⟩
  · have hki : k ≠ i := fun h => hi (h ▸ hk)
    simpa [axisBox, hk, hki] using hx k
  · have hki : k ≠ i := by simpa using hk
    simpa [axisBox, hk', hki] using hx k

theorem isProperMap_segment :
    IsProperMap ((hp.mapsTo_segment hi).restrict p
      (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i (Icc 0 1)) :
        Set (WithTrivialAction G (ι → ℝ))) (piece K (insert i ∅) Z : Set X)) := by
  refine hp.isProperMap_restrict (t := axisBox Z (Icc 0 1)) (fun k => ?_) (fun k => ?_) _
    fun x hx hpx k => ?_
  · unfold axisBox; split
    exacts [isCompact_singleton, isCompact_Icc]
  · rcases eq_or_ne k i with rfl | hki
    · simp [axisBox, hi]
    · rw [update_of_ne hki]
      unfold axisBox; split
      exacts [subset_rfl, Ioo_subset_Icc_self]
  · have hx' := hx k
    rcases eq_or_ne k i with rfl | hki
    · simpa [axisBox, hi] using hx'
    · rw [update_of_ne hki]
      by_cases hk : k ∈ Z
      · simpa [axisBox, hk] using hx'
      · simp only [axisBox, hk, if_false] at hx' ⊢
        have hk' : k ∉ insert i (∅ : Finset ι) := by simpa using hki
        refine ⟨hx'.1.lt_of_ne fun h => hpx.2 k hk' hk ?_,
          hx'.2.lt_of_ne fun h => hpx.2 k hk' hk ?_⟩
        exacts [hp.mem_of_eq_int (Or.inl h.symm), hp.mem_of_eq_int (Or.inr h)]

omit hi [Finite ι] [T2Space X] in
theorem mapsTo_ends :
    MapsTo p (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {0, 1}) :
      Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ (insert i Z) : Set X) := fun x hx => by
  refine ⟨fun k hk => hp.mem_of_eq_int ?_, fun k _ hk => hp.not_mem_of_mem_Ioo ?_⟩
  · rcases eq_or_ne k i with rfl | hki
    · simpa using hx k
    · have hk' : k ∈ Z := (Finset.mem_insert.1 hk).resolve_left hki
      exact Or.inl (by simpa [axisBox, hk', hki] using hx k)
  · have hki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self i Z)
    have hk' : k ∉ Z := fun h => hk (Finset.mem_insert_of_mem h)
    simpa [axisBox, hk', hki] using hx k

omit hi in
theorem isProperMap_ends :
    IsProperMap (hp.mapsTo_ends.restrict p
      (coordBox (G := G) (update (axisBox Z (Ioo 0 1)) i {0, 1}) :
        Set (WithTrivialAction G (ι → ℝ))) (piece K ∅ (insert i Z) : Set X)) := by
  refine hp.isProperMap_restrict (t := update (axisBox Z (Icc 0 1)) i {0, 1}) (fun k => ?_)
    (fun k => ?_) _ fun x hx hpx k => ?_
  · rcases eq_or_ne k i with rfl | hki
    · simp
    · rw [update_of_ne hki]; unfold axisBox; split
      exacts [isCompact_singleton, isCompact_Icc]
  · rcases eq_or_ne k i with rfl | hki
    · simp
    · rw [update_of_ne hki, update_of_ne hki]
      unfold axisBox; split
      exacts [subset_rfl, Ioo_subset_Icc_self]
  · have hx' := hx k
    rcases eq_or_ne k i with rfl | hki
    · simpa using hx'
    · rw [update_of_ne hki] at hx' ⊢
      by_cases hk : k ∈ Z
      · simpa [axisBox, hk] using hx'
      · simp only [axisBox, hk, if_false] at hx' ⊢
        have hk' : k ∉ insert i Z := by simp [hki, hk]
        refine ⟨hx'.1.lt_of_ne fun h => hpx.2 k (Finset.notMem_empty k) hk' ?_,
          hx'.2.lt_of_ne fun h => hpx.2 k (Finset.notMem_empty k) hk' ?_⟩
        exacts [hp.mem_of_eq_int (Or.inl h.symm), hp.mem_of_eq_int (Or.inr h)]

end IsLatticeQuotient

end KTheory
