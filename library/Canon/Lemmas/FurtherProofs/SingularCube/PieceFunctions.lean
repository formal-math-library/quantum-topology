/-
Partitions of unity that separate finitely many closed sets of a Euclidean space.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions that separate pieces

The pieces of a cobordism in disjoint balls are moved by smooth functions of sum one, each of which
is `1` on one of the balls.

## Main results

* `IsPartition`, `exists_isPartition`: such functions and their existence.
* `IsPartition.isolate`: on a ball a weighted sum of the functions is the weight of the ball.
-/

open Set Function
open scoped ContDiff Manifold

namespace FurtherProofs.SingularCube

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The functions `ψ i`, `i ∈ I`, are smooth, with values in `[0, 1]` and sum one, and `ψ i` is `1`
on the set `B i`; the functions of the other indices are zero. -/
structure IsPartition [Fintype ι] (B : ι → Set E) (I : Finset ι) (ψ : ι → E → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (ψ i)
  nonneg : ∀ i x, 0 ≤ ψ i x
  sum_eq_one : ∀ x, ∑ i, ψ i x = 1
  eq_zero : ∀ i ∉ I, ∀ x, ψ i x = 0
  eq_one : ∀ i ∈ I, ∀ x ∈ B i, ψ i x = 1

/-- The functions of the other indices are zero on `B i`. -/
theorem IsPartition.eq_zero_of_mem [Fintype ι] {B : ι → Set E} {I : Finset ι} {ψ : ι → E → ℝ}
    (h : IsPartition B I ψ) {i j : ι} (hi : i ∈ I) (hj : j ≠ i) {x : E} (hx : x ∈ B i) :
    ψ j x = 0 := by
  classical
  have h1 := h.sum_eq_one x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.eq_one i hi x hx, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => h.nonneg k x] at h1
  exact h1 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- On the set `B i` a weighted sum of the functions is the weight of the index `i`. -/
theorem IsPartition.isolate [Fintype ι] {B : ι → Set E} {I : Finset ι} {ψ : ι → E → ℝ}
    (h : IsPartition B I ψ) {i : ι} (hi : i ∈ I) {x : E} (hx : x ∈ B i) (τ : ι → ℝ) :
    ∑ j, τ j * ψ j x = τ i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h.eq_zero_of_mem hi hj hx, mul_zero])
    fun h => absurd (Finset.mem_univ i) h, h.eq_one i hi x hx, mul_one]

/-- **Disjoint closed sets** are separated by a partition of unity. -/
theorem exists_isPartition [FiniteDimensional ℝ E] [Fintype ι] {B : ι → Set E} {I : Finset ι}
    (hI : I.Nonempty) (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set ι).PairwiseDisjoint B) :
    ∃ ψ, IsPartition B I ψ := by
  classical
  let U : I → Set E := fun i => ⋂ j ∈ I.erase i, (B j)ᶜ
  have hU (i : I) : IsOpen (U i) := isOpen_biInter_finset fun j hj =>
    (hB j (Finset.mem_of_mem_erase hj)).isOpen_compl
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ U hU
    fun x _ => by
      by_cases h : ∃ i ∈ I, x ∈ B i
      · obtain ⟨i, hi, hx⟩ := h
        refine mem_iUnion.2 ⟨⟨i, hi⟩, mem_iInter₂.2 fun j hj hxj => ?_⟩
        exact disjoint_left.1 (hd (Finset.mem_of_mem_erase hj) hi (Finset.ne_of_mem_erase hj)) hxj
          hx
      · push Not at h
        exact mem_iUnion.2 ⟨⟨_, hI.choose_spec⟩, mem_iInter₂.2 fun j hj =>
          h j (Finset.mem_of_mem_erase hj)⟩
  have h1 (x : E) : ∑ i : I, f i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  refine ⟨fun i x => if h : i ∈ I then f ⟨i, h⟩ x else 0, fun i => ?_, fun i x => ?_, fun x => ?_,
    fun i hi x => dif_neg hi, fun i hi x hx => ?_⟩
  · by_cases h : i ∈ I
    · simpa only [h, dite_true] using (f ⟨i, h⟩).contMDiff.contDiff
    · simpa only [h, dite_false] using contDiff_const
  · by_cases h : i ∈ I
    · simpa only [h, dite_true] using f.nonneg ⟨i, h⟩ x
    · simp only [h, dite_false, le_refl]
  · rw [← Finset.sum_subset (Finset.subset_univ I) fun i _ hi => dif_neg hi,
      ← Finset.sum_coe_sort I]
    simpa only [Finset.coe_mem, dite_true] using h1 x
  · simp only [hi, dite_true]
    refine (Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) fun h =>
      absurd (Finset.mem_univ _) h).symm.trans (h1 x)
    by_contra hne
    exact mem_iInter₂.1 (hf j (subset_tsupport _ hne)) i
      (Finset.mem_erase.2 ⟨fun e => hj (Subtype.ext e.symm), hi⟩) hx

end FurtherProofs.SingularCube
