/-
Complements of countably many smooth images of codimension at least two.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths that avoid smooth images

A subset of a finite-dimensional real vector space has a path connected complement when it lies in
the union of countably many images of differentiable maps from vector spaces whose dimension is
smaller by at least two: for any two points `x` and `y` outside, the segments from `x` and `y` to
almost every third point avoid the subset.

## Main result

* `LaszloCone.isPathConnected_compl_of_subset_iUnion_range`
-/

open Set Module
open scoped ENNReal

namespace LaszloCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} {E : ι → Type*}

/-- The points on the rays from `x` through the points of the images. -/
def shadow (f : ∀ i, E i → V) (x : V) : Set V :=
  ⋃ i, range fun e : ℝ × E i => x + e.1 • (f i e.2 - x)

/-- The segment from a point outside `U` to a point outside its shadow avoids `U`. -/
theorem segment_subset_compl {f : ∀ i, E i → V} {U : Set V} (hU : U ⊆ ⋃ i, range (f i)) {x z : V}
    (hx : x ∉ U) (hz : z ∉ shadow f x) : segment ℝ x z ⊆ Uᶜ := by
  rw [segment_eq_image']
  rintro _ ⟨t, -, rfl⟩ hu
  obtain ⟨i, e, he⟩ := mem_iUnion.1 (hU hu)
  have ht : t ≠ 0 := fun ht => hx (by simpa [ht] using hu)
  refine hz (mem_iUnion.2 ⟨i, (t⁻¹, e), ?_⟩)
  simp [he, smul_smul, inv_mul_cancel₀ ht]

variable [FiniteDimensional ℝ V] [Countable ι] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- **The complement of smooth images of codimension at least two is path connected.** -/
theorem isPathConnected_compl_of_subset_iUnion_range {f : ∀ i, E i → V}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hdim : ∀ i, finrank ℝ (E i) + 1 < finrank ℝ V) {U : Set V}
    (hU : U ⊆ ⋃ i, range (f i)) : IsPathConnected Uᶜ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [subset_empty_iff.1 (hU.trans (iUnion_of_empty _).subset), compl_empty]
    exact convex_univ.isPathConnected univ_nonempty
  have hlt : ((finrank ℝ V - 1 : ℕ) : ℝ≥0∞) < finrank ℝ V :=
    Nat.cast_lt.2 (Nat.sub_one_lt_of_lt (hdim i₀))
  have hshadow : ∀ x, dimH (shadow f x) ≤ (finrank ℝ V - 1 : ℕ) := fun x => by
    rw [shadow, dimH_iUnion]
    refine iSup_le fun i => (ContDiff.dimH_range_le ?_).trans (Nat.cast_le.2 ?_)
    · exact contDiff_const.add (contDiff_fst.smul (((hf i).comp contDiff_snd).sub contDiff_const))
    · rw [finrank_prod, finrank_self]
      have := hdim i
      omega
  obtain ⟨x₀, hx₀⟩ : Uᶜ.Nonempty := by
    refine ((dense_compl_of_dimH_lt_finrank ?_).nonempty).mono (compl_subset_compl.2 hU)
    rw [dimH_iUnion]
    refine (iSup_le fun i => (hf i).dimH_range_le.trans (Nat.cast_le.2 ?_)).trans_lt hlt
    have := hdim i
    exact Nat.le_sub_of_add_le this.le
  refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
  obtain ⟨z, hz⟩ := (dense_compl_of_dimH_lt_finrank (s := shadow f x₀ ∪ shadow f y) (by
    rw [dimH_union]
    exact (max_le (hshadow _) (hshadow _)).trans_lt hlt)).nonempty
  rw [mem_compl_iff, mem_union, not_or] at hz
  exact (JoinedIn.of_segment_subset (segment_subset_compl hU hx₀ hz.1)).trans
    (JoinedIn.of_segment_subset (segment_subset_compl hU hy hz.2)).symm

end LaszloCone
