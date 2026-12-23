/-
Operators which are bounded by compact operators.
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Operators bounded by compact ones

An operator `T` with `‖T x‖ ≤ C * ‖S x‖` for a compact operator `S` is compact.

## Main result

* `FurtherProofs.PropertyP.isCompactOperator_of_norm_le`: compactness by comparison.
-/

open Metric Set

namespace FurtherProofs.PropertyP

/-- An operator which is bounded by a compact one is compact. -/
theorem isCompactOperator_of_norm_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {S : X →L[ℝ] Y} (hS : IsCompactOperator S) {T : X →L[ℝ] Z} {C : ℝ}
    (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap one_pos).2 ?_
  refine (TotallyBounded.closure ?_).isCompact_of_isClosed isClosed_closure
  refine totallyBounded_iff.2 fun ε hε => ?_
  have hδ : 0 < ε / (|C| + 1) := by positivity
  have h1 : TotallyBounded (S '' closedBall 0 1) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t, ht, htf, hcover⟩ := exists_subset_image_finite_and.1
    (finite_approx_of_totallyBounded h1 _ hδ)
  refine ⟨T '' t, htf.image T, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem S hx))
  refine mem_iUnion₂.2 ⟨T y, mem_image_of_mem T hy, ?_⟩
  rw [mem_ball, dist_eq_norm] at hxy ⊢
  have h2 : ‖T x - T y‖ ≤ |C| * ‖S x - S y‖ := by
    rw [← map_sub, ← map_sub]
    exact (h _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  refine h2.trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hxy
  nlinarith [norm_nonneg (S x - S y)]

end FurtherProofs.PropertyP
