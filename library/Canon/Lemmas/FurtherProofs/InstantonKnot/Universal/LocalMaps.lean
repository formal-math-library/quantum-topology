/-
Near a point of an open set the identity is a smooth map of the space to the set.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Maps to an open set near a point

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiff_eventuallyEq_id`: near a point of an open set the
  identity is a smooth map of the space to the set.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Line

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Near a point of an open set the identity is a smooth map of the space to the set. -/
theorem exists_contDiff_eventuallyEq_id [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U) {p : P}
    (hp : p ∈ U) : ∃ ψ : P → P, ContDiff ℝ ∞ ψ ∧ (∀ q, ψ q ∈ U) ∧ ψ =ᶠ[𝓝 p] id := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU p hp
  let χ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun q => p + χ q • (q - p), contDiff_const.add
    (χ.contDiff.smul (contDiff_id.sub contDiff_const)), fun q => h ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hq : ‖q - p‖ < r
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hq
    · rwa [χ.zero_of_le_dist (by rw [dist_eq_norm]; exact not_lt.1 hq), zero_mul]
  · filter_upwards [χ.eventuallyEq_one] with q hq
    simp [hq]

end Line

end FurtherProofs.InstantonKnot
