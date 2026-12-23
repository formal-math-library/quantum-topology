/-
No shift where an irreducible critical point is degenerate.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.GaugeAnalysis.HalfTurnDegenerate

/-!
# No shift on the half-turn manifold

The half-turn manifold has a degenerate irreducible critical point, so it has no shift.

* `GaugeAnalysis.HalfTurnFlat.not_isShift`: there is no shift.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.HalfTurnFlat

variable (π : (loopFreeFamily halfTurnModel).Element)

/-- **There is no shift.** -/
theorem not_isShift (δ : ℝ) : ¬ IsShift (loopFreeFamily halfTurnModel) π δ := fun h => by
  obtain ⟨u, hu, hne, h0⟩ := exists_ne_zero_hessian_eq_zero π
  have hcrit : connection ∈ criticalSet (loopFreeFamily halfTurnModel) π :=
    ⟨isConnection_connection, by
      funext a x
      simp [vectorField, starCurvature_connection, PerturbationFamily.gradient, loopFreeFamily,
        PerturbationFamily.ofConstant]⟩
  have := h.2 connection 0 (Or.inr ⟨hcrit, isIrreducible_connection⟩)
    ⟨u, hu, hne, by rw [h0, zero_smul]⟩
  linarith [h.1, abs_zero (α := ℝ)]

end GaugeAnalysis.HalfTurnFlat
