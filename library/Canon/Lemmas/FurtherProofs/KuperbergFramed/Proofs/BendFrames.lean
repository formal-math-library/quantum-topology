/-
The framing which turns about its third vector around a bend.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LastTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentFunction

/-!
# The framing around a bend

A framing which is constant in the chart of a bend is turned about its third vector. The symmetry of
the bend turns this framing into one of the same form, up to a half turn about the first vector.

## Main definitions

* `chartAngle ψ u`: the angle `u` in the chart `ψ`, cut off away from the bend.

## Main results

* `lastTurnFrame_chart`: the turned framing in the chart.
* `turnFrame_lastTurnFrame_chart`: the turned framing in the chart of the symmetric bend.
-/

open Set Metric Manifold Manifold3.KKT Real
open Canon.BirthModel (Space)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The symmetry of a bend exchanges the angle and its complement. -/
theorem bendAngle_bendFlip (y : Space) : bendAngle (bendFlip y) = π / 2 - bendAngle y := by
  have h1 : ∀ x, smoothTransition (1 - x) = 1 - smoothTransition x := fun x => by
    rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm,
      div_self (smoothTransition.pos_denom x).ne']
  rw [bendAngle, bendAngle, show (1 + 4 * (bendFlip y 1 - bendFlip y 2)) / 2 =
    1 - (1 + 4 * (y 1 - y 2)) / 2 by simp; ring, h1]
  ring

variable {M : Type} [TopologicalSpace M] {ψ : OpenPartialHomeomorph M Space} {u : Space → ℝ}
  {y : Space}

/-- The angle `u` in the chart of a bend, cut off away from the bend. -/
def chartAngle (ψ : OpenPartialHomeomorph M Space) (u : Space → ℝ) : M → ℝ :=
  chartMix ψ (⟨60, 120, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space)) u 0

/-- The angle near the bend. -/
theorem chartAngle_symm (hball : closedBall 0 128 ⊆ ψ.target) (hy : ‖y‖ ≤ 60) :
    chartAngle ψ u (ψ.symm y) = u y := by
  rw [chartAngle, chartMix_symm (hball (mem_closedBall_zero_iff.2 (by linarith))),
    ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 hy)]
  ring

/-- The angle away from the bend. -/
theorem chartAngle_eq_zero {p : M} (hp : p ∉ ψ.symm '' closedBall 0 120) :
    chartAngle ψ u p = 0 :=
  chartMix_of_notMem (fun _ hy => ContDiffBump.zero_of_le_dist _ (not_le.1 hy).le) hp

theorem continuous_chartAngle [T2Space M] (hball : closedBall 0 128 ⊆ ψ.target)
    (hu : Continuous u) : Continuous (chartAngle ψ u) :=
  continuous_chartMix (isCompact_closedBall (0 : Space) 120)
    ((closedBall_subset_closedBall (by norm_num)).trans hball) (ContDiffBump.continuous _)
    (fun _ hy => ContDiffBump.zero_of_le_dist _ (not_le.1 hy).le) hu continuous_const

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a : M → ℝ}

/-- **The turned framing in the chart of a bend.** -/
theorem lastTurnFrame_chart
    (hF : ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree)) (v : VecThree) :
    lastTurnFrame F a (ψ.symm y) v =
      mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (a (ψ.symm y)) v) := by
  rw [lastTurnFrame_apply, hF, lastTurn_apply]
  rfl

/-- **The turned framing in the chart of the symmetric bend.** -/
theorem turnFrame_lastTurnFrame_chart (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hy : bendFlip y ∈ ψ.target)
    (hF : ∀ v : VecThree, F (ψ.symm (bendFlip y)) v =
      mfderiv (𝓡 3) (𝓡 3) ψ.symm (bendFlip y) (!₂[v 2, v 0, v 1] : VecThree)) (v : VecThree) :
    turnFrame (lastTurnFrame F a) ((ψ.transHomeomorph bendFlip.toHomeomorph).symm y) v =
      mfderiv (𝓡 3) (𝓡 3) (ψ.transHomeomorph bendFlip.toHomeomorph).symm y
        (bendTurn (π / 2 - a (ψ.symm (bendFlip y))) v) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (bendFlip y) :=
    (isLocalDiffeomorphAt_chart_symm hψ hy).mdifferentiableAt (by simp)
  have h2 : ∀ w : VecThree, mfderiv (𝓡 3) (𝓡 3)
      (ψ.transHomeomorph bendFlip.toHomeomorph).symm y w =
        mfderiv (𝓡 3) (𝓡 3) ψ.symm (bendFlip y) (bendFlip w) := fun w => by
    refine (mfderiv_comp_apply (g := ψ.symm) (f := bendFlip) y h1
      bendFlip.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt w).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg _ (congrArg (· w) bendFlip.toContinuousLinearEquiv.fderiv)
  rw [h2]
  refine (lastTurnFrame_chart hF (halfTurn v)).trans (congrArg _ ?_)
  ext i
  fin_cases i <;> simp [bendTurn, cos_pi_div_two_sub, sin_pi_div_two_sub]
  ring

end FurtherProofs.KuperbergFramed

end
