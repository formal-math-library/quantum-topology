/-
Problems on the closed disc as problems with an end at a boundary point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Patched
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointOperator

/-!
# Pointed problems

A problem on the closed disc whose boundary condition is real near infinity has an end there in the
frame of a boundary point, once its term of order zero is cut off.

## Main definitions

* `KnotContact.EndProblem.pointed E ρ N`: the problem with an end.

## Main results

* `KnotContact.EndProblem.isOver_pointed`: far out it is the operator of a boundary point.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A smooth map of the half plane that is cut off is smooth. -/
theorem contDiffOn_cutOff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℝ} (hN : 0 < N)
    {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f upperHalf) :
    ContDiffOn ℝ ∞ (fun z => Real.smoothTransition (2 - ‖z‖ / N) • f z) upperHalf :=
  ContDiffOn.smul (fun z _ => ((contDiffAt_innerCutOff hN z).comp z
    (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt) hf

namespace EndProblem

/-- The problem in the frame of a boundary point at infinity, with its term of order zero cut off
beyond the radius `N`. -/
def pointed (E : EndProblem) (ρ N : ℝ) : EndProblem :=
  { E with
    potential := gaugePotential (pointFrame ρ) fun z =>
      Real.smoothTransition (2 - ‖z‖ / N) • E.potential z }

variable {E : EndProblem} {ρ N : ℝ}

/-- Far out the problem is the operator of a boundary point. -/
theorem isOver_pointed (hρ : 0 < ρ) (hN : 0 < N) (hF : ContDiff ℝ ∞ E.frame)
    (hr : ∀ s, LinearIndependent ℂ fun i => E.frame s (Pi.single i 1))
    (hfar : ∀ s : ℝ, ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ))
    (hB : ContDiffOn ℝ ∞ E.potential upperHalf) : (E.pointed ρ N).IsOver (pointOperator ρ) where
  contDiff_frame := hF
  totallyReal := hr
  contDiffOn_potential := contDiffOn_gauged (contDiff_pointFrame hρ).contDiffOn
    (fun z _ => bijective_pointFrame z) (contDiffOn_cutOff hN hB)
  eq_top := by
    refine ⟨max ρ (2 * N), fun s hs =>
      ContinuousLinearMap.ext (hfar s ((le_max_left _ _).trans hs)), fun z _ hz => ?_⟩
    have h : 2 - ‖z‖ / N ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hN]
      exact (le_max_right _ _).trans hz
    refine ContinuousLinearMap.ext fun v => ?_
    simp [pointed, pointOperator, EndOperator.potential, gaugePotential,
      Real.smoothTransition.zero_of_nonpos h]

end EndProblem

end KnotContact

end
