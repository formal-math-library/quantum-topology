/-
Values of the linearised operator of a trajectory that moves, and agreement on charts.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The linearised operator along a moving path

On space with the Euclidean metric the linearised operator of a path reads the connection of the
time at which it is evaluated, and adds the velocity of the variation with the sign of `d/dt`.

## Main results

* `GaugeAnalysis.WebsExamples.linearizedOperator_moving`: the connection of the time is the one used.
* `GaugeAnalysis.WebsExamples.linearizedOperator_velocity`: the velocity enters positively.
* `GaugeAnalysis.WebsExamples.not_agreeOnCharts_section`: agreement compares sections too.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebsExamples

variable {P : BifoldBundle (smoothAtlas 3)} (L : SpinLift P ((univ : Set (Coord 3)) \ (∅ ∪ ∅)))

/-- Along the path `t J dx₀` a constant section `a` is sent at the time `t` to `-t [J, a]` in the
first component of the one-form. -/
theorem linearizedOperator_moving (a : End3) (t : ℝ) (x : Coord 3) :
    (linearizedOperator flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) L
        (fun s _ _ μ => if μ = 0 then s • generator else 0)
        (fun _ => ((fun _ _ => a), (0 : FrameOneForm (smoothAtlas 3)))) t).2 () x 0 =
      -(t • (generator * a - a * generator)) := by
  show deriv (fun _ : ℝ => (0 : End3)) t +
      (starTwo flatMetric (covCurl _ 0) () x 0 +
        Perturbation.gradientDeriv _ flatMetric L _ 0 () x 0 -
        covDeriv (A := smoothAtlas 3) (fun _ _ μ => if μ = 0 then t • generator else 0)
          (fun _ _ => a) () x 0) = _
  have hz : ∀ μ ν, covCurl (fun _ _ μ => if μ = 0 then t • generator else 0)
      (0 : FrameOneForm (smoothAtlas 3)) () x μ ν = 0 := fun μ ν => by
    have e : ∀ y κ, (0 : FrameOneForm (smoothAtlas 3)) () y κ = (0 : End3) := fun _ _ => rfl
    have m₀ : ∀ b : End3, b * 0 = 0 := mul_zero
    have m₁ : ∀ b : End3, 0 * b = 0 := zero_mul
    simp [covCurl, pderiv, e, m₀, m₁]
  have hc : covDeriv (A := smoothAtlas 3) (fun _ _ μ => if μ = 0 then t • generator else 0)
      (fun _ _ => a) () x 0 = t • (generator * a - a * generator) := by
    simp [covDeriv, pderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_apply_eq_comp, smul_sub]
  rw [hc]
  simp [starTwo, hz, Perturbation.gradientDeriv, gradient_nil_eq, smul_zero_end]

/-- At the product connection the section `t a` is sent to `a`: the derivative in time is added. -/
theorem linearizedOperator_velocity (a : End3) (t : ℝ) (x : Coord 3) :
    (linearizedOperator flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) L
        (fun _ _ _ _ => 0)
        (fun s => ((fun _ _ => s • a), (0 : FrameOneForm (smoothAtlas 3)))) t).1 () x = a := by
  show deriv (fun s : ℝ => s • a) t + -covAdjoint flatMetric (fun _ _ _ => 0) 0 () x = a
  have hr : ∀ μ, raised flatMetric (0 : FrameOneForm (smoothAtlas 3)) () μ = fun _ => (0 : End3) :=
    fun μ => by
      funext y
      show Real.sqrt _ • ∑ ν, _ • (0 : End3) = 0
      simp [smul_zero_end]
  simp [covAdjoint, hr, pderiv]
  exact ((hasDerivAt_id t).smul_const a).deriv.trans (one_smul ℝ a)

/-- Paths with different sections and the same one-forms do not agree on the charts. -/
theorem not_agreeOnCharts_section {a : End3} (ha : a ≠ 0) :
    ¬ AgreeOnCharts (A := smoothAtlas 3)
      (fun _ => ((fun _ _ => a), (0 : FrameOneForm (smoothAtlas 3)))) 0 := fun h =>
  ha (h 0 () 0 trivial).1

end GaugeAnalysis.WebsExamples

end
