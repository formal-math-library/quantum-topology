/-
The derivative of a gradient at the product connection.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.Gradient

/-!
# A derivative of a gradient that is not zero

The gradient of the cylinder function of the linking torus at the connection with winding `c` is a
fixed form times `sin (π c) / 2`, so at the product connection its derivative in the direction of
the winding is that form times `π / 2`, which is not zero on the core.

## Main results

* `GaugeAnalysis.WebsExamples.gradientDeriv_linkingDatum`: the derivative.
* `GaugeAnalysis.WebsExamples.gradientDeriv_linkingDatum_ne_zero`: it is not zero on the core.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open InstantonWeb InstantonWeb.FlatModel CylinderExamples GradientExamples
open FarTopology.Excision.CircleModel

/-- Windings add up. -/
theorem windingConnection_add_smul (c s : ℝ) :
    windingConnection c + s • windingConnection 1 = windingConnection (c + s) := by
  funext i x μ
  change (c * turnWeight (x 1 ^ 2 + x 2 ^ 2) * ![0, -x 2, x 1] μ) • generator +
    s • ((1 * turnWeight (x 1 ^ 2 + x 2 ^ 2) * ![0, -x 2, x 1] μ) • generator) =
      ((c + s) * turnWeight (x 1 ^ 2 + x 2 ^ 2) * ![0, -x 2, x 1] μ) • generator
  rw [smul_smul, ← add_smul (R := ℝ) (M := End3)]
  congr 1
  ring

/-- At the product connection the derivative of the gradient in the direction of the winding is
`π / 2` times the tube of density along the circles. -/
theorem gradientDeriv_linkingDatum (x : Coord 3) (μ : Fin 3) :
    Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
        (windingConnection 0) (windingConnection 1) () x μ =
      (Real.pi / 2 * tubeWeight x * turnField x μ) • generator := by
  have e : (fun s : ℝ => Perturbation.gradient [(1, linkingDatum)] (scaledMetric 1 one_ne_zero)
      twistedLift (windingConnection 0 + s • windingConnection 1) () x μ) =
      fun s => (Real.sin (Real.pi * s) / 2 * tubeWeight x * turnField x μ) • generator := by
    funext s
    rw [windingConnection_add_smul, zero_add,
      gradient_linkingDatum s one_pos (scaledMetric 1 one_ne_zero) fun _ _ => rfl]
    simp [torusGradient]
  have h : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
  show deriv _ 0 = _
  rw [e]
  exact ((((h.div_const 2).mul_const _).mul_const _).smul_const generator).deriv

/-- On the core this derivative is not zero. -/
theorem gradientDeriv_linkingDatum_ne_zero :
    Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
      (windingConnection 0) (windingConnection 1) () (pt 0 2 0) 2 ≠ 0 := by
  rw [gradientDeriv_linkingDatum]
  have hp : discPoint 0 0 = 0 := by ext k; fin_cases k <;> rfl
  have hd : (0 : Disc) ∈ Function.support (densityBump.normed MeasureTheory.volume) := by
    rw [densityBump.support_normed_eq]
    exact Metric.mem_ball_self (by norm_num [densityBump])
  intro h
  have h1 := congrArg (fun v : End3 => v (EuclideanSpace.single 1 1) 2) h
  simp [generator, ofMatrix_apply, tubeWeight, turnField, hp, Real.pi_ne_zero] at h1
  exact hd h1

end GaugeAnalysis.WebsExamples

end
