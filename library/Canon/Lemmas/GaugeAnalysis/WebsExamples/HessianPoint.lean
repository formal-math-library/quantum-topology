/-
The derivative of a gradient depends on the connection at which it is taken.
-/
import Canon.Lemmas.GaugeAnalysis.WebsExamples.WindingDerivative

/-!
# The derivative of the gradient along the winding

The gradient of the cylinder function of the linking torus at the winding `c` is a fixed form
times `sin (π c) / 2`, so its derivative in the direction of the winding is that form times
`π cos (π c) / 2`: at winding one it is the negative of the one at the product connection.

## Main results

* `GaugeAnalysis.WebsExamples.gradientDeriv_winding`: the derivative at the winding `c`.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Topology
open InstantonWeb InstantonWeb.FlatModel CylinderExamples GradientExamples
open FarTopology.Excision.CircleModel

/-- **The derivative of the gradient is taken at the given connection.** -/
theorem gradientDeriv_winding (c : ℝ) (x : Coord 3) (μ : Fin 3) :
    Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
        (windingConnection c) (windingConnection 1) () x μ =
      (Real.pi * Real.cos (Real.pi * c) / 2 * tubeWeight x * turnField x μ) • generator := by
  have e : (fun s : ℝ => Perturbation.gradient [(1, linkingDatum)] (scaledMetric 1 one_ne_zero)
      twistedLift (windingConnection c + s • windingConnection 1) () x μ) =
      fun s => (Real.sin (Real.pi * (c + s)) / 2 * tubeWeight x * turnField x μ) • generator := by
    funext s
    rw [windingConnection_add_smul,
      gradient_linkingDatum _ one_pos (scaledMetric 1 one_ne_zero) fun _ _ => rfl]
    simp [torusGradient]
  have h : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * (c + s)))
      (Real.pi * Real.cos (Real.pi * c)) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_add c).const_mul Real.pi).sin
  show deriv _ 0 = _
  rw [e]
  exact ((((h.div_const 2).mul_const _).mul_const _).smul_const generator).deriv

end GaugeAnalysis.WebsExamples

end
