/-
Two balls next to each other in a chart of a three-manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Mirror images of balls in a chart

A one-handle is attached along two balls in a chart which are mirror images of each other, so that
the surface in the middle of the chart runs over the handle.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.mirrorBalls`: the two balls.
-/

namespace FurtherProofs.InvolutiveCobordism

/-- Two balls of radius `ρ` in a chart, about the points at distance `d` of the centre on the second
axis, mirror images of each other. -/
noncomputable def mirrorBalls {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (d ρ : ℝ) (j : Bool)
    (y : EuclideanSpace ℝ (Fin 3)) : M :=
  e.symm !₂[ρ * y 0, bif j then d + ρ * y 1 else -(d + ρ * y 1), ρ * y 2]

end FurtherProofs.InvolutiveCobordism
