import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Models for tunnels at the great circle

The solid torus `x₂² + x₃² ≤ 1/2` is the closed tube around the great circle `x₂ = x₃ = 0`.
-/

open scoped ContDiff Topology

open Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot.SphereTunnel

/-- The unit 3-sphere. -/
@[reducible] def S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `ℝ⁴` has dimension `3 + 1`. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

end FurtherProofs.DInvariant.Knot.SphereTunnel

end
