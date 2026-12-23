/-
The orientation of a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation

/-!
# The orientation of a Riemann surface

* `StackVerlinde.Bridge.complexOrientation`: the orientation by the frames `(1, i)`.
-/

open scoped Manifold

noncomputable section

namespace StackVerlinde.Bridge

variable (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The orientation of a Riemann surface by the frames `(1, i)`. -/
def complexOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) S :=
  (FloerAnalysis.Diag.exists_complexPositive_orientation S).choose

end StackVerlinde.Bridge
