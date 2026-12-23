/-
The degree of a sweep of a geometry in the gradings of the knot.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The degree of a sweep in the gradings of the knot

On a geometry of a surgery the lower circles and the cores are those of a diagram of the sphere,
so they span the surface.  In the knot complex of that diagram the Maslov grading is relative at
`w` and the Maslov grading less twice the Alexander grading at `z`, so a sweep changes the second
into the first by one number and twice the multiplicity.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_core_span`: the span.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen existsUnique_mult)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The cores and the lower circles span the surface.** -/
theorem exists_core_span (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (c : C(Circle, G.S)) : ∃ i j : Fin (G.t + 1) → ℤ, ∀ u : C(G.S, Circle),
      Circle.degree (u.comp c) =
        ∑ k, i k * Circle.degree (u.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨G.F.core k, G.F.isCurveFamily_core.continuous k⟩) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact PointedDiagram.IsDiagramOf.degree_eq_sum
    (G.frame.isDiagramOf_tripleW_core G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves
      0 0) c

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
