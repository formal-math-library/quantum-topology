/-
Images of diagrams under isomorphisms of marked surfaces: the notion of the proofs and the official
one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveDiagram
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Pushforward
import Canon.Published2.MarkedSurface.MulticurveMap

/-!
# Images of diagrams

An isomorphism of marked surfaces carries the curve diagrams of the proofs
(`Canon.MarkedSurface.CurveDiagram.map`) and the official transverse multicurves
(`Published2.TransverseMulticurve.map`) to those of the other surface.  The official multicurve of
the image of a diagram is the image of its official multicurve.

## Main result

* `Published2.Links.MarkedSurface.toTransverseMulticurve_map`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram)

variable {S T : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **Images of diagrams.**  For every isomorphism of marked surfaces and every diagram, the
official multicurve of the image of the diagram is the official image of its multicurve. -/
theorem toTransverseMulticurve_map (e : S.Iso T) (D : CurveDiagram S) :
    toTransverseMulticurve (D.map e) =
      (toTransverseMulticurve D).map e.toDiffeomorph e.image_marked := by
  have h : toMarkedCurve (D.map e) =
      TransverseMulticurve.mapCurve e.toDiffeomorph e.image_marked ∘ toMarkedCurve D := by
    refine funext fun i => Subtype.ext (Prod.ext rfl (funext fun t => ?_))
    show officialCurve (D.isArc i) (e.toDiffeomorph ∘ D.curve i) t =
      e.toDiffeomorph (officialCurve (D.isArc i) (D.curve i) t)
    unfold officialCurve
    cases D.isArc i <;> rfl
  simp only [toTransverseMulticurve, TransverseMulticurve.map, h, Multiset.map_map]
  rfl

end Published2.Links.MarkedSurface
