/-
Diagrams of a one-handle next to the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.LevelDiagrams

/-!
# Diagrams of a one-handle

A one-handle attached next to a point of the surface adds to a pointed diagram two circles of a
torus which cross in two points.  Up to level diagrams the result depends on the region of the
point only.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.IsNearHandle`: the diagram of a one-handle.
-/

open Set Metric

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle RibbonDiagrams

/-- The diagram `D'` is level with the diagram of the connected sum of `D` and `S¹ × S²` at a point
of the region of a basepoint. -/
def IsNearHandle (D D' : PointedDiagram) : Prop :=
  ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) (m : Fin D.k),
    c.point 0 ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) ∧
      AreLevel (oneHandleDiagram D c hc hdis) D'

end FurtherProofs.InvolutiveCobordism
