import Canon.Lemmas.Links3.Proofs.Diagram.TaitGraph
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard

/-!
# The faces of a planar code are the regions of the diagram

`Canon.UnorientedDiagram.faceSetoid` divides the slots of a code into the faces on which they lie.
For a planar code the classes are the regions of the link diagram that the code gives.

## Main results

* `Published3.Links.faceSetoid_iff_regionAt_eq`: two slots lie on one face exactly when the corners
  with these names lie in one region.
* `Published3.Links.facesEquivRegion`: the faces are in bijection with the regions.
-/

namespace Published3.Links

open Diagram LinkDiagram

variable {D : Canon.UnorientedDiagram} (h : D.IsPlanar)

/-- Two slots of a planar code lie on one face exactly when the corners with these names lie in one
region of the diagram. -/
theorem faceSetoid_iff_regionAt_eq (x y : Fin D.numCrossings × Fin 4) :
    D.faceSetoid x y ↔
      regionAt (PD.ofUnoriented D h) x = regionAt (PD.ofUnoriented D h) y :=
  (Canon.mem_closureUnder_iff (PD.ofUnoriented D h).nextCorner.injective
    Function.injective_id).symm.trans (TaitGraph.mem_face_iff h x y)

/-- The faces of a planar code and the two sides of each circle without crossings are the regions of
the diagram: the face of a slot is the region of the corner with this name. -/
def facesEquivRegion :
    Quotient D.faceSetoid ⊕ Fin D.numFreeCircles × Bool ≃ Region (PD.ofUnoriented D h) :=
  .sumCongr (Quotient.congr (.refl _) fun x y =>
    (faceSetoid_iff_regionAt_eq h x y).trans regionAt_eq_iff) (.refl _)

/-- The face of a slot goes to the region of its corner. -/
theorem facesEquivRegion_mk (x : Fin D.numCrossings × Fin 4) :
    facesEquivRegion h (.inl (Quotient.mk _ x)) = regionAt (PD.ofUnoriented D h) x :=
  rfl

end Published3.Links
