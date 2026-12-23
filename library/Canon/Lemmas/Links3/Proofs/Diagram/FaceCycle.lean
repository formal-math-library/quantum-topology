import Canon.Lemmas.Links3.Proofs.Knot.CodeBoundary
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Cut
import Canon.Published3.CombinatorialMap.ChainComplex

/-!
# The boundary of a face of a diagram code

The cycle modulo two around a face of the code of an unoriented link diagram, whose value at a slot
counts the sides of the edge on which the face lies, is the official boundary of the face in the
combinatorial map of the code.

## Main result

* `Published3.Links.faceCycle_eq_faceBoundary`: the two chains of edges agree.
-/

open Canon.UnorientedDiagram (faceAt_edge)

namespace Published3.Links

open scoped Classical in
/-- **The boundaries of faces agree**: the cycle `Canon.UnorientedDiagram.FlypeCut.faceCycle` of a
face `A` of a code is the value at `A` of the official boundary map
`Published3.CombinatorialMap.faceBoundary` with coefficients modulo two. -/
theorem faceCycle_eq_faceBoundary (D : Canon.UnorientedDiagram) (A : Quotient D.faceSetoid)
    (z : Fin D.numCrossings × Fin 4) :
    Canon.UnorientedDiagram.FlypeCut.faceCycle A z =
      (CombinatorialMap.faceBoundary (ZMod 2) (codeMap D) (Pi.single A 1)).1 z := by
  have h : (CombinatorialMap.faceBoundary (ZMod 2) (codeMap D) (Pi.single A 1)).1 z =
      Pi.single (M := fun _ => ZMod 2) A 1 (D.faceAt (D.edge z)) -
        Pi.single (M := fun _ => ZMod 2) A 1 (D.faceAt (D.edge (D.edge z))) := rfl
  rw [h, D.edge_edge, faceAt_edge, CharTwo.sub_eq_add, Pi.single_apply, Pi.single_apply, add_comm]
  rfl

end Published3.Links
