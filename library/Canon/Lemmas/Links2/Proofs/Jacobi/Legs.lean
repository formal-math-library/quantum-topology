import Canon.Lemmas.Links2.Proofs.Jacobi.DiagramIso
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Presentation
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed

/-!
# The ends of a Jacobi diagram off its trivalent vertices

The proofs name the ends of a Jacobi diagram that are not at a trivalent vertex by
`Canon.FiniteType.JacobiDiagram.IsBoundary`. They are the legs of the official diagram: its vertices
on the skeleton and its coloured univalent vertices.

## Main statement

* `Published2.Links.JacobiDiagram.isBoundary_iff_mem_legs`
-/

namespace Published2.Links.JacobiDiagram

variable {X : TangleSkeleton} {C : Type*}

/-- An end of a diagram of the proofs is not at a trivalent vertex exactly when it is a leg of the
official diagram. -/
theorem isBoundary_iff_mem_legs (D : Canon.FiniteType.JacobiDiagram (skeleton X) C) (a : D.Ends) :
    D.IsBoundary a ↔ halfEdge D.numVertices D.numPoints D.colour a ∈ (toOfficial D).legs := by
  rw [_root_.JacobiDiagram.legs, Finset.mem_filter,
    and_iff_right (mem_ends_toOfficial.2 ⟨a, rfl⟩)]
  rcases a with a | a | a <;> rfl

end Published2.Links.JacobiDiagram
