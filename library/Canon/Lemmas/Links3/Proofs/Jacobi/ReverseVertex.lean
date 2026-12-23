import Canon.Jacobi.KnotIntegral
import Canon.Lemmas.Links3.Proofs.Jacobi.Listed

/-!
# Reversing a cyclic order

The proofs about finite type invariants reverse the cyclic order at an internal vertex of a Jacobi
diagram with `Canon.FiniteType.JacobiDiagram.flipVertex`. On the uni-trivalent graph of the diagram
this is the official reversal of the orientation of a trivalent vertex.
-/

namespace Published3.Links.Jacobi

/-- The graph of a diagram with the cyclic order at one internal vertex reversed is its graph with
the orientation of that vertex reversed. -/
theorem graph_flipVertex {X : Canon.FiniteType.Skeleton} {C : Type}
    (D : Canon.FiniteType.JacobiDiagram X C) (w : Fin D.numVertices) :
    graph (D.flipVertex w) = (graph D).reverseVertex w :=
  Jacobi.Diagram.ext fun _ => rfl

end Published3.Links.Jacobi
