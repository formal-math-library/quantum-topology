import Canon.Lemmas.Links2.Proofs.Jacobi.Connected
import Canon.Published2.JacobiDiagram.Degree

/-!
# The degree and the closed components of a numbered Jacobi diagram

The degree of a Jacobi diagram and the condition that it has no closed component concern only the
graph that is left after removing the skeleton. For numbered diagrams both are the official notions
for this graph.
-/

open Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type}

/-- **Degrees of Jacobi diagrams agree**: the official degree of the graph of a numbered diagram is
the degree of the diagram. -/
theorem degree_graph (D : JacobiDiagram X C) :
    Published2.JacobiDiagram.degree (graph D) = D.degree := by
  simp [Published2.JacobiDiagram.degree, Canon.FiniteType.JacobiDiagram.degree, add_assoc]

/-- **Diagrams without closed components agree**: every component of a numbered diagram has a vertex
on the skeleton or a leg exactly if the official graph of the diagram has no closed component. -/
theorem hasNoClosedComponent_iff_graph (D : JacobiDiagram X C) :
    D.HasNoClosedComponent ↔ Published2.JacobiDiagram.HasNoClosedComponent (graph D) :=
  forall_congr' fun w => exists_congr fun b => reach_iff_linked D (vertexEnd w 0) (.inr b)

end Published2.Links.Jacobi
