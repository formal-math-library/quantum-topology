/-
The empty uni-trivalent graph of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.LeggedGraph
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union
import Canon.Published2.JacobiDiagram.DisjointUnion

/-!
# The empty uni-trivalent graph

The graph without vertices and without legs that the proofs use is the official one, under the
bijection between the two notions of a uni-trivalent graph.

## Main statements

* `Published2.Links.EmptyGraph.equiv_emptyLegged`: the two empty graphs agree.
-/

namespace Published2.Links.EmptyGraph

open Canon.FiniteType

/-- The empty graph of the proofs is the official empty diagram. -/
theorem equiv_emptyLegged :
    LeggedGraph.equiv LeggedGraph.emptyLegged = Published2.JacobiDiagram.empty := by
  ext x
  rcases x with ⟨v, _⟩ | l
  · exact v.elim
  · exact l.elim

end Published2.Links.EmptyGraph
