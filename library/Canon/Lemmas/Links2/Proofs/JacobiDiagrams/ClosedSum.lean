/-
The union of a graph with a closed graph and their connected sum in the two forms.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Sum
import Canon.Published2.JacobiDiagram.DisjointUnion

/-!
# Unions and connected sums with closed graphs

A graph with named legs is a `Jacobi.Diagram`, and also a `Canon.FiniteType.LeggedGraph`.  The union
and the connected sum of such a graph with a graph without legs, `LeggedGraph.addClosed` and
`LeggedGraph.connectSum`, are the disjoint union and the connected sum of the two graphs, for which
both may have legs.

## Main statements

* `Published2.Links.JacobiDiagrams.toLegged_disjointUnion`: the disjoint union.
* `Published2.Links.JacobiDiagrams.toLegged_connSum`: the connected sum.
-/

namespace Published2.Links.JacobiDiagrams

open Canon.FiniteType (LeggedGraph)
open Jacobi (Diagram HalfEdge)
open Published2.JacobiDiagram (disjointUnion)

variable {V W L : Type} (D : Diagram V L) (E : Diagram W Empty)

/-- The disjoint union of a graph with a graph without legs; its legs are those of the first
graph. -/
theorem toLegged_disjointUnion :
    ((disjointUnion D E).relabelLegs (Equiv.sumEmpty L Empty)).toLegged =
      D.toLegged.addClosed E.toLegged := by
  rw [Diagram.toLegged_relabelLegs, disjointUnion, Diagram.toLegged_sum, LeggedGraph.addClosed]

/-- The connected sum of a graph with a graph without legs that joins the half-edge `x` of the first
graph to the half-edge `y` of the second, and their partners to each other. -/
theorem toLegged_connSum [DecidableEq V] [DecidableEq W] [DecidableEq L] (x : HalfEdge V L)
    (y : W × Fin 3) :
    ((D.connSum E (D.pair x) (.inl y)).relabelLegs (Equiv.sumEmpty L Empty)).toLegged =
      D.toLegged.connectSum x E.toLegged y := by
  have hl : ∀ z : HalfEdge V L, Diagram.legEquiv (V ⊕ W) (Equiv.sumEmpty L Empty)
      (Diagram.sumEquiv V W L Empty (.inl z)) = LeggedGraph.leftEnd z := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [Diagram.connSum, Diagram.relabelLegs, Diagram.map_conj_swap, Diagram.toLegged_map, hl]
  exact congrArg (LeggedGraph.map _) (toLegged_disjointUnion D E)

end Published2.Links.JacobiDiagrams
