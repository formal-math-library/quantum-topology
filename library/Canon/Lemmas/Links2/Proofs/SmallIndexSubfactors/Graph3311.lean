/-
The graph `3311`, as a matrix of edges and as a pointed graph.
-/
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJSquare
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The graph `3311`

The graph `3311` has six vertices at even distance from its base vertex and three at odd distance.
`SmallIndexSubfactors.ghjAdj` is the matrix that says which vertices of the two kinds are joined;
`PointedGraph.ghj3311` is the official pointed graph.

## Main definition

* `Published2.Links.SmallIndexSubfactors.ghjVertex`: the vertices of the two kinds are the vertices
  of the official graph.

## Main result

* `Published2.Links.SmallIndexSubfactors.ghj3311_adj_ghjVertex`: the matrix is the one of the
  official graph.
-/

namespace Published2.Links.SmallIndexSubfactors

open _root_.SmallIndexSubfactors

/-- The vertex of the official graph that a row or a column of the matrix stands for. -/
def ghjVertex : Fin 6 ⊕ Fin 3 ≃ Fin 9 where
  toFun := Sum.elim ![0, 2, 4, 7, 8, 6] ![1, 3, 5]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 5, .inl 3, .inl 4]
  left_inv := by decide
  right_inv := by decide

/-- **The graph `3311`.**  The matrix `SmallIndexSubfactors.ghjAdj` is the matrix of edges of the
official graph `PointedGraph.ghj3311` between its vertices at even and at odd distance from the base
vertex: row `x` and column `y` stand for vertices that are joined by one edge or by none as the
entry says, no edge joins two rows or two columns, and row `0` is the base vertex. -/
theorem ghj3311_adj_ghjVertex :
    PointedGraph.ghj3311.base = ghjVertex (.inl 0) ∧
      (∀ x y, PointedGraph.ghj3311.adj (ghjVertex (.inl x)) (ghjVertex (.inr y)) =
        (ghjAdj x y).toNat) ∧
      (∀ x x', PointedGraph.ghj3311.adj (ghjVertex (.inl x)) (ghjVertex (.inl x')) = 0) ∧
      ∀ y y', PointedGraph.ghj3311.adj (ghjVertex (.inr y)) (ghjVertex (.inr y')) = 0 := by
  decide

end Published2.Links.SmallIndexSubfactors
