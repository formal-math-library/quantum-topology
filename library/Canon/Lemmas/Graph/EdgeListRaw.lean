import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# The typed form of an edge list

A multigraph on the vertices `0, …, n - 1` given by a list of pairs of vertices is handed to the
functions of the typed layer of polynomial time as the number `n` in unary and the list of the
pairs of the numbers of the ends (`Graph.rawEdgeList`). The order of the list and of the two
ends of a pair is kept; loops and repeated pairs are allowed.
-/

namespace Graph

/-- The typed form of a multigraph on `n` vertices given by a list of pairs of vertices: the
number of the vertices in unary, and the pairs of the numbers of the ends. -/
def rawEdgeList {n : ℕ} (es : List (Fin n × Fin n)) : List Unit × List (ℕ × ℕ) :=
  (List.replicate n (), es.map fun p => ((p.1 : ℕ), (p.2 : ℕ)))

end Graph
