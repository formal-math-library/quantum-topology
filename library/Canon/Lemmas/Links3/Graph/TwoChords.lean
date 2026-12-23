/-
Two disjoint edges on four vertices, for tests.
-/
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Two disjoint edges on four vertices

On a circle with the points `0`, `1`, `2`, `3` in this order the two edges are crossing chords.

## Main definition

* `Graph.twoChords`: the graph.
-/

namespace Graph

/-- The first ends of the two edges. -/
def twoChordsStart : Fin 2 → Fin 4 := ![0, 1]

/-- The second ends of the two edges. -/
def twoChordsEnd : Fin 2 → Fin 4 := ![2, 3]

/-- The graph with the vertices `0`, `1`, `2`, `3`, an edge from `0` to `2` and an edge from `1` to
`3`. -/
def twoChords : Graph (Fin 4) (Fin 2) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(twoChordsStart e, twoChordsEnd e)
  isLink_symm _ _ := ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases Sym2.eq_iff.1 (h.trans h'.symm) with h | h
    exacts [.inl h.1, .inr h.1]
  edge_mem_iff_exists_isLink e := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

end Graph
