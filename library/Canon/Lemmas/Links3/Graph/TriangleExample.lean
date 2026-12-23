/-
A small multigraph with a spanning tree, for tests.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Canon.Lemmas.Links3.Graph.TreeExchange

/-!
# A small multigraph

The graph has the vertices `0`, `1`, `2` and five edges: the sides `0`, `1`, `2` of a triangle, the
edge `3` parallel to the side `0`, and the loop `4`. The sides `0` and `1` form a spanning tree.

## Main definitions

* `Graph.Triangle.graph`: the multigraph.
* `Graph.Triangle.tree`: the spanning tree.
-/

namespace Graph.Triangle

/-- The ends of the five edges. -/
def ends : Fin 5 → Sym2 (Fin 3) := ![s(0, 1), s(1, 2), s(0, 2), s(0, 1), s(2, 2)]

/-- A triangle with one side doubled and a loop at one corner. -/
def graph : Graph (Fin 3) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ends e = s(x, y)
  isLink_symm e _ := ⟨fun _ _ h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    rcases Sym2.eq_iff.1 (h.symm.trans h') with h | h
    · exact .inl h.1
    · exact .inr h.1
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    generalize ends e = p
    induction p with | _ x y => exact ⟨x, y, rfl⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The side `2` runs from the corner `0` to the corner `2`. -/
theorem isLink_side : graph.IsLink 2 0 2 := rfl

/-- The loop sits at the corner `2`. -/
theorem isLink_loop : graph.IsLink 4 2 2 := rfl

/-- The spanning tree with two sides of the triangle. -/
def tree : Graph (Fin 3) (Fin 5) := graph.restrict {0, 1}

/-- The spanning subgraph with edges `S` joins the vertices that have one label, if each of its
edges joins vertices of one label and each vertex is the label or is joined to it by an edge. -/
theorem reachable_iff (S : List (Fin 5)) (c : Fin 3 → Fin 3)
    (hc : ∀ e ∈ S, ∀ x y, ends e = s(x, y) → c x = c y)
    (hr : ∀ x, x = c x ∨ ∃ e ∈ S, ends e = s(x, c x)) (x y : Fin 3) :
    (graph.restrict {e | e ∈ S}).Reachable x y ↔ c x = c y := by
  constructor
  · rintro ⟨-, h⟩
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨e, he, hl⟩ := h
      exact ih.trans (hc e he _ _ hl)
  · intro h
    have hr' : ∀ x, Relation.ReflTransGen (graph.restrict {e | e ∈ S}).Adj x (c x) := fun x => by
      rcases hr x with h | ⟨e, he, hl⟩
      · exact h ▸ .refl
      · exact .single ⟨e, he, hl⟩
    exact ⟨trivial, (h ▸ hr' x).trans (symm (hr' y))⟩

/-- Without the side `0` the tree has the components `0` and `1, 2`. -/
theorem reachable_deleteEdges_zero (x y : Fin 3) :
    (tree.deleteEdges {0}).Reachable x y ↔ (![0, 1, 1] : Fin 3 → Fin 3) x = ![0, 1, 1] y := by
  rw [tree, deleteEdges_restrict_singleton]
  convert reachable_iff [1] ![0, 1, 1] (by decide) (by decide) x y using 3
  ext e
  fin_cases e <;> simp

/-- Without the side `1` the tree has the components `0, 1` and `2`. -/
theorem reachable_deleteEdges_one (x y : Fin 3) :
    (tree.deleteEdges {1}).Reachable x y ↔ (![0, 0, 2] : Fin 3 → Fin 3) x = ![0, 0, 2] y := by
  rw [tree, deleteEdges_restrict_singleton]
  convert reachable_iff [0] ![0, 0, 2] (by decide) (by decide) x y using 3
  ext e
  fin_cases e <;> simp

/-- The tree joins all vertices. -/
theorem reachable_tree (x y : Fin 3) : tree.Reachable x y := by
  have h := (reachable_iff [0, 1] ![1, 1, 1] (by decide) (by decide) x y).2
    (by fin_cases x <;> fin_cases y <;> rfl)
  rw [tree]
  convert h using 3
  ext e
  simp

/-- The two sides form a spanning tree. -/
theorem isSpanningTree_tree : tree.IsSpanningTree graph := by
  refine ⟨⟨restrict_le, rfl⟩, ⟨⟨0, trivial⟩, fun x _ y _ => reachable_tree x y⟩, fun e he => ?_⟩
  rcases he.2 with rfl | rfl
  · exact ⟨0, 1, ⟨by simp, rfl⟩, fun h => absurd ((reachable_deleteEdges_zero 0 1).1 h) (by decide)⟩
  · exact ⟨1, 2, ⟨by simp, rfl⟩, fun h => absurd ((reachable_deleteEdges_one 1 2).1 h) (by decide)⟩

end Graph.Triangle
