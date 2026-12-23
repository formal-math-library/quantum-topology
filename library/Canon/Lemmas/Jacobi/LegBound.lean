import Canon.Jacobi.Operations
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The number of legs of a connected diagram

A connected uni-trivalent graph with `v` trivalent vertices has at most `v + 2` legs: it has
`(3 v + l) / 2` edges and `v + l` vertices, and a connected graph has at least as many edges as
vertices, less one.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- Adjacency in a diagram is symmetric. -/
theorem adj_symm (G : Diagram V L) {a b : V ⊕ L} (h : G.Adj a b) : G.Adj b a := by
  obtain ⟨x, hx, hx'⟩ := h
  exact ⟨G.pair x, hx', by rw [G.pair_pair]; exact hx⟩

/-- The simple graph on the vertices and legs of a diagram in which two distinct ones are
adjacent when an edge of the diagram joins them: loops and multiple edges are forgotten. -/
def simpleGraph (G : Diagram V L) : SimpleGraph (V ⊕ L) where
  Adj a b := a ≠ b ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Linked vertices or legs of a diagram are joined by a walk in its simple graph. -/
theorem simpleGraph_reachable (G : Diagram V L) {a b : V ⊕ L} (h : G.Linked a b) :
    G.simpleGraph.Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail c d _ hadj ih =>
    by_cases hcd : c = d
    · exact hcd ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G := G.simpleGraph) ⟨hcd, hadj⟩)

/-- The simple graph of a connected diagram is connected. -/
theorem simpleGraph_connected (G : Diagram V L) (h : G.Connected) : G.simpleGraph.Connected :=
  haveI := h.1
  ⟨fun a b => G.simpleGraph_reachable (h.2 a b)⟩

variable [Fintype V] [Fintype L]

open Classical in
/-- In the simple graph of a diagram a trivalent vertex has at most three neighbours. -/
theorem simpleGraph_degree_inl_le (G : Diagram V L) (v : V) :
    G.simpleGraph.degree (Sum.inl v) ≤ 3 := by
  have hsub : G.simpleGraph.neighborFinset (Sum.inl v) ⊆
      (Finset.univ : Finset (Fin 3)).image fun i => vertexOf (G.pair (Sum.inl (v, i))) := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨x, hx, hx'⟩ := hb.2
    rcases x with ⟨w, i⟩ | l
    · obtain rfl : w = v := Sum.inl_injective hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hx'⟩
    · exact absurd hx (by simp [vertexOf])
  calc G.simpleGraph.degree (Sum.inl v) ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
    _ = 3 := by simp

open Classical in
/-- In the simple graph of a diagram a leg has at most one neighbour. -/
theorem simpleGraph_degree_inr_le (G : Diagram V L) (l : L) :
    G.simpleGraph.degree (Sum.inr l) ≤ 1 := by
  have hsub : G.simpleGraph.neighborFinset (Sum.inr l) ⊆ {vertexOf (G.pair (Sum.inr l))} := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨x, hx, hx'⟩ := hb.2
    rcases x with ⟨w, i⟩ | m
    · exact absurd hx (by simp [vertexOf])
    · obtain rfl : m = l := Sum.inr_injective hx
      exact Finset.mem_singleton.mpr hx'.symm
  calc G.simpleGraph.degree (Sum.inr l) ≤ _ := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

/-- A connected diagram with `v` trivalent vertices has at most `v + 2` legs. -/
theorem card_legs_le_of_connected (G : Diagram V L) (h : G.Connected) :
    Fintype.card L ≤ Fintype.card V + 2 := by
  classical
  have h1 := (G.simpleGraph_connected h).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Fintype.card_sum] at h1
  have h2 := G.simpleGraph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  have h3 : ∑ v : V, G.simpleGraph.degree (Sum.inl v) ≤ 3 * Fintype.card V := by
    calc ∑ v : V, G.simpleGraph.degree (Sum.inl v) ≤ ∑ _v : V, 3 :=
          Finset.sum_le_sum fun v _ => G.simpleGraph_degree_inl_le v
      _ = 3 * Fintype.card V := by simp [mul_comm]
  have h4 : ∑ l : L, G.simpleGraph.degree (Sum.inr l) ≤ Fintype.card L := by
    calc ∑ l : L, G.simpleGraph.degree (Sum.inr l) ≤ ∑ _l : L, 1 :=
          Finset.sum_le_sum fun l _ => G.simpleGraph_degree_inr_le l
      _ = Fintype.card L := by simp
  omega

end Diagram

end Jacobi
