import Canon.Graph.Rank
import Canon.Lemmas.Graph.Components

/-!
# Rank and nullity in the multigraphs with at most two vertices

The rank and the nullity of every set of edges of an edgeless graph, of one vertex with loops
(`Graph.bouquet`) and of two vertices joined by parallel edges (`Graph.banana`); the empty set of
edges of any graph has rank and nullity zero. These are the values from which the Tutte polynomials
of these graphs are computed.
-/

namespace Graph

variable {α β : Type*}

/-- The number of connected components, counted on Mathlib's simple graph of the multigraph. -/
theorem numComponents_eq_natCard (G : Graph α β) :
    G.numComponentsB = Nat.card G.toSimpleGraph.ConnectedComponent :=
  G.natCard_quotient_isLink

/-- The rank of a set `A` of edges through the number of components of the restriction of the
graph to `A`. -/
theorem rank_eq_sub_numComponents (G : Graph α β) (A : Set β) :
    G.rank A = V(G).ncard - (G.restrict A).numComponentsB :=
  rfl

/-- The empty set of edges has rank zero: without edges every vertex is a component. -/
theorem rank_empty_eq_zero (G : Graph α β) : G.rank ∅ = 0 := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_of_forall_loop, Nat.card_coe_set_eq]
  · exact Nat.sub_self _
  · rintro e x y ⟨he, -⟩
    exact he.elim

/-- The empty set of edges has nullity zero. -/
theorem nullity_empty_eq_zero (G : Graph α β) : G.nullity ∅ = 0 := by
  simp [nullity]

/-- In an edgeless graph every set of edges has rank zero. -/
theorem rank_noEdge_eq_zero (V : Set α) (A : Set β) : (noEdge V β).rank A = 0 := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_of_forall_loop, Nat.card_coe_set_eq]
  · exact Nat.sub_self _
  · rintro e x y ⟨-, h⟩
    exact h.elim

/-- In an edgeless graph every set of edges has nullity zero. -/
theorem nullity_noEdge_eq_zero (V : Set α) (A : Set β) : (noEdge V β).nullity A = 0 := by
  simp [nullity]

/-- In a graph with one vertex every set of edges has rank zero. -/
theorem rank_bouquet_eq_zero (v : α) (S A : Set β) : (bouquet v S).rank A = 0 := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_restrict_bouquet]
  simp

/-- In a graph with one vertex the nullity of a set of edges is the number of loops in it. -/
theorem nullity_bouquet_eq_ncard (v : α) (S A : Set β) :
    (bouquet v S).nullity A = (S ∩ A).ncard := by
  simp [nullity, rank_bouquet_eq_zero]

/-- Two distinct vertices joined by parallel edges: a set containing one of the edges has rank
one. -/
theorem rank_banana_eq_one {u v : α} (huv : u ≠ v) {S A : Set β} (h : (S ∩ A).Nonempty) :
    (banana u v S).rank A = 1 := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_restrict_banana_of_nonempty u v h]
  simp [Set.ncard_pair huv]

/-- Two distinct vertices joined by parallel edges: the nullity of a set containing one of the
edges is one less than the number of the edges in it. -/
theorem nullity_banana_eq_ncard_sub_one {u v : α} (huv : u ≠ v) {S A : Set β}
    (h : (S ∩ A).Nonempty) : (banana u v S).nullity A = (S ∩ A).ncard - 1 := by
  simp [nullity, rank_banana_eq_one huv h]

end Graph
