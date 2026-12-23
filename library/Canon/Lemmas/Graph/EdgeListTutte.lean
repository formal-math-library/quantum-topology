import Canon.Graph.Tutte
import Canon.Lemmas.Graph.EdgeListComponents
import Canon.Lemmas.Graph.RankValues
import Canon.Lemmas.Graph.TutteSum

/-!
# Rank, nullity and Tutte polynomial of a multigraph given by an edge list

For the multigraph `Graph.Code.toGraph es` on `n` vertices, the rank and the nullity of a finite set
`A` of edges are expressed through the number `Graph.edgeListComponents es A` of labels left after
merging along the edges of `A`, and the Tutte polynomial becomes a sum over the multiset of the
pairs (number of components, number of edges) of all sets of edges. For a concrete list this
multiset is found by `decide`, which gives the Tutte polynomial of the graph.
-/

namespace Graph

open MvPolynomial

/-- The rank of a set of edges of the multigraph of an edge list on `n` vertices is `n` minus the
number of labels left after merging along these edges. -/
theorem rank_toGraph {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    (Code.toGraph es).rank (A : Set (Fin es.length)) = n - edgeListComponents es A := by
  simp only [rank_eq_sub_numComponents, numComponents_eq_natCard]
  rw [natCard_connectedComponent_restrict_toGraph]
  show (Set.univ : Set (Fin n)).ncard - _ = _
  rw [Set.ncard_univ, Nat.card_fin]

/-- The nullity of a set of edges of the multigraph of an edge list on `n` vertices. -/
theorem nullity_toGraph {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    (Code.toGraph es).nullity (A : Set (Fin es.length)) =
      A.card - (n - edgeListComponents es A) := by
  unfold nullity
  rw [rank_toGraph]
  show ((Set.univ : Set (Fin es.length)) ∩ A).ncard - _ = _
  rw [Set.univ_inter, Set.ncard_coe_finset]

/-- The Tutte polynomial of the multigraph of an edge list on `n` vertices as a sum over all sets
of positions of the list, with the components counted by merging labels. -/
theorem tuttePolynomial_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).tuttePolynomialB = ∑ A : Finset (Fin es.length),
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
          ((n - edgeListComponents es Finset.univ) - (n - edgeListComponents es A)) *
        (X 1 - 1) ^ (A.card - (n - edgeListComponents es A)) := by
  rw [tuttePolynomial_eq_sum_univ (Code.toGraph es) Set.finite_univ rfl]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.coe_univ, rank_toGraph, rank_toGraph, nullity_toGraph]

/-- The Tutte polynomial of the multigraph of an edge list, as a sum over the multiset of the
pairs (number of components, number of edges) of all sets of positions. -/
theorem tuttePolynomial_toGraph_eq_multiset_sum {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).tuttePolynomialB =
      (((Finset.univ : Finset (Finset (Fin es.length))).val.map
          fun A => (edgeListComponents es A, A.card)).map fun p : ℕ × ℕ =>
        (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^
            ((n - edgeListComponents es Finset.univ) - (n - p.1)) *
          (X 1 - 1) ^ (p.2 - (n - p.1))).sum := by
  rw [tuttePolynomial_toGraph, Multiset.map_map]
  rfl

/-- The triangle has Tutte polynomial `x ^ 2 + x + y`. -/
theorem tuttePolynomial_toGraph_triangle :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomialB = X 0 ^ 2 + X 0 + X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ :
        Finset (Finset (Fin [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)].length))).val.map
        (fun A => (edgeListComponents (n := 3) [(0, 1), (1, 2), (2, 0)] A, A.card)) =
      Multiset.replicate 1 (3, 0) + Multiset.replicate 3 (2, 1) + Multiset.replicate 3 (1, 2) +
        Multiset.replicate 1 (1, 3) from by decide,
    show edgeListComponents (n := 3) [(0, 1), (1, 2), (2, 0)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- The complete graph on four vertices with one edge removed (a square with one diagonal) has
Tutte polynomial `x ^ 3 + 2 x ^ 2 + x + 2 x y + y + y ^ 2`. -/
theorem tuttePolynomial_toGraph_square_diagonal :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomialB =
      X 0 ^ 3 + 2 * X 0 ^ 2 + X 0 + 2 * X 0 * X 1 + X 1 + X 1 ^ 2 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin
          [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (3, 0), (0, 2)].length))).val.map
        (fun A => (edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] A,
          A.card)) =
      Multiset.replicate 1 (4, 0) + Multiset.replicate 5 (3, 1) + Multiset.replicate 10 (2, 2) +
        Multiset.replicate 2 (2, 3) + Multiset.replicate 8 (1, 3) + Multiset.replicate 5 (1, 4) +
        Multiset.replicate 1 (1, 5) from by decide,
    show edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] Finset.univ = 1
      from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- A path with two edges has Tutte polynomial `x ^ 2`. -/
theorem tuttePolynomial_toGraph_path :
    (Code.toGraph (n := 3) [(0, 1), (1, 2)]).tuttePolynomialB = X 0 ^ 2 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 3), (1 : Fin 3)), (1, 2)].length))).val.map
        (fun A => (edgeListComponents (n := 3) [(0, 1), (1, 2)] A, A.card)) =
      Multiset.replicate 1 (3, 0) + Multiset.replicate 2 (2, 1) + Multiset.replicate 1 (1, 2)
      from by decide,
    show edgeListComponents (n := 3) [(0, 1), (1, 2)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- A bridge with a loop at one of its ends has Tutte polynomial `x y`. -/
theorem tuttePolynomial_toGraph_bridge_loop :
    (Code.toGraph (n := 2) [(0, 1), (1, 1)]).tuttePolynomialB = X 0 * X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 2), (1 : Fin 2)), (1, 1)].length))).val.map
        (fun A => (edgeListComponents (n := 2) [(0, 1), (1, 1)] A, A.card)) =
      Multiset.replicate 1 (2, 0) + Multiset.replicate 1 (2, 1) + Multiset.replicate 1 (1, 1) +
        Multiset.replicate 1 (1, 2) from by decide,
    show edgeListComponents (n := 2) [(0, 1), (1, 1)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- Two disjoint edges on four vertices have Tutte polynomial `x ^ 2`. -/
theorem tuttePolynomial_toGraph_two_disjoint_edges :
    (Code.toGraph (n := 4) [(0, 1), (2, 3)]).tuttePolynomialB = X 0 ^ 2 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 4), (1 : Fin 4)), (2, 3)].length))).val.map
        (fun A => (edgeListComponents (n := 4) [(0, 1), (2, 3)] A, A.card)) =
      Multiset.replicate 1 (4, 0) + Multiset.replicate 2 (3, 1) + Multiset.replicate 1 (2, 2)
      from by decide,
    show edgeListComponents (n := 4) [(0, 1), (2, 3)] Finset.univ = 2 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- The square (a cycle with four edges) has Tutte polynomial `x ^ 3 + x ^ 2 + x + y`. -/
theorem tuttePolynomial_toGraph_square :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)]).tuttePolynomialB =
      X 0 ^ 3 + X 0 ^ 2 + X 0 + X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin
          [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3), (3, 0)].length))).val.map
        (fun A => (edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)] A, A.card)) =
      Multiset.replicate 1 (4, 0) + Multiset.replicate 4 (3, 1) + Multiset.replicate 6 (2, 2) +
        Multiset.replicate 4 (1, 3) + Multiset.replicate 1 (1, 4) from by decide,
    show edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0)] Finset.univ = 1
      from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- Three parallel edges, given by an edge list, have Tutte polynomial `x + y + y ^ 2`: the
polynomial of the triangle with the two variables exchanged. -/
theorem tuttePolynomial_toGraph_three_parallel :
    (Code.toGraph (n := 2) [(0, 1), (0, 1), (0, 1)]).tuttePolynomialB = X 0 + X 1 + X 1 ^ 2 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin
          [((0 : Fin 2), (1 : Fin 2)), (0, 1), (0, 1)].length))).val.map
        (fun A => (edgeListComponents (n := 2) [(0, 1), (0, 1), (0, 1)] A, A.card)) =
      Multiset.replicate 1 (2, 0) + Multiset.replicate 3 (1, 1) + Multiset.replicate 3 (1, 2) +
        Multiset.replicate 1 (1, 3) from by decide,
    show edgeListComponents (n := 2) [(0, 1), (0, 1), (0, 1)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- Two pairs of parallel edges meeting in one vertex have Tutte polynomial `(x + y) ^ 2`. -/
theorem tuttePolynomial_toGraph_two_digons :
    (Code.toGraph (n := 3) [(0, 1), (0, 1), (0, 2), (0, 2)]).tuttePolynomialB = (X 0 + X 1) ^ 2 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin
          [((0 : Fin 3), (1 : Fin 3)), (0, 1), (0, 2), (0, 2)].length))).val.map
        (fun A => (edgeListComponents (n := 3) [(0, 1), (0, 1), (0, 2), (0, 2)] A, A.card)) =
      Multiset.replicate 1 (3, 0) + Multiset.replicate 4 (2, 1) + Multiset.replicate 2 (2, 2) +
        Multiset.replicate 4 (1, 2) + Multiset.replicate 4 (1, 3) + Multiset.replicate 1 (1, 4)
      from by decide,
    show edgeListComponents (n := 3) [(0, 1), (0, 1), (0, 2), (0, 2)] Finset.univ = 1
      from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- Two parallel edges, given by an edge list, have Tutte polynomial `x + y`. -/
theorem tuttePolynomial_toGraph_two_parallel :
    (Code.toGraph (n := 2) [(0, 1), (0, 1)]).tuttePolynomialB = X 0 + X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 2), (1 : Fin 2)), (0, 1)].length))).val.map
        (fun A => (edgeListComponents (n := 2) [(0, 1), (0, 1)] A, A.card)) =
      Multiset.replicate 1 (2, 0) + Multiset.replicate 2 (1, 1) + Multiset.replicate 1 (1, 2)
      from by decide,
    show edgeListComponents (n := 2) [(0, 1), (0, 1)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

end Graph
