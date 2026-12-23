import Canon.Lemmas.Graph.EdgeListTutte

/-!
# Tutte polynomials of the smallest multigraphs given by edge lists

The Tutte polynomial of the multigraph of an edge list without edges, of a single bridge, of a
single loop, of a loop followed by a bridge and of the triangle whose edges are written with the
smaller end first, each found from the sum over the sets of positions of the list.
-/

namespace Graph

open MvPolynomial

/-- The multigraph with `n` vertices and no edge has Tutte polynomial `1`. -/
theorem tuttePolynomial_toGraph_nil (n : ℕ) :
    (Code.toGraph (n := n) []).tuttePolynomialB = 1 := by
  rw [tuttePolynomial_toGraph]
  have : IsEmpty (Fin ([] : List (Fin n × Fin n)).length) := Fin.isEmpty
  rw [Fintype.sum_eq_single (∅ : Finset (Fin ([] : List (Fin n × Fin n)).length))
    (fun A hA => absurd (Finset.eq_empty_of_isEmpty A) hA)]
  simp

/-- One edge between two vertices, a bridge, has Tutte polynomial `x`. -/
theorem tuttePolynomial_toGraph_bridge :
    (Code.toGraph (n := 2) [(0, 1)]).tuttePolynomialB = X 0 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 2), (1 : Fin 2))].length))).val.map
        (fun A => (edgeListComponents (n := 2) [(0, 1)] A, A.card)) =
      Multiset.replicate 1 (2, 0) + Multiset.replicate 1 (1, 1) from by decide,
    show edgeListComponents (n := 2) [(0, 1)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num

/-- One loop at a single vertex has Tutte polynomial `y`. -/
theorem tuttePolynomial_toGraph_loop :
    (Code.toGraph (n := 1) [(0, 0)]).tuttePolynomialB = X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((0 : Fin 1), (0 : Fin 1))].length))).val.map
        (fun A => (edgeListComponents (n := 1) [(0, 0)] A, A.card)) =
      Multiset.replicate 1 (1, 0) + Multiset.replicate 1 (1, 1) from by decide,
    show edgeListComponents (n := 1) [(0, 0)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num

/-- A loop listed before a bridge has Tutte polynomial `x * y`, as when the bridge is listed
first. -/
theorem tuttePolynomial_toGraph_loop_bridge :
    (Code.toGraph (n := 2) [(1, 1), (0, 1)]).tuttePolynomialB = X 0 * X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ : Finset (Finset (Fin [((1 : Fin 2), (1 : Fin 2)), (0, 1)].length))).val.map
        (fun A => (edgeListComponents (n := 2) [(1, 1), (0, 1)] A, A.card)) =
      Multiset.replicate 1 (2, 0) + Multiset.replicate 1 (2, 1) + Multiset.replicate 1 (1, 1) +
        Multiset.replicate 1 (1, 2) from by decide,
    show edgeListComponents (n := 2) [(1, 1), (0, 1)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

/-- The triangle with each edge written with its smaller end first has Tutte polynomial
`x ^ 2 + x + y`. -/
theorem tuttePolynomial_toGraph_triangle_sorted :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (0, 2)]).tuttePolynomialB = X 0 ^ 2 + X 0 + X 1 := by
  rw [tuttePolynomial_toGraph_eq_multiset_sum,
    show (Finset.univ :
        Finset (Finset (Fin [((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)].length))).val.map
        (fun A => (edgeListComponents (n := 3) [(0, 1), (1, 2), (0, 2)] A, A.card)) =
      Multiset.replicate 1 (3, 0) + Multiset.replicate 3 (2, 1) + Multiset.replicate 3 (1, 2) +
        Multiset.replicate 1 (1, 3) from by decide,
    show edgeListComponents (n := 3) [(0, 1), (1, 2), (0, 2)] Finset.univ = 1 from by decide]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate]
  norm_num
  ring

end Graph
