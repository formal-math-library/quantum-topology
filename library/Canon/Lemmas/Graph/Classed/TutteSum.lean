import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.EdgeListWrite

/-!
# The Tutte sum with unit weights, and the instance of a multigraph with classes

* `Graph.aeval_tuttePolynomialB_toGraph`: with the pair of weights `(1, 1)` on every edge,
  the Tutte sum `Graph.tutteSum` of an edge list is the value of the Tutte polynomial of its
  multigraph.
* `Graph.Classed.tuttePolynomialB_toSym`: the instance of the evaluation problem that a
  multigraph with classes stands for, with the ends of every edge in increasing order, has the
  Tutte polynomial of the list of the pairs of ends.
-/

namespace Graph

open MvPolynomial

variable {R : Type*} [CommRing R] {r : ℕ}

/-- With all weights `(1, 1)` the Tutte sum of an edge list is the value of the Tutte polynomial
of the multigraph of the list. -/
theorem aeval_tuttePolynomialB_toGraph (a b : R) {n : ℕ} (es : List (Fin n × Fin n)) :
    aeval ![a, b] (Code.toGraph es).tuttePolynomialB = tutteSum a b es fun _ => (1, 1) := by
  rw [tuttePolynomial_toGraph, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp

/-- The Tutte polynomial of the instance of a multigraph with classes, with the ends of every
edge in increasing order, is that of its list of pairs of ends. -/
theorem Classed.tuttePolynomialB_toSym (G : Classed r) :
    (Code.toGraph (G.toSym.2.map fun e => (e.inf, e.sup))).tuttePolynomialB =
      (Code.toGraph G.edges).tuttePolynomialB := by
  have h : G.toSym.2 = G.edges.map fun p => s(p.1, p.2) := by
    rw [Classed.edges, List.map_map]
    rfl
  rw [h]
  exact tuttePolynomialB_toGraph_map_inf_sup G.edges

end Graph
