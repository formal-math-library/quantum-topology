import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.Graph.EdgeListPotts
import Canon.Lemmas.Graph.EdgeListRelabel
import Mathlib.Algebra.BigOperators.Fin

/-!
# The cluster sums of a multigraph with classes

The two cluster sums `Graph.Classed.pottsConn` and `Graph.Classed.pottsForest` of a multigraph
whose edges carry classes are the Tutte sum `Graph.tutteSum` with the weights `(ρ c, 1)` on the
edges of class `c`, up to a power of `b - 1` or of `a - 1`; and for a number `q` of colours the
first one is the Potts sum over the colourings of the vertices, divided by `q ^ k(E)`.

* `Graph.edgeListComponents_le`, `Graph.edgeListComponents_univ_le`: the number of components
  of a set of edges of an edge list against the numbers of vertices and of components of the
  whole list.
* `Graph.Classed.pow_mul_tutteSum_eq_pottsConn`, `Graph.Classed.tutteSum_eq_pow_mul_pottsForest`:
  the two cluster sums from the Tutte sum.
* `Graph.Classed.sum_prod_eq_pow_mul_pottsConn`: the Potts sum, by the identity of Fortuin and
  Kasteleyn.
-/

namespace Graph

variable {n : ℕ}

/-- A set of edges of an edge list on `n` vertices has at most `n` components. -/
theorem edgeListComponents_le (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    edgeListComponents es A ≤ n := by
  unfold edgeListComponents
  exact Finset.card_image_le.trans (by simp)

/-- A set of edges of an edge list has at least as many components as the whole list. -/
theorem edgeListComponents_univ_le (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    edgeListComponents es Finset.univ ≤ edgeListComponents es A := by
  have h := rank_le_rank_of_subset (G := Code.toGraph es) Set.finite_univ
    (Set.subset_univ (A : Set (Fin es.length)))
  rw [rank_toGraph, ← Finset.coe_univ, rank_toGraph] at h
  have h1 := edgeListComponents_le es A
  have h2 := edgeListComponents_le es Finset.univ
  omega

namespace Classed

variable {R : Type*} [CommRing R] {r : ℕ}

/-- The weight of the class of an edge of the list. -/
theorem weight_of_lt {S : Type*} [One S] (G : Classed r) (v : Fin r → S) {i : ℕ}
    (hi : i < G.2.length) : G.weight v i = v G.2[i].2 := by
  unfold weight
  rw [List.getElem?_eq_getElem hi]
  rfl

/-- The first entry of a weight that is a pair. -/
theorem weight_fst {S T : Type*} [One S] [One T] (G : Classed r) (p : Fin r → S)
    (f : Fin r → T) (i : ℕ) : (G.weight (fun c => (p c, f c)) i).1 = G.weight p i := by
  unfold weight
  cases G.2[i]? <;> rfl

/-- The second entry of a weight that is a pair. -/
theorem weight_snd {S T : Type*} [One S] [One T] (G : Classed r) (p : Fin r → S)
    (f : Fin r → T) (i : ℕ) : (G.weight (fun c => (p c, f c)) i).2 = G.weight f i := by
  unfold weight
  cases G.2[i]? <;> rfl

/-- The weight that is `1` for every class. -/
theorem weight_one {S : Type*} [One S] (G : Classed r) (i : ℕ) :
    G.weight (fun _ => (1 : S)) i = 1 := by
  unfold weight
  cases G.2[i]? <;> rfl

/-- A factor comes out of the weight of an edge of the list. -/
theorem weight_mul_left (G : Classed r) (x : R) (v : Fin r → R) {i : ℕ}
    (hi : i < G.2.length) : G.weight (fun c => x * v c) i = x * G.weight v i := by
  rw [weight_of_lt G _ hi, weight_of_lt G _ hi]

/-- The number of the pairs of ends is the number of the edges. -/
theorem length_edges (G : Classed r) : G.edges.length = G.2.length :=
  List.length_map _

/-- The cluster sum normalised by the components is the Tutte sum with the weights `(ρ c, 1)`
on the edges of class `c`, times `(b - 1) ^ r(E)`: it is taken at `q = (a - 1) * (b - 1)` with
the weights `(b - 1) * ρ c`. -/
theorem pow_mul_tutteSum_eq_pottsConn (a b : R) (ρ : Fin r → R) (G : Classed r) :
    (b - 1) ^ (G.1 - edgeListComponents G.edges Finset.univ) *
        tutteSum a b G.edges (G.weight fun c => (ρ c, 1)) =
      G.pottsConn ((a - 1) * (b - 1)) fun c => (b - 1) * ρ c := by
  unfold tutteSum pottsConn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hwv : ∀ i : Fin G.edges.length,
      G.weight (fun c => (b - 1) * ρ c) i = (b - 1) * G.weight ρ i := fun i =>
    weight_mul_left G _ _ (i.2.trans_eq G.length_edges)
  have h1 := edgeListComponents_le G.edges A
  have h2 := edgeListComponents_univ_le G.edges A
  have h3 := sub_edgeListComponents_le_card G.edges A
  have e1 : (G.1 - edgeListComponents G.edges Finset.univ) - (G.1 - edgeListComponents G.edges A) =
      edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ := by omega
  have e2 : (G.1 - edgeListComponents G.edges Finset.univ) +
      (A.card - (G.1 - edgeListComponents G.edges A)) =
      (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) + A.card := by
    omega
  simp only [weight_fst, weight_snd, weight_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_congr rfl fun i _ => hwv i, Finset.prod_mul_distrib, Finset.prod_const, e1,
    mul_pow]
  calc (b - 1) ^ (G.1 - edgeListComponents G.edges Finset.univ) *
        ((a - 1) ^ (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) *
          (b - 1) ^ (A.card - (G.1 - edgeListComponents G.edges A)) *
            ∏ i ∈ A, G.weight ρ i)
      = (a - 1) ^ (edgeListComponents G.edges A - edgeListComponents G.edges Finset.univ) *
          (b - 1) ^ ((G.1 - edgeListComponents G.edges Finset.univ) +
            (A.card - (G.1 - edgeListComponents G.edges A))) * ∏ i ∈ A, G.weight ρ i := by
        rw [pow_add]
        ring
    _ = _ := by
        rw [e2, pow_add]
        ring

/-- The Tutte sum with the weights `((a - 1) * w c, 1)` on the edges of class `c` is
`(a - 1) ^ r(E)` times the cluster sum in its nullity form at `q = (a - 1) * (b - 1)` with the
weights `w c`. -/
theorem tutteSum_eq_pow_mul_pottsForest (a b : R) (w : Fin r → R) (G : Classed r) :
    tutteSum a b G.edges (G.weight fun c => ((a - 1) * w c, 1)) =
      (a - 1) ^ (G.1 - edgeListComponents G.edges Finset.univ) *
        G.pottsForest ((a - 1) * (b - 1)) w := by
  unfold tutteSum pottsForest
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hwv : ∀ i : Fin G.edges.length,
      G.weight (fun c => (a - 1) * w c) i = (a - 1) * G.weight w i := fun i =>
    weight_mul_left G _ _ (i.2.trans_eq G.length_edges)
  have h1 := edgeListComponents_le G.edges A
  have h2 := edgeListComponents_univ_le G.edges A
  have h3 := sub_edgeListComponents_le_card G.edges A
  have e1 : (G.1 - edgeListComponents G.edges Finset.univ) - (G.1 - edgeListComponents G.edges A) +
      A.card = (G.1 - edgeListComponents G.edges Finset.univ) +
        (A.card - (G.1 - edgeListComponents G.edges A)) := by omega
  simp only [weight_fst, weight_snd, weight_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_congr rfl fun i _ => hwv i, Finset.prod_mul_distrib, Finset.prod_const,
    mul_pow]
  calc (a - 1) ^ ((G.1 - edgeListComponents G.edges Finset.univ) -
          (G.1 - edgeListComponents G.edges A)) *
        (b - 1) ^ (A.card - (G.1 - edgeListComponents G.edges A)) *
          ((a - 1) ^ A.card * ∏ i ∈ A, G.weight w i)
      = (a - 1) ^ ((G.1 - edgeListComponents G.edges Finset.univ) -
          (G.1 - edgeListComponents G.edges A) + A.card) *
        (b - 1) ^ (A.card - (G.1 - edgeListComponents G.edges A)) * ∏ i ∈ A, G.weight w i := by
        rw [pow_add]
        ring
    _ = _ := by
        rw [e1, pow_add]
        ring

/-- **Fortuin and Kasteleyn for a multigraph with classes.** The sum over the colourings of the
vertices by a finite set `C` of the product over the edges of `1 + v c` for an edge of class `c`
whose two ends have the same colour, and of `1` for the other edges, is `|C| ^ k(E)` times the
cluster sum at `q = |C|` with the weights `v`. -/
theorem sum_prod_eq_pow_mul_pottsConn (C : Type*) [Fintype C] [DecidableEq C]
    (v : Fin r → R) (G : Classed r) :
    ∑ σ : Fin G.1 → C, (G.2.map fun e => 1 + if σ e.1.1 = σ e.1.2 then v e.2 else 0).prod =
      (Fintype.card C : R) ^ edgeListComponents G.edges Finset.univ *
        G.pottsConn (Fintype.card C : R) v := by
  have hlist : ∀ σ : Fin G.1 → C,
      (G.2.map fun e => 1 + if σ e.1.1 = σ e.1.2 then v e.2 else 0).prod =
        ∏ i : Fin G.edges.length,
          ((1 : R) + if σ G.edges[i].1 = σ G.edges[i].2 then G.weight v i else 0) := by
    intro σ
    rw [← Fin.prod_univ_fun_getElem G.2 fun e => 1 + if σ e.1.1 = σ e.1.2 then v e.2 else 0]
    refine (Fintype.prod_equiv (finCongr G.length_edges) _ _ fun i => ?_).symm
    have hi : (i : ℕ) < G.2.length := i.2.trans_eq G.length_edges
    have he : G.edges[i] = G.2[i].1 := List.getElem_map _
    rw [he, weight_of_lt G v hi]
    rfl
  rw [Finset.sum_congr rfl fun σ _ => hlist σ,
    FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends (C := C)
      (fun i : Fin G.edges.length => G.edges[i].1) (fun i => G.edges[i].2) (fun _ => (1 : R))
      (fun i => G.weight v i)]
  unfold pottsConn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h2 := edgeListComponents_univ_le G.edges A
  rw [natCard_quotient_ends_toGraph, numComponentsB_restrict_toGraph,
    Finset.prod_const_one, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h2]

end Classed

end Graph
