import Canon.Lemmas.Complexity.CoordinateBound
import Canon.Lemmas.Graph.EdgeListRelabel

/-!
# The word of a value of the Tutte polynomial has linear length

Let `K` be a commutative ring with a basis `β` over `ℚ` indexed by `Fin d`, for instance a number
field, and let `a`, `b` be elements of `K`. The value at `(a, b)` of the Tutte polynomial of the
multigraph of an edge list with `m` edges is a sum of `2 ^ m` products of at most `2 * m`
factors `a - 1` and `b - 1`, whatever the number of vertices: the rank of a set of edges is at
most the number of edges. Its coordinates in the basis are therefore fractions whose numerators
and denominators are bounded by a constant to the power `m`, and the word
`Complexity.coordinateCode β` of the value, which writes them in binary, has length at most
linear in `m`. A machine that asks an oracle for such a value thus receives an answer of
polynomial length.

* `Graph.sub_edgeListComponents_le_length`: the rank of a set of positions of an edge list is at
  most the length of the list.
* `Graph.aeval_tuttePolynomial_toGraph`: the value as a sum over the sets of positions.
* `Graph.coordBounded_aeval_tuttePolynomial_toGraph`: the bound on its coordinates.
* `Graph.exists_polynomial_length_coordinateCode_aeval_tuttePolynomial_le`: the length of the
  word of the value is bounded by a polynomial, of degree one, in the number of edges.
-/

namespace Graph

open Complexity MvPolynomial

variable {d : ℕ} {K : Type*} [CommRing K]

/-- The rank of a set of positions of an edge list, the number of vertices minus the number of
labels left after merging along the pairs at these positions, is at most the length of the
list. -/
theorem sub_edgeListComponents_le_length {n : ℕ} (es : List (Fin n × Fin n))
    (A : Finset (Fin es.length)) : n - edgeListComponents es A ≤ es.length := by
  rw [sub_edgeListComponents_eq_mergeCount]
  refine (mergeCount_le_length _ _).trans ?_
  rw [edgeListSelect, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])

/-- The value at `(a, b)` of the Tutte polynomial of the multigraph of an edge list on `n`
vertices, as a sum over all sets of positions of the list. -/
theorem aeval_tuttePolynomial_toGraph (a b : K) {n : ℕ} (es : List (Fin n × Fin n)) :
    aeval ![a, b] (Code.toGraph es).tuttePolynomialB = ∑ A : Finset (Fin es.length),
      (a - 1) ^ ((n - edgeListComponents es Finset.univ) - (n - edgeListComponents es A)) *
        (b - 1) ^ (A.card - (n - edgeListComponents es A)) := by
  rw [tuttePolynomial_toGraph, map_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_mul, map_pow, map_pow, map_sub, map_sub, aeval_X, aeval_X, map_one]
  rfl

variable [Algebra ℚ K]

/-- The coordinates of a value of the Tutte polynomial: if the products of two basis vectors
and the elements `1`, `a - 1` and `b - 1` have coordinates with denominator `M` and numerators
at most `G`, respectively `A`, then the value at `(a, b)` of the Tutte polynomial of the
multigraph of an edge list with `m` edges, a sum of `2 ^ m` products of `2 * m` such elements,
has coordinates with denominator `M ^ (2 * (2 * m) + 1)` and numerators at most
`2 ^ m * ((d ^ 2 * A * G) ^ (2 * m) * A)`. -/
theorem coordBounded_aeval_tuttePolynomial_toGraph {β : Module.Basis (Fin d) ℚ K}
    {M A G : ℕ} {a b : K} (hG : ∀ j l, CoordBounded β M 1 G (β j * β l))
    (h1 : CoordBounded β M 1 A 1) (ha : CoordBounded β M 1 A (a - 1))
    (hb : CoordBounded β M 1 A (b - 1)) {n : ℕ} (es : List (Fin n × Fin n)) :
    CoordBounded β M (2 * (2 * es.length) + 1)
      (2 ^ es.length * ((d * d * (A * G)) ^ (2 * es.length) * A))
      (aeval ![a, b] (Code.toGraph es).tuttePolynomialB) := by
  have hcard : (Finset.univ : Finset (Finset (Fin es.length))).card = 2 ^ es.length := by simp
  rw [aeval_tuttePolynomial_toGraph, ← hcard]
  refine CoordBounded.sum fun S _ => ?_
  have hi : (n - edgeListComponents es Finset.univ) - (n - edgeListComponents es S) ≤
      es.length :=
    (Nat.sub_le _ _).trans (sub_edgeListComponents_le_length es Finset.univ)
  have hj : S.card - (n - edgeListComponents es S) ≤ es.length :=
    (Nat.sub_le _ _).trans ((Finset.card_le_univ S).trans (by simp))
  generalize (n - edgeListComponents es Finset.univ) - (n - edgeListComponents es S) = i at hi ⊢
  generalize S.card - (n - edgeListComponents es S) = j at hj ⊢
  have hw := CoordBounded.list_prod hG h1
    (List.replicate i (a - 1) ++ List.replicate j (b - 1) ++
      List.replicate (2 * es.length - (i + j)) 1)
    (by
      intro f hf
      simp only [List.mem_append, List.mem_replicate] at hf
      rcases hf with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
      exacts [ha, hb, h1])
  have hlen : (List.replicate i (a - 1) ++ List.replicate j (b - 1) ++
      List.replicate (2 * es.length - (i + j)) 1).length = 2 * es.length := by
    simp only [List.length_append, List.length_replicate]
    omega
  rw [hlen] at hw
  simpa only [List.prod_append, List.prod_replicate, one_pow, mul_one] using hw

/-- The word that writes, in a basis `β` of `K` over `ℚ`, the value at `(a, b)` of the Tutte
polynomial of the multigraph of an edge list has length at most a polynomial, of degree one, in
the number of edges, whatever the number of vertices. -/
theorem exists_polynomial_length_coordinateCode_aeval_tuttePolynomial_le
    (β : Module.Basis (Fin d) ℚ K) (a b : K) :
    ∃ q : Polynomial ℕ, ∀ {n : ℕ} (es : List (Fin n × Fin n)),
      (coordinateCode β (aeval ![a, b] (Code.toGraph es).tuttePolynomialB)).length ≤
        q.eval es.length := by
  classical
  obtain ⟨M, A, hM, hF⟩ := exists_coordBounded β
    ((Finset.univ.image fun p : Fin d × Fin d => β p.1 * β p.2) ∪ {1, a - 1, b - 1})
  have hG : ∀ j l, CoordBounded β M 1 A (β j * β l) := fun j l =>
    hF _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))
  have hF' : ∀ x ∈ ({1, a - 1, b - 1} : Finset K), CoordBounded β M 1 A x := fun x hx =>
    hF x (Finset.mem_union_right _ hx)
  refine ⟨Polynomial.C (2 * d * (1 + 2 * (d * d * (A * A)) + 4 * M)) * Polynomial.X +
    Polynomial.C (2 * d * (A + M + 4)), fun {n} es => ?_⟩
  have h := coordBounded_aeval_tuttePolynomial_toGraph hG (hF' 1 (by simp))
    (hF' (a - 1) (by simp)) (hF' (b - 1) (by simp)) es
  generalize aeval ![a, b] (Code.toGraph es).tuttePolynomialB = x at h ⊢
  generalize es.length = m at h ⊢
  generalize d * d * (A * A) = C at h ⊢
  have hC : C ^ (2 * m) ≤ 2 ^ (C * (2 * m)) := by
    rw [pow_mul 2 C (2 * m)]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hA : 2 ^ m * (C ^ (2 * m) * A) <
      2 ^ (m + C * (2 * m) + A + M * (2 * (2 * m) + 1) + 1) := by
    calc 2 ^ m * (C ^ (2 * m) * A) ≤ 2 ^ m * (2 ^ (C * (2 * m)) * 2 ^ A) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Nat.lt_two_pow_self.le)
      _ = 2 ^ (m + C * (2 * m) + A) := by rw [pow_add, pow_add, mul_assoc]
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk : M ^ (2 * (2 * m) + 1) <
      2 ^ (m + C * (2 * m) + A + M * (2 * (2 * m) + 1) + 1) := by
    calc M ^ (2 * (2 * m) + 1) ≤ 2 ^ (M * (2 * (2 * m) + 1)) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine (h.length_coordinateCode_le hM hA hk).trans ?_
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_C, mul_assoc (2 * d), ← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have e : m + C * (2 * m) + A + M * (2 * (2 * m) + 1) + 1 + 3 =
      (1 + 2 * C + 4 * M) * m + (A + M + 4) := by
    ring
  omega

end Graph
