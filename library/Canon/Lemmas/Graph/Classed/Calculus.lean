import Canon.Lemmas.Graph.Classed.Models
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.LinearCombination

/-!
# Rules for the Tutte sum with two weights on every edge

The Tutte sum `Graph.tutteSum a b es w` of an edge list with a pair of weights on every edge is
multiaffine in the pairs. This file collects the rules that follow from this form and that the
moves along a hyperbola use (beside `Graph.tutteSum_congr` of
`Canon/Lemmas/Graph/Classed/Iterate.lean`).

* `Graph.tutteSum_mul`: a common factor of the two weights of every edge comes out as the
  product of the factors.
* `Graph.map_tutteSum`: a homomorphism of rings sends a Tutte sum to the Tutte sum of the
  images.
* `Graph.degreeOf_tutteSum_le`: for weights that are polynomials of degree at most one in a
  variable, the Tutte sum has degree at most the number of edges in this variable.
* `Graph.iterate_parWeight_snd`, `Graph.iterate_parWeight_add`: the weights `(P, F)` of `n + 1`
  parallel edges with the weights `(p, f)` are given by `F = f ^ (n + 1)` and
  `F + (b - 1) P = (f + (b - 1) p) ^ (n + 1)`; `Graph.iterate_serWeight_fst`,
  `Graph.iterate_serWeight_add` are the same for a path of `n + 1` edges.
* `Graph.Classed.map_weight`, `Graph.Classed.weight_eq_or`,
  `Graph.Classed.prod_univ_eq_prod_range`, `Graph.Classed.prod_weight_pow`: values of functions
  of the classes along the list of edges.
* `Graph.Classed.eval_tutteSum_weight`: the value at a point of a Tutte sum of polynomials
  whose weights are given by the classes.
-/

namespace Graph

open MvPolynomial

section Calculus

variable {R : Type*} [CommRing R]

/-- The Tutte sum is homogeneous of degree one in the pair of weights of every edge: a common
factor `c i` of the two weights of the `i`-th edge, for every `i`, comes out as the product of
the factors. -/
theorem tutteSum_mul (a b : R) {n : ℕ} (es : List (Fin n × Fin n)) (c : ℕ → R)
    (w : ℕ → R × R) :
    tutteSum a b es (fun i => (c i * (w i).1, c i * (w i).2)) =
      (∏ i : Fin es.length, c i) * tutteSum a b es w := by
  unfold tutteSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_mul_prod_compl A fun i : Fin es.length => c i]
  ring

/-- A homomorphism of rings sends a Tutte sum to the Tutte sum of the images of the point and
of the weights. -/
theorem map_tutteSum {S : Type*} [CommRing S] (φ : R →+* S) (a b : R) {n : ℕ}
    (es : List (Fin n × Fin n)) (w : ℕ → R × R) :
    φ (tutteSum a b es w) = tutteSum (φ a) (φ b) es fun i => (φ (w i).1, φ (w i).2) := by
  unfold tutteSum
  simp only [map_sum, map_mul, map_pow, map_sub, map_one, map_prod]

/-- The Tutte sum of polynomials at a point of constants, with weights of degree at most one in
a variable, has degree at most the number of edges in this variable. -/
theorem degreeOf_tutteSum_le {σ : Type*} (c : σ) (a b : R) {n : ℕ} (es : List (Fin n × Fin n))
    (w : ℕ → MvPolynomial σ R × MvPolynomial σ R) (h1 : ∀ i, degreeOf c (w i).1 ≤ 1)
    (h2 : ∀ i, degreeOf c (w i).2 ≤ 1) :
    degreeOf c (tutteSum (C a) (C b) es w) ≤ es.length := by
  have hC : ∀ (x : R) (k : ℕ), degreeOf c ((C x - 1 : MvPolynomial σ R) ^ k) = 0 := by
    intro x k
    rw [show (C x - 1 : MvPolynomial σ R) = C (x - 1) by rw [C_sub, C_1], ← C_pow, degreeOf_C]
  unfold tutteSum
  refine (degreeOf_sum_le c _ _).trans (Finset.sup_le fun A _ => ?_)
  have hA : degreeOf c (∏ i ∈ A, (w i).1) ≤ A.card :=
    (degreeOf_prod_le c A _).trans
      ((Finset.sum_le_card_nsmul A _ 1 fun i _ => h1 i).trans (by rw [smul_eq_mul, mul_one]))
  have hA' : degreeOf c (∏ i ∈ Aᶜ, (w i).2) ≤ Aᶜ.card :=
    (degreeOf_prod_le c Aᶜ _).trans
      ((Finset.sum_le_card_nsmul Aᶜ _ 1 fun i _ => h2 i).trans (by rw [smul_eq_mul, mul_one]))
  calc degreeOf c _ ≤ _ := degreeOf_mul_le c _ _
    _ ≤ (0 + 0) + (A.card + Aᶜ.card) :=
      add_le_add ((degreeOf_mul_le c _ _).trans (by rw [hC, hC]))
        ((degreeOf_mul_le c _ _).trans (add_le_add hA hA'))
    _ = es.length := by rw [zero_add, zero_add, Finset.card_add_card_compl, Fintype.card_fin]

/-- The second weight of `n + 1` parallel edges is the power of the second weight of one
edge. -/
theorem iterate_parWeight_snd (b : R) (w : R × R) (n : ℕ) :
    ((parWeight b w)^[n] w).2 = w.2 ^ (n + 1) := by
  induction n with
  | zero => rw [Function.iterate_zero, id, zero_add, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← ih]
    unfold parWeight
    ring

/-- The weights `(P, F)` of `n + 1` parallel edges: `F + (b - 1) P` is the power of that of one
edge. -/
theorem iterate_parWeight_add (b : R) (w : R × R) (n : ℕ) :
    ((parWeight b w)^[n] w).2 + (b - 1) * ((parWeight b w)^[n] w).1 =
      (w.2 + (b - 1) * w.1) ^ (n + 1) := by
  induction n with
  | zero => rw [Function.iterate_zero, id, zero_add, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← ih]
    unfold parWeight
    ring

/-- The first weight of a path of `n + 1` edges is the power of the first weight of one edge. -/
theorem iterate_serWeight_fst (a : R) (w : R × R) (n : ℕ) :
    ((serWeight a w)^[n] w).1 = w.1 ^ (n + 1) := by
  induction n with
  | zero => rw [Function.iterate_zero, id, zero_add, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← ih]
    unfold serWeight
    ring

/-- The weights `(P, F)` of a path of `n + 1` edges: `P + (a - 1) F` is the power of that of
one edge. -/
theorem iterate_serWeight_add (a : R) (w : R × R) (n : ℕ) :
    ((serWeight a w)^[n] w).1 + (a - 1) * ((serWeight a w)^[n] w).2 =
      (w.1 + (a - 1) * w.2) ^ (n + 1) := by
  induction n with
  | zero => rw [Function.iterate_zero, id, zero_add, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← ih]
    unfold serWeight
    ring

/-- In a field, if `x + (b - 1) * p = x * y` with `b ≠ 1`, then
`p = x * ((y - 1) * (b - 1)⁻¹)`: the first weight `p` of a bundle of parallel edges from its
second weight `x` and the relation `iterate_parWeight_add` between the two (and the same for
the second weight of a path). -/
theorem eq_mul_sub_one_mul_inv {K : Type*} [Field K] {b x y p : K} (hb : b ≠ 1)
    (h : x + (b - 1) * p = x * y) : p = x * ((y - 1) * (b - 1)⁻¹) := by
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ (sub_ne_zero.mpr hb)]
  linear_combination h

end Calculus

namespace Classed

variable {r : ℕ}

/-- A map that keeps `1` commutes with the value of a function of the classes at an edge. -/
theorem map_weight {R S : Type*} [One R] [One S] (f : R → S) (hf : f 1 = 1) (G : Classed r)
    (v : Fin r → R) (i : ℕ) : f (G.weight v i) = G.weight (fun c => f (v c)) i := by
  unfold weight
  cases G.2[i]? with
  | none => exact hf
  | some e => rfl

/-- The value of a function of the classes at a place is its value at a class, or `1`. -/
theorem weight_eq_or {R : Type*} [One R] (G : Classed r) (v : Fin r → R) (i : ℕ) :
    (∃ c, G.weight v i = v c) ∨ G.weight v i = 1 := by
  unfold weight
  cases G.2[i]? with
  | none => exact Or.inr rfl
  | some e => exact Or.inl ⟨e.2, rfl⟩

/-- A product over the positions of the list of the pairs of ends is the product of the list of
its factors along the positions of the list of edges. -/
theorem prod_univ_eq_prod_range {M : Type*} [CommMonoid M] (G : Classed r) (f : ℕ → M) :
    ∏ i : Fin G.edges.length, f i = ((List.range G.2.length).map f).prod := by
  rw [Fin.prod_univ_eq_prod_range, G.length_edges]
  rfl

/-- The product over the edges of the powers of an element with exponents given by the classes
is the power with the sum of the exponents. -/
theorem prod_weight_pow {M : Type*} [CommMonoid M] (G : Classed r) (x : M) (k : Fin r → ℕ) :
    ∏ i : Fin G.edges.length, G.weight (fun c => x ^ k c) i =
      x ^ ((List.range G.2.length).map fun i => G.weight k i).sum := by
  have h : ∀ i : Fin G.edges.length, G.weight (fun c => x ^ k c) i = x ^ G.weight k i := by
    intro i
    have hi : (i : ℕ) < G.2.length := G.length_edges ▸ i.isLt
    rw [weight_of_lt G _ hi, weight_of_lt G _ hi]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => G.weight k i), G.length_edges]
  rfl

/-- The value at a point of the Tutte sum of polynomials, at a point of constants, whose
weights are given by the classes: the Tutte sum of the values of the weights. -/
theorem eval_tutteSum_weight {R : Type*} [CommRing R] {σ : Type*} (a b : R) (G : Classed r)
    (W : Fin r → MvPolynomial σ R × MvPolynomial σ R) (x : σ → R) :
    eval x (tutteSum (C a) (C b) G.edges (G.weight W)) =
      tutteSum a b G.edges (G.weight fun c => (eval x (W c).1, eval x (W c).2)) := by
  rw [map_tutteSum (eval x), eval_C, eval_C]
  refine congrArg _ (funext fun i => ?_)
  exact map_weight (Prod.map (eval x) (eval x)) (Prod.ext (map_one _) (map_one _)) G W i

end Classed

end Graph
