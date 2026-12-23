import Canon.Lemmas.Graph.EdgeListPotts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The Tutte polynomial at `(0, -1)` and at `(-1, 0)`

Two of the special points of the hyperbola `(x - 1) * (y - 1) = 2`, for the multigraph
`Graph.Code.toGraph es` on `n` vertices with `m` edges and `k` components. Both values come from
the sum over the colourings with two colours
(`Graph.pow_mul_pow_mul_aeval_tuttePolynomial_toGraph_ite`):

* `Graph.aeval_zero_neg_one_tuttePolynomial_toGraph`: the value at `(0, -1)` is
  `(-1) ^ (m + n + k)` when every vertex is an end of an even number of edges (a loop counted
  twice), and `0` otherwise;
* `Graph.aeval_neg_one_zero_tuttePolynomial_toGraph`: the value at `(-1, 0)` is
  `(-1) ^ (n + k)` when the vertices have a colouring with two colours in which the two ends of
  every edge differ, and `0` otherwise;
* `Graph.aeval_intCast_intCast`: the value at a point with integer coordinates in any
  commutative ring.
-/

namespace Graph

variable {n : ℕ}

/-- The sign of a colour: `-1` for `true`, `1` for `false`. -/
private def colourSign (b : Bool) : ℤ := if b then -1 else 1

/-- The product over a list of pairs of the signs of the colours of the two entries is the
product over the vertices of the sign of the colour, to the number of times the vertex is an
entry. -/
private theorem prod_map_colourSign (σ : Fin n → Bool) (es : List (Fin n × Fin n)) :
    (es.map fun e => colourSign (σ e.1) * colourSign (σ e.2)).prod =
      ∏ j : Fin n, colourSign (σ j) ^
        (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h1 : ∀ a : Fin n, (∏ j : Fin n, colourSign (σ j) ^ (if a = j then 1 else 0)) =
        colourSign (σ a) := by
      intro a
      simp [pow_ite]
    rw [List.map_cons, List.prod_cons, ih, ← h1 e.1, ← h1 e.2, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [List.countP_cons, List.countP_cons, ← pow_add, ← pow_add]
    congr 1
    simp only [decide_eq_true_eq]
    ring

/-- The sum over the colourings with two colours of the product over the edges of `-1` when the
two ends have the same colour and of `1` otherwise: `(-1) ^ m * 2 ^ n` when every vertex is an
end of an even number of edges, and `0` otherwise. -/
theorem sum_prod_ite_eq_neg_one_toGraph (es : List (Fin n × Fin n)) :
    ∑ σ : Fin n → Bool, ∏ i : Fin es.length, (if σ es[i].1 = σ es[i].2 then (-1 : ℤ) else 1) =
      if ∀ j : Fin n, Even (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)) then
        (-1) ^ es.length * 2 ^ n else 0 := by
  have hσ : ∀ σ : Fin n → Bool,
      (∏ i : Fin es.length, (if σ es[i].1 = σ es[i].2 then (-1 : ℤ) else 1)) =
        (-1) ^ es.length * ∏ j : Fin n, colourSign (σ j) ^
          (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)) := by
    intro σ
    rw [← prod_map_colourSign, ← Fin.prod_univ_fun_getElem es
      (fun e => colourSign (σ e.1) * colourSign (σ e.2))]
    have h := Finset.prod_neg (s := (Finset.univ : Finset (Fin es.length)))
      (f := fun i => colourSign (σ es[i].1) * colourSign (σ es[i].2))
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) h
    unfold colourSign
    cases σ es[i].1 <;> cases σ es[i].2 <;> simp
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, ← Finset.mul_sum]
  have hprod := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun j b => colourSign b ^
      (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)))
  rw [Fintype.piFinset_univ] at hprod
  rw [← hprod]
  by_cases hall : ∀ j : Fin n, Even (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j))
  · rw [if_pos hall]
    congr 1
    have h2 : ∀ j : Fin n, (∑ b : Bool, colourSign b ^
        (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j))) = 2 := by
      intro j
      rw [Fintype.sum_bool]
      unfold colourSign
      simp [(hall j).neg_one_pow]
    rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [if_neg hall]
    obtain ⟨j, hj⟩ := not_forall.mp hall
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    rw [Fintype.sum_bool]
    unfold colourSign
    simp [(Nat.not_even_iff_odd.mp hj).neg_one_pow]

/-- **The Tutte polynomial at `(0, -1)`.** For the multigraph of a list of `m` pairs of elements
of `Fin n`, with `k` components, the value at `(0, -1)` of the Tutte polynomial is
`(-1) ^ (m + n + k)` when every vertex is an entry of the pairs an even number of times, and `0`
otherwise. -/
theorem aeval_zero_neg_one_tuttePolynomial_toGraph (es : List (Fin n × Fin n)) :
    MvPolynomial.aeval ![(0 : ℤ), -1] (Code.toGraph es).tuttePolynomialB =
      if ∀ j : Fin n, Even (es.countP (fun e => e.1 = j) + es.countP (fun e => e.2 = j)) then
        (-1) ^ (es.length + n + (Code.toGraph es).numComponentsB) else 0 := by
  have h := pow_mul_pow_mul_aeval_tuttePolynomial_toGraph_ite es Bool (0 : ℤ) (-1)
    (by norm_num)
  rw [sum_prod_ite_eq_neg_one_toGraph] at h
  have h0 : ((0 : ℤ) - 1) ^ (Code.toGraph es).numComponentsB * (-1 - 1) ^ n =
      (-1) ^ ((Code.toGraph es).numComponentsB + n) * 2 ^ n := by
    rw [pow_add, show ((-1 : ℤ) - 1) = -1 * 2 by norm_num, mul_pow]
    norm_num
    ring
  rw [h0] at h
  have hu : ((-1 : ℤ) ^ ((Code.toGraph es).numComponentsB + n)) *
      (-1) ^ ((Code.toGraph es).numComponentsB + n) = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : (2 : ℤ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  split_ifs at h ⊢ with hall
  · have h3 : (2 : ℤ) ^ n * (MvPolynomial.aeval ![(0 : ℤ), -1] (Code.toGraph es).tuttePolynomialB) =
        2 ^ n * (-1) ^ (es.length + n + (Code.toGraph es).numComponentsB) := by
      have h4 : (-1 : ℤ) ^ (es.length + n + (Code.toGraph es).numComponentsB) =
          (-1) ^ ((Code.toGraph es).numComponentsB + n) * (-1) ^ es.length := by
        rw [← pow_add]
        congr 1
        ring
      rw [h4]
      linear_combination (-1 : ℤ) ^ ((Code.toGraph es).numComponentsB + n) * h -
        2 ^ n * (MvPolynomial.aeval ![(0 : ℤ), -1] (Code.toGraph es).tuttePolynomialB) * hu
    exact mul_left_cancel₀ h2 h3
  · have h3 : (2 : ℤ) ^ n * (MvPolynomial.aeval ![(0 : ℤ), -1] (Code.toGraph es).tuttePolynomialB) =
        2 ^ n * 0 := by
      linear_combination (-1 : ℤ) ^ ((Code.toGraph es).numComponentsB + n) * h -
        2 ^ n * (MvPolynomial.aeval ![(0 : ℤ), -1] (Code.toGraph es).tuttePolynomialB) * hu
    exact mul_left_cancel₀ h2 h3

/-- The number of the colourings with two colours that are constant along every edge: the sum
over the colourings of the product over the edges of `1` when the two ends have the same colour
and of `0` otherwise is `2 ^ k`, for `k` components. -/
theorem sum_prod_ite_eq_one_toGraph (es : List (Fin n × Fin n)) :
    ∑ σ : Fin n → Bool, ∏ i : Fin es.length, (if σ es[i].1 = σ es[i].2 then (1 : ℤ) else 0) =
      2 ^ (Code.toGraph es).numComponentsB := by
  have FK := FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends (C := Bool)
    (fun i : Fin es.length => es[i].1) (fun i => es[i].2) (fun _ => (0 : ℤ)) (fun _ => 1)
  simp only [zero_add] at FK
  rw [FK, Finset.sum_eq_single Finset.univ]
  · rw [natCard_quotient_ends_toGraph, numComponentsB_restrict_toGraph,
      numComponentsB_toGraph, Finset.compl_univ, Finset.prod_empty, Finset.prod_const_one,
      mul_one, mul_one, Fintype.card_bool]
    norm_num
  · intro S _ hS
    obtain ⟨e, he⟩ : ∃ e, e ∉ S := by
      by_contra hne
      exact hS (Finset.eq_univ_iff_forall.mpr fun e => not_not.mp fun he => hne ⟨e, he⟩)
    rw [Finset.prod_eq_zero (Finset.mem_compl.mpr he) rfl, mul_zero, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The number of the colourings with two colours in which the two ends of every edge differ:
the sum over the colourings of the product over the edges of `0` when the two ends have the
same colour and of `1` otherwise is `2 ^ k`, for `k` components, when there is such a colouring,
and `0` otherwise. -/
theorem sum_prod_ite_eq_zero_toGraph (es : List (Fin n × Fin n)) :
    ∑ σ : Fin n → Bool, ∏ i : Fin es.length, (if σ es[i].1 = σ es[i].2 then (0 : ℤ) else 1) =
      if ∃ σ : Fin n → Bool, ∀ i : Fin es.length, σ es[i].1 ≠ σ es[i].2 then
        2 ^ (Code.toGraph es).numComponentsB else 0 := by
  by_cases h : ∃ σ : Fin n → Bool, ∀ i : Fin es.length, σ es[i].1 ≠ σ es[i].2
  · rw [if_pos h, ← sum_prod_ite_eq_one_toGraph]
    obtain ⟨σ₀, hσ₀⟩ := h
    have hinv : Function.Involutive fun (τ : Fin n → Bool) (j : Fin n) => xor (τ j) (σ₀ j) := by
      intro τ
      funext j
      change xor (xor (τ j) (σ₀ j)) (σ₀ j) = τ j
      cases τ j <;> cases σ₀ j <;> rfl
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ => ?_
    have hi := hσ₀ i
    change (if xor (τ es[i].1) (σ₀ es[i].1) = xor (τ es[i].2) (σ₀ es[i].2) then (0 : ℤ) else 1) = _
    revert hi
    cases τ es[i].1 <;> cases τ es[i].2 <;> cases σ₀ es[i].1 <;> cases σ₀ es[i].2 <;> simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ := not_forall.mp fun h' => h ⟨σ, h'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos (not_not.mp hi))

/-- **The Tutte polynomial at `(-1, 0)`.** For the multigraph of a list of pairs of elements of
`Fin n`, with `k` components, the value at `(-1, 0)` of the Tutte polynomial is
`(-1) ^ (n + k)` when the vertices have a colouring with two colours in which the two entries of
every pair differ, and `0` otherwise. -/
theorem aeval_neg_one_zero_tuttePolynomial_toGraph (es : List (Fin n × Fin n)) :
    MvPolynomial.aeval ![(-1 : ℤ), 0] (Code.toGraph es).tuttePolynomialB =
      if ∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2 then
        (-1) ^ (n + (Code.toGraph es).numComponentsB) else 0 := by
  have h := pow_mul_pow_mul_aeval_tuttePolynomial_toGraph_ite es Bool (-1 : ℤ) 0
    (by norm_num)
  rw [sum_prod_ite_eq_zero_toGraph] at h
  have hiff : (∃ σ : Fin n → Bool, ∀ i : Fin es.length, σ es[i].1 ≠ σ es[i].2) ↔
      ∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2 := by
    refine exists_congr fun σ => ⟨fun h p hp => ?_, fun h i => h _ (List.getElem_mem _)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact h ⟨i, hi⟩
  have h0 : ((-1 : ℤ) - 1) ^ (Code.toGraph es).numComponentsB * (0 - 1) ^ n =
      (-1) ^ (n + (Code.toGraph es).numComponentsB) * 2 ^ (Code.toGraph es).numComponentsB := by
    rw [pow_add, show ((-1 : ℤ) - 1) = -1 * 2 by norm_num, mul_pow]
    norm_num
    ring
  rw [h0] at h
  have hu : ((-1 : ℤ) ^ (n + (Code.toGraph es).numComponentsB)) *
      (-1) ^ (n + (Code.toGraph es).numComponentsB) = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : (2 : ℤ) ^ (Code.toGraph es).numComponentsB ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hex : ∃ σ : Fin n → Bool, ∀ p ∈ es, σ p.1 ≠ σ p.2
  · rw [if_pos (hiff.mpr hex)] at h
    rw [if_pos hex]
    refine mul_left_cancel₀ h2 ?_
    linear_combination (-1 : ℤ) ^ (n + (Code.toGraph es).numComponentsB) * h -
      2 ^ (Code.toGraph es).numComponentsB *
        (MvPolynomial.aeval ![(-1 : ℤ), 0] (Code.toGraph es).tuttePolynomialB) * hu
  · rw [if_neg fun h' => hex (hiff.mp h')] at h
    rw [if_neg hex]
    refine mul_left_cancel₀ h2 ?_
    linear_combination (-1 : ℤ) ^ (n + (Code.toGraph es).numComponentsB) * h -
      2 ^ (Code.toGraph es).numComponentsB *
        (MvPolynomial.aeval ![(-1 : ℤ), 0] (Code.toGraph es).tuttePolynomialB) * hu

/-- The value of a polynomial in two variables with integer coefficients at a point with
integer coordinates, taken in any commutative ring, is the image of its value in the
integers. -/
theorem aeval_intCast_intCast {A : Type*} [CommRing A] (a b : ℤ)
    (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval ![(a : A), (b : A)] p = ((MvPolynomial.aeval ![a, b] p : ℤ) : A) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

end Graph
