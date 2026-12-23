/-
The commutator of two operators of second order on polynomials.
-/
import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Operators of second order and Poisson brackets

A symmetric matrix `q` of polynomials in the variables `x a` gives the operator
`∑ q a b ∂_a ∂_b` and the function `∑ q a b (x) ξ_a ξ_b` of the two sets of variables `x` and `ξ`,
its symbol.  We take matrices `q`, `q'`, `r` without divergence, `r` with quadratic coefficients,
for which the Poisson bracket of the symbols of `q` and `q'` is `-2 ⟨x, ξ⟩` times the symbol of
`r`, up to a multiple of `⟨x, ξ⟩ ^ 3`.  On the homogeneous polynomials of degree `n` the commutator
of the operators of `q` and `q'` is then the operator of `r` times `-(2 n + m)`, with `m` the
number of the variables `x`, up to a number.

## Main definitions and results

* `SecondOrder.operator`, `SecondOrder.symbol`, `SecondOrder.pairing`, `SecondOrder.bracket`
* `SecondOrder.commutator_operator`
-/

noncomputable section

open MvPolynomial

namespace FurtherTheory.Faithful

namespace SecondOrder

variable {σ : Type*}

/-! ### A bracket contracted -/

/-- The contraction of a bracket of two functions with contraction zero. -/
theorem sum_apply_bracket [Fintype σ] {R : Type*} [CommRing R] [Algebra ℂ R]
    (X Y : σ → Derivation ℂ R R) (hXX : ∀ a b f, X a (X b f) = X b (X a f))
    (hXY : ∀ a b f, X a (Y b f) = Y b (X a f)) (hYY : ∀ a b f, Y a (Y b f) = Y b (Y a f))
    {f g : R} (hf : ∑ e, X e (Y e f) = 0) (hg : ∑ e, X e (Y e g) = 0) :
    ∑ e, X e (Y e (∑ a, (Y a f * X a g - X a f * Y a g))) =
      ∑ e, ∑ a, (Y e (Y a f) * X e (X a g) - X e (X a f) * Y e (Y a g)) := by
  have h2 : ∀ e a f, X e (Y e (Y a f)) = Y a (X e (Y e f)) := fun e a f => by
    rw [hYY, hXY]
  have key : ∀ e a, X e (Y e (Y a f * X a g - X a f * Y a g)) =
      (Y a (X e (Y e f)) * X a g + Y a f * X a (X e (Y e g)) - X a (X e (Y e f)) * Y a g -
        X a f * Y a (X e (Y e g))) +
      (Y e (Y a f) * X e (X a g) - X e (X a f) * Y e (Y a g)) +
      (X e (Y a f) * X a (Y e g) - X a (Y e f) * X e (Y a g)) := by
    intro e a
    have h3 := hXY a e f
    have h4 := hXY a e g
    simp only [map_sub, Derivation.leibniz, map_add, smul_eq_mul, h2, ← h3, ← h4]
    rw [hXX e a (Y e g), hXX e a (Y e f)]
    ring
  have hmix : ∑ e, ∑ a, X e (Y a f) * X a (Y e g) = ∑ e, ∑ a, X a (Y e f) * X e (Y a g) :=
    Finset.sum_comm
  have hlin : ∑ e, ∑ a, (Y a (X e (Y e f)) * X a g + Y a f * X a (X e (Y e g)) -
      X a (X e (Y e f)) * Y a g - X a f * Y a (X e (Y e g))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
      ← map_sum, ← map_sum, ← map_sum, hf, hg]
    simp
  have hzero : ∑ e, ∑ a, (X e (Y a f) * X a (Y e g) - X a (Y e f) * X e (Y a g)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [hmix, sub_self]
  simp only [map_sum, key, Finset.sum_add_distrib, hlin, hzero, zero_add, add_zero]

/-! ### Symbols -/

section Symbol

variable [Fintype σ]

/-- The symbol of a matrix of polynomials, a quadratic form in the second variables. -/
def symbol (q : σ → σ → MvPolynomial σ ℂ) : MvPolynomial (σ ⊕ σ) ℂ :=
  ∑ a, ∑ b, rename Sum.inl (q a b) * (X (.inr a) * X (.inr b))

variable (σ) in
/-- The pairing of the two sets of variables. -/
def pairing : MvPolynomial (σ ⊕ σ) ℂ :=
  ∑ a : σ, X (.inl a) * X (.inr a)

/-- The Poisson bracket of functions of the two sets of variables. -/
def bracket (f g : MvPolynomial (σ ⊕ σ) ℂ) : MvPolynomial (σ ⊕ σ) ℂ :=
  ∑ a, (pderiv (.inr a) f * pderiv (.inl a) g - pderiv (.inl a) f * pderiv (.inr a) g)

omit [Fintype σ] in
theorem pderiv_inr_rename (e : σ) (p : MvPolynomial σ ℂ) :
    pderiv (Sum.inr e) (rename Sum.inl p : MvPolynomial (σ ⊕ σ) ℂ) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  simpa using vars_rename _ _ h

omit [Fintype σ] in
theorem pderiv_inl_rename (e : σ) (p : MvPolynomial σ ℂ) :
    pderiv (Sum.inl e) (rename Sum.inl p : MvPolynomial (σ ⊕ σ) ℂ) =
      rename Sum.inl (pderiv e p) :=
  pderiv_rename Sum.inl_injective _ _

theorem pderiv_inl_symbol (q : σ → σ → MvPolynomial σ ℂ) (e : σ) :
    pderiv (.inl e) (symbol q) = symbol fun a b => pderiv e (q a b) := by
  simp only [symbol, map_sum, pderiv_mul, pderiv_inl_rename, pderiv_X_of_ne Sum.inr_ne_inl]
  simp

theorem pderiv_inr_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a) (e : σ) :
    pderiv (.inr e) (symbol q) = 2 • ∑ b, rename Sum.inl (q e b) * X (.inr b) := by
  classical
  have h : ∀ a b, pderiv (.inr e) (rename Sum.inl (q a b) * (X (.inr a) * X (.inr b)) :
      MvPolynomial (σ ⊕ σ) ℂ) = (if a = e then rename Sum.inl (q e b) * X (.inr b) else 0) +
        (if b = e then rename Sum.inl (q e a) * X (.inr a) else 0) := fun a b => by
    rw [pderiv_mul, pderiv_inr_rename, pderiv_mul, pderiv_X, pderiv_X]
    by_cases h1 : a = e <;> by_cases h2 : b = e <;> simp [h1, h2, hq]
    ring
  simp only [symbol, map_sum, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm, two_smul]
  simp

theorem pderiv_inr_inr_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a)
    (e a : σ) : pderiv (.inr e) (pderiv (.inr a) (symbol q)) = 2 • rename Sum.inl (q e a) := by
  classical
  rw [pderiv_inr_symbol hq, map_nsmul, map_sum]
  simp only [pderiv_mul, pderiv_inr_rename, pderiv_X]
  simp [Pi.single_apply, hq]

/-- The symbol of a matrix without divergence has contraction zero. -/
theorem sum_pderiv_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a)
    (hdiv : ∀ b, ∑ a, pderiv a (q a b) = 0) :
    ∑ e, pderiv (.inl e) (pderiv (.inr e) (symbol q)) = 0 := by
  simp only [pderiv_inr_symbol hq, map_nsmul, pderiv_mul, map_sum, pderiv_inl_rename,
    pderiv_X_of_ne Sum.inr_ne_inl, mul_zero, add_zero]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, hdiv]
  simp

theorem pderiv_inl_pairing (e : σ) : pderiv (.inl e) (pairing σ) = X (.inr e) := by
  classical
  simp [pairing, pderiv_X, Pi.single_apply]

theorem pderiv_inr_pairing (e : σ) : pderiv (.inr e) (pairing σ) = X (.inl e) := by
  classical
  simp [pairing, pderiv_X, Pi.single_apply]

/-- Euler's identity for the second variables. -/
theorem sum_inr_mul_pderiv_symbol {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a) :
    ∑ e, X (.inr e) * pderiv (.inr e) (symbol q) = 2 • symbol q := by
  simp only [pderiv_inr_symbol hq]
  simp only [symbol, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [nsmul_eq_mul]
  ring

/-- Euler's identity for the first variables, if the coefficients are quadratic. -/
theorem sum_inl_mul_pderiv_symbol {q : σ → σ → MvPolynomial σ ℂ}
    (hq : ∀ a b, (q a b).IsHomogeneous 2) :
    ∑ e, X (.inl e) * pderiv (.inl e) (symbol q) = 2 • symbol q := by
  have h : ∀ a b, ∑ e, X (.inl e) * rename Sum.inl (pderiv e (q a b)) =
      (2 • rename Sum.inl (q a b) : MvPolynomial (σ ⊕ σ) ℂ) := fun a b => by
    rw [← map_nsmul, ← (hq a b).sum_X_mul_pderiv, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_mul, rename_X]
  simp only [pderiv_inl_symbol]
  simp only [symbol, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [h]
  ring

/-- The contraction of a symbol times the pairing. -/
theorem sum_pderiv_symbol_mul_pairing {r : σ → σ → MvPolynomial σ ℂ}
    (hr : ∀ a b, r a b = r b a) (hdiv : ∀ b, ∑ a, pderiv a (r a b) = 0)
    (hr2 : ∀ a b, (r a b).IsHomogeneous 2) :
    ∑ e, pderiv (.inl e) (pderiv (.inr e) (symbol r * pairing σ)) =
      (Fintype.card σ + 4) • symbol r := by
  have h : ∀ e : σ, pderiv (.inl e) (pderiv (.inr e) (symbol r * pairing σ)) =
      pderiv (.inl e) (pderiv (.inr e) (symbol r)) * pairing σ +
        X (.inr e) * pderiv (.inr e) (symbol r) + X (.inl e) * pderiv (.inl e) (symbol r) +
          symbol r := fun e => by
    rw [pderiv_mul, pderiv_inr_pairing, map_add, pderiv_mul, pderiv_mul, pderiv_inl_pairing,
      pderiv_X_self]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_pderiv_symbol hr hdiv, sum_inr_mul_pderiv_symbol hr, sum_inl_mul_pderiv_symbol hr2]
  simp
  ring

/-- The contraction of the third power of the pairing. -/
theorem sum_pderiv_pairing_pow :
    ∑ e : σ, pderiv (.inl e) (pderiv (.inr e) (pairing σ ^ 3)) =
      (3 * (Fintype.card σ + 2)) • pairing σ ^ 2 := by
  have h : ∀ e : σ, pderiv (.inl e) (pderiv (.inr e) (pairing σ ^ 3)) =
      6 * pairing σ * (X (.inl e) * X (.inr e)) + 3 * pairing σ ^ 2 := fun e => by
    rw [Derivation.leibniz_pow, pderiv_inr_pairing, map_nsmul, smul_eq_mul, pderiv_mul,
      Derivation.leibniz_pow, pderiv_inl_pairing, pderiv_X_self]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← pairing]
  simp
  ring

end Symbol

/-! ### Values for the second variables -/

/-- The second variables take the values `β`. -/
def evalRight (β : σ → ℂ) : MvPolynomial (σ ⊕ σ) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval (Sum.elim X fun a => C (β a))

theorem evalRight_rename (β : σ → ℂ) (p : MvPolynomial σ ℂ) :
    evalRight β (rename Sum.inl p) = p := by
  rw [evalRight, aeval_rename]
  exact aeval_X_left_apply p

theorem evalRight_inr (β : σ → ℂ) (a : σ) : evalRight β (X (.inr a)) = C (β a) := by
  simp [evalRight]

theorem evalRight_inl (β : σ → ℂ) (a : σ) : evalRight β (X (.inl a)) = X a := by
  simp [evalRight]

variable [Fintype σ]

theorem evalRight_pairing (β : σ → ℂ) : evalRight β (pairing σ) = ∑ i, β i • X i := by
  simp [pairing, evalRight_inr, evalRight_inl, smul_eq_C_mul, mul_comm]

theorem evalRight_symbol (β : σ → ℂ) (q : σ → σ → MvPolynomial σ ℂ) :
    evalRight β (symbol q) = ∑ a, ∑ b, q a b * (C (β a) * C (β b)) := by
  simp [symbol, evalRight_inr, evalRight_rename]

theorem pderiv_evalRight_symbol (β : σ → ℂ) (q : σ → σ → MvPolynomial σ ℂ) (e : σ) :
    pderiv e (evalRight β (symbol q)) = evalRight β (pderiv (.inl e) (symbol q)) := by
  rw [pderiv_inl_symbol, evalRight_symbol, evalRight_symbol]
  simp only [map_sum, pderiv_mul, pderiv_C, mul_zero, zero_mul, add_zero]

/-! ### The operator -/

/-- The differential operator of second order with the coefficients `q`. -/
def operator (q : σ → σ → MvPolynomial σ ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ where
  toFun P := ∑ a, ∑ b, q a b * pderiv a (pderiv b P)
  map_add' P P' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c P := by simp [Finset.smul_sum]

theorem operator_apply (q : σ → σ → MvPolynomial σ ℂ) (P : MvPolynomial σ ℂ) :
    operator q P = ∑ a, ∑ b, q a b * pderiv a (pderiv b P) :=
  rfl

theorem pderiv_linearForm (β : σ → ℂ) (a : σ) :
    pderiv a (∑ i, β i • X i : MvPolynomial σ ℂ) = C (β a) := by
  classical
  simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- The operator on a polynomial times a power of a linear form. -/
theorem operator_mul_pow {q : σ → σ → MvPolynomial σ ℂ} (hq : ∀ a b, q a b = q b a)
    (β : σ → ℂ) (g : MvPolynomial σ ℂ) (n : ℕ) :
    operator q (g * (∑ i, β i • X i) ^ n) =
      operator q g * (∑ i, β i • X i) ^ n +
      (2 * n) • ((∑ a, (∑ b, q a b * C (β b)) * pderiv a g) * (∑ i, β i • X i) ^ (n - 1)) +
      (n * (n - 1)) • (g * evalRight β (symbol q) * (∑ i, β i • X i) ^ (n - 2)) := by
  set l : MvPolynomial σ ℂ := ∑ i, β i • X i with hl
  have h1 : ∀ (n : ℕ) a, pderiv a (l ^ n) = n • (l ^ (n - 1) * C (β a)) := fun n a => by
    rw [Derivation.leibniz_pow, hl, pderiv_linearForm, smul_eq_mul]
  have h : ∀ a b, q a b * pderiv a (pderiv b (g * l ^ n)) =
      q a b * pderiv a (pderiv b g) * l ^ n +
      (n • (q a b * C (β b) * pderiv a g * l ^ (n - 1)) +
      n • (q a b * C (β a) * pderiv b g * l ^ (n - 1))) +
      (n * (n - 1)) • (g * (q a b * (C (β a) * C (β b))) * l ^ (n - 2)) := fun a b => by
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, h1, h1, map_nsmul, pderiv_mul, pderiv_C, h1,
      Nat.sub_sub]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ a, ∑ b, q a b * C (β a) * pderiv b g = ∑ a, ∑ b, q a b * C (β b) * pderiv a g := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hq]
  simp only [operator_apply, h, Finset.sum_add_distrib, evalRight_symbol, ← Finset.smul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, h2]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-! ### Powers of linear forms -/

/-- A linear map that vanishes on the powers of degree `n` of linear forms vanishes on all
homogeneous polynomials of degree `n`. -/
theorem eq_zero_of_forall_pow {n : ℕ} (L : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ)
    (hL : ∀ β : σ → ℂ, L ((∑ i, β i • X i) ^ n) = 0) {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous n) : L P = 0 := by
  classical
  ext t
  rw [coeff_zero]
  have hfin : {s : σ →₀ ℕ | s.degree = n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset fun e he => le_of_eq he
  let S := hfin.toFinset
  let φ : (σ →₀ ℕ) → ℂ := fun s => coeff t (L (monomial s 1))
  have hsum : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous n →
      coeff t (L p) = ∑ s ∈ S, coeff s p * φ s := by
    intro p hp
    have h1 : p = ∑ s ∈ S, coeff s p • monomial s (1 : ℂ) := by
      conv_lhs => rw [as_sum p]
      refine (Finset.sum_subset (fun s hs => ?_) fun s _ hs => ?_).trans
        (Finset.sum_congr rfl fun s _ => by rw [smul_monomial, smul_eq_mul, mul_one])
      · rw [Set.Finite.mem_toFinset]
        have := hp (mem_support_iff.1 hs)
        rw [Set.mem_ofPred_eq, ← this, Finsupp.degree_eq_weight_one]
        rfl
      · rw [notMem_support_iff.1 hs, monomial_zero]
    conv_lhs => rw [h1]
    rw [map_sum, coeff_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, coeff_smul, smul_eq_mul]
  have hlin : ∀ β : σ → ℂ, (∑ i, β i • X i : MvPolynomial σ ℂ).IsHomogeneous 1 := fun β =>
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C σ (β i)).mul (isHomogeneous_X ℂ i)
  have h0 : ∑ s ∈ S, monomial s ((s.multinomial : ℂ) * φ s) = 0 := by
    refine MvPolynomial.funext fun β => ?_
    have h1 := hsum _ (by simpa using (hlin β).pow n)
    rw [hL, coeff_zero] at h1
    rw [map_zero, map_sum, h1]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    rw [coeff_linearCombination_X_pow_of_fintype,
      if_pos (by simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hs), eval_monomial]
    ring
  rw [hsum P hP]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h1 := congrArg (coeff s) h0
  have h2 : s.multinomial ≠ 0 := by
    rw [Finsupp.multinomial_eq]
    exact (Nat.multinomial_pos _ _).ne'
  rw [coeff_sum, Finset.sum_eq_single s (fun i _ hij => by simp [coeff_monomial, hij])
    (fun h => absurd hs h), coeff_monomial, if_pos rfl, coeff_zero] at h1
  rw [(mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 h2), mul_zero]

/-! ### The commutator -/

/-- The identity of the brackets, contracted. -/
theorem operator_evalRight_symbol_sub {q q' r : σ → σ → MvPolynomial σ ℂ} {c : ℂ}
    (hq : ∀ a b, q a b = q b a) (hq' : ∀ a b, q' a b = q' b a) (hr : ∀ a b, r a b = r b a)
    (hqd : ∀ b, ∑ a, pderiv a (q a b) = 0) (hqd' : ∀ b, ∑ a, pderiv a (q' a b) = 0)
    (hrd : ∀ b, ∑ a, pderiv a (r a b) = 0) (hr2 : ∀ a b, (r a b).IsHomogeneous 2)
    (h : bracket (symbol q) (symbol q') = -(2 • (symbol r * pairing σ)) + c • pairing σ ^ 3)
    (β : σ → ℂ) :
    operator q (evalRight β (symbol q')) - operator q' (evalRight β (symbol q)) =
      -((Fintype.card σ + 4) • evalRight β (symbol r)) +
        (3 / 2 * (Fintype.card σ + 2) * c) • (∑ i, β i • X i) ^ 2 := by
  have h1 := sum_apply_bracket
    (fun a : σ => (pderiv (.inl a) : Derivation ℂ (MvPolynomial (σ ⊕ σ) ℂ) _))
    (fun a : σ => (pderiv (.inr a) : Derivation ℂ (MvPolynomial (σ ⊕ σ) ℂ) _))
    (fun a b f => pderiv_pderiv_swap _ _ f) (fun a b f => pderiv_pderiv_swap _ _ f)
    (fun a b f => pderiv_pderiv_swap _ _ f) (sum_pderiv_symbol hq hqd)
    (sum_pderiv_symbol hq' hqd')
  rw [← bracket, h] at h1
  simp only [map_add, map_neg, map_nsmul, Derivation.map_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, ← Finset.smul_sum] at h1
  rw [sum_pderiv_symbol_mul_pairing hr hrd hr2, sum_pderiv_pairing_pow] at h1
  have h2 : ∀ (q : σ → σ → MvPolynomial σ ℂ) e a,
      evalRight β (pderiv (.inl e) (pderiv (.inl a) (symbol q))) =
        pderiv e (pderiv a (evalRight β (symbol q))) := fun q e a => by
    rw [pderiv_evalRight_symbol, pderiv_inl_symbol, pderiv_evalRight_symbol]
  have h3 := congrArg (evalRight β) h1
  simp only [pderiv_inr_inr_symbol hq, pderiv_inr_inr_symbol hq', map_add, map_neg, map_sum,
    map_sub, map_mul, map_pow, map_nsmul, map_smul, h2, evalRight_rename,
    evalRight_pairing] at h3
  have h4 : (2 : MvPolynomial σ ℂ) ≠ 0 := two_ne_zero
  refine mul_left_cancel₀ h4 ?_
  simp only [operator_apply]
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub] at h3 ⊢
  simp only [nsmul_eq_mul] at h3 ⊢
  have h5 : ∑ e, ∑ a, ((2 : ℕ) : MvPolynomial σ ℂ) * q e a *
        pderiv e (pderiv a (evalRight β (symbol q'))) -
      ∑ e, ∑ a, pderiv e (pderiv a (evalRight β (symbol q))) * ((2 : ℕ) * q' e a) =
      ∑ e, ∑ a, 2 * (q e a * pderiv e (pderiv a (evalRight β (symbol q')))) -
      ∑ e, ∑ a, 2 * (q' e a * pderiv e (pderiv a (evalRight β (symbol q)))) := by
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_)
    · rw [Nat.cast_ofNat, mul_assoc]
    · rw [Nat.cast_ofNat, mul_left_comm, mul_comm (pderiv e _)]
  have h6 : C 2 * C (3 / 2 * ((Fintype.card σ : ℂ) + 2) * c) =
      (C c * (C 3 * (C (Fintype.card σ : ℂ) + C 2)) : MvPolynomial σ ℂ) := by
    rw [← C_mul, ← C_add, ← C_mul, ← C_mul]
    exact congrArg C (by ring)
  simp only [map_ofNat, map_natCast] at h6
  rw [← h5, ← h3, smul_eq_C_mul, smul_eq_C_mul]
  push_cast
  linear_combination -(∑ i, β i • X i : MvPolynomial σ ℂ) ^ 2 * h6

/-- The commutator on the power of degree `n` of a linear form `l`, from the two identities for
the values of the symbols. -/
theorem commutator_aux {A : Type*} [CommRing A] [Algebra ℂ A] (n N : ℕ)
    {u v S S' Q Q' R l : A} {c : ℂ}
    (h2 : u - v = -((N + 4) • R) + (3 / 2 * (N + 2) * c) • l ^ 2)
    (h4 : 2 * S - 2 * S' = -(2 * (R * l)) + c • l ^ 3) :
    (n * (n - 1)) • (u * l ^ (n - 2) + (2 * (n - 2)) • (S * l ^ (n - 2 - 1)) +
        ((n - 2) * (n - 2 - 1)) • (Q' * Q * l ^ (n - 2 - 2))) -
      (n * (n - 1)) • (v * l ^ (n - 2) + (2 * (n - 2)) • (S' * l ^ (n - 2 - 1)) +
        ((n - 2) * (n - 2 - 1)) • (Q * Q' * l ^ (n - 2 - 2))) +
      (2 * n + N) • ((n * (n - 1)) • (R * l ^ (n - 2))) -
      (n * (n - 1) * (3 / 2 * (N + 2) + (n - 2)) * c : ℂ) • l ^ n = 0 := by
  simp only [Algebra.smul_def, map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one]
    at h2 h4 ⊢
  rcases n with _ | _ | n
  · simp
  · simp
  have e1 : n + 1 + 1 - 1 = n + 1 := rfl
  have e2 : n + 1 + 1 - 2 = n := rfl
  rw [e1, e2]
  push_cast at h2 h4 ⊢
  rcases n with _ | n
  · norm_num at h2 h4 ⊢
    linear_combination 2 * h2
  · rw [Nat.add_sub_cancel]
    push_cast
    linear_combination (n + 1 + 1 + 1) * (n + 1 + 1) * l ^ (n + 1) * h2 +
      (n + 1 + 1 + 1) * (n + 1 + 1) * (n + 1) * l ^ n * h4

/-- **The commutator of two operators of second order**: if the Poisson bracket of the symbols of
`q` and `q'` is `-2 ⟨x, ξ⟩` times the symbol of `r`, up to a multiple of `⟨x, ξ⟩ ^ 3`, then on the
polynomials of degree `n` the commutator is a multiple of the operator of `r`, up to a number. -/
theorem commutator_operator {q q' r : σ → σ → MvPolynomial σ ℂ} {c : ℂ}
    (hq : ∀ a b, q a b = q b a) (hq' : ∀ a b, q' a b = q' b a) (hr : ∀ a b, r a b = r b a)
    (hqd : ∀ b, ∑ a, pderiv a (q a b) = 0) (hqd' : ∀ b, ∑ a, pderiv a (q' a b) = 0)
    (hrd : ∀ b, ∑ a, pderiv a (r a b) = 0) (hr2 : ∀ a b, (r a b).IsHomogeneous 2)
    (h : bracket (symbol q) (symbol q') = -(2 • (symbol r * pairing σ)) + c • pairing σ ^ 3)
    {n : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous n) :
    operator q (operator q' P) - operator q' (operator q P) =
      -((2 * n + Fintype.card σ) • operator r P) +
        (n * (n - 1) * (3 / 2 * (Fintype.card σ + 2) + (n - 2)) * c : ℂ) • P := by
  let L : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
    operator q ∘ₗ operator q' - operator q' ∘ₗ operator q +
      (2 * n + Fintype.card σ) • operator r -
        (n * (n - 1) * (3 / 2 * (Fintype.card σ + 2) + (n - 2)) * c : ℂ) • LinearMap.id
  have hL : L P = 0 := by
    refine eq_zero_of_forall_pow L (fun β => ?_) hP
    set l : MvPolynomial σ ℂ := ∑ i, β i • X i with hl
    have h1 : ∀ {q : σ → σ → MvPolynomial σ ℂ}, (∀ a b, q a b = q b a) → ∀ n,
        operator q (l ^ n) = (n * (n - 1)) • (evalRight β (symbol q) * l ^ (n - 2)) :=
      fun {q} hq n => by
        have := operator_mul_pow hq β 1 n
        rw [one_mul, ← hl] at this
        rw [this, operator_apply]
        simp
    have h2 := operator_evalRight_symbol_sub hq hq' hr hqd hqd' hrd hr2 h β
    have h3 := congrArg (evalRight β) h
    simp only [bracket, map_sum, map_sub, map_mul, pderiv_inr_symbol hq, pderiv_inr_symbol hq',
      map_nsmul, evalRight_rename, evalRight_inr, ← pderiv_evalRight_symbol, map_add, map_neg,
      map_smul, map_pow, evalRight_pairing, ← hl] at h3
    set Q := evalRight β (symbol q)
    set Q' := evalRight β (symbol q')
    set R := evalRight β (symbol r)
    set S := ∑ a, (∑ b, q a b * C (β b)) * pderiv a Q' with hS
    set S' := ∑ a, (∑ b, q' a b * C (β b)) * pderiv a Q with hS'
    have h4 : 2 * S - 2 * S' = -(2 * (R * l)) + C c * l ^ 3 := by
      simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_C_mul] at h3
      rw [← h3, hS, hS', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [L, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [h1 hq, h1 hq', h1 hr, map_nsmul, map_nsmul, operator_mul_pow hq, operator_mul_pow hq']
    rw [← smul_eq_C_mul] at h4
    exact commutator_aux n (Fintype.card σ) h2 h4
  simp only [L, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at hL
  rw [sub_eq_zero] at hL
  rw [← hL]
  abel

end SecondOrder

end FurtherTheory.Faithful
