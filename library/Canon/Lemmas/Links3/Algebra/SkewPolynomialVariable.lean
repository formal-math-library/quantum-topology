import Canon.Published3.Algebra.SkewPolynomialRing

/-!
# The variable of a skew polynomial ring

The variable `x` of the ring `R[x; σ]` satisfies `x a = σ(a) x`. So every right multiple of it is a
left multiple. The converse needs that `σ` is onto. The variable can always be cancelled on the
right, and on the left exactly if `σ` is injective.

## Main results

* `Published3.SkewPolynomialRing.exists_X_mul_eq`: a right multiple of the variable is a left
  multiple.
* `Published3.SkewPolynomialRing.exists_mul_X_eq`: the converse, if `σ` is onto.
* `Published3.SkewPolynomialRing.exists_C_add_mul_X_eq`: division by the variable.
* `Published3.SkewPolynomialRing.isRightRegular_X`,
  `Published3.SkewPolynomialRing.isLeftRegular_X_iff`: cancellation of the variable.
-/

namespace Published3.SkewPolynomialRing

variable {R : Type*} [Ring R] {σ : R →+* R}

/-- The coefficients of the product with the variable on the right. -/
theorem coeff_mul_X_succ (p : SkewPolynomialRing σ) (n : ℕ) :
    coeff (p * X σ) (n + 1) = coeff p n := by
  let := σ.iterateMulSemiringAction
  refine SkewPolynomial.induction (motive := fun p : SkewPolynomial R =>
    (p * SkewPolynomial.X).coeff (n + 1) = p.coeff n) p (by simp) fun m a f _ _ ih => ?_
  rw [add_mul, SkewPolynomial.monomial_mul_X, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add,
    ih, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
  simp only [add_left_inj]

/-- The coefficients of the product with the variable on the left. -/
theorem coeff_X_mul_succ (p : SkewPolynomialRing σ) (n : ℕ) :
    coeff (X σ * p) (n + 1) = σ (coeff p n) := by
  let := σ.iterateMulSemiringAction
  refine SkewPolynomial.induction (motive := fun p : SkewPolynomial R =>
    (SkewPolynomial.X * p).coeff (n + 1) = σ (p.coeff n)) p (by simp) fun m a f _ _ ih => ?_
  rw [mul_add, SkewPolynomial.X_mul_monomial, SkewPolynomial.coeff_add, SkewPolynomial.coeff_add,
    ih, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial, map_add, apply_ite σ,
    map_zero]
  simp only [add_left_inj]
  rfl

/-- A right multiple of the variable is a left multiple. -/
theorem exists_X_mul_eq (p : SkewPolynomialRing σ) : ∃ q, X σ * p = q * X σ :=
  letI := σ.iterateMulSemiringAction
  ⟨_, SkewPolynomial.X_mul⟩

/-- If the endomorphism of the coefficients is onto, a left multiple of the variable is a right
multiple. -/
theorem exists_mul_X_eq (h : Function.Surjective σ) (p : SkewPolynomialRing σ) :
    ∃ q, p * X σ = X σ * q := by
  let := σ.iterateMulSemiringAction
  have key (p : SkewPolynomial R) : ∃ q : SkewPolynomial R,
      p * SkewPolynomial.X = SkewPolynomial.X * q := by
    induction p using SkewPolynomial.induction with
    | h0 => exact ⟨0, by simp⟩
    | ha m a f _ _ ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨b, rfl⟩ := h a
      refine ⟨SkewPolynomial.monomial m b + q, ?_⟩
      rw [add_mul, mul_add, SkewPolynomial.monomial_mul_X, SkewPolynomial.X_mul_monomial, hq]
      rfl
  exact key p

/-- A skew polynomial is the sum of a constant and a left multiple of the variable. -/
theorem exists_C_add_mul_X_eq (p : SkewPolynomialRing σ) : ∃ a q, C σ a + q * X σ = p := by
  let := σ.iterateMulSemiringAction
  have key (p : SkewPolynomial R) : ∃ (a : R) (q : SkewPolynomial R),
      SkewPolynomial.C a + q * SkewPolynomial.X = p := by
    induction p using SkewPolynomial.induction with
    | h0 => exact ⟨0, 0, by rw [SkewPolynomial.C_0, zero_mul, add_zero]⟩
    | ha n r f _ _ ih =>
      obtain ⟨a, q, rfl⟩ := ih
      obtain _ | n := n
      · refine ⟨r + a, q, ?_⟩
        rw [SkewPolynomial.C_add, add_assoc, SkewPolynomial.monomial_zero_left]
      · refine ⟨a, SkewPolynomial.monomial n r + q, ?_⟩
        rw [add_mul, SkewPolynomial.monomial_mul_X, add_left_comm]
  exact key p

/-- The variable can be cancelled on the right. -/
theorem isRightRegular_X : IsRightRegular (X σ) := by
  intro p q h
  exact SkewPolynomial.ext_iff.2 fun n =>
    (coeff_mul_X_succ p n).symm.trans ((congrArg (coeff · (n + 1)) h).trans (coeff_mul_X_succ q n))

/-- The variable can be cancelled on the left exactly if the endomorphism of the coefficients is
injective. -/
theorem isLeftRegular_X_iff : IsLeftRegular (X σ) ↔ Function.Injective σ := by
  constructor
  · intro h a b hab
    have h1 : C σ a = C σ b := h (by simp only [X_mul_C, hab])
    exact SkewPolynomial.C_injective h1
  · intro h p q hpq
    exact SkewPolynomial.ext_iff.2 fun n => h <| (coeff_X_mul_succ p n).symm.trans
      ((congrArg (coeff · (n + 1)) hpq).trans (coeff_X_mul_succ q n))

end Published3.SkewPolynomialRing
