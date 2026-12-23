import Canon.KhovanovRozansky.Upsilon
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The telescoping quotients through Mathlib

The helpers of `KhovanovRozansky.upsilon` give the polynomial `h` that writes a power sum of three
variables in their elementary symmetric polynomials by Newton's recursion, and its three
telescoping difference quotients. This file relates them to Mathlib: `h` is the preimage of the
power sum under the isomorphism `MvPolynomial.esymmAlgEquiv` of the fundamental theorem of
symmetric polynomials, and the quotients are `Polynomial.evalSubFactor` of the polynomials in one
variable obtained from `h` by substitution.
-/

namespace KhovanovRozansky

open MvPolynomial

/-- The three elementary symmetric polynomials of the variables `x₁, x₂, x₃` are Mathlib's
`MvPolynomial.esymm` of the degrees `1`, `2`, `3`. -/
theorem upsilon.esymm_eq_esymm (i : Fin 3) :
    upsilon.esymm (X 0 : MvPolynomial (Fin 3) ℚ) (X 1) (X 2) i
      = MvPolynomial.esymm (Fin 3) ℚ ((i : ℕ) + 1) := by
  fin_cases i
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 1
    rw [MvPolynomial.esymm_one, Fin.sum_univ_three]
    rfl
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 2
    have e : Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
        = {{0, 1}, {0, 2}, {1, 2}} := by decide
    rw [MvPolynomial.esymm, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton]
    simp [upsilon.esymm, add_assoc]
  · show _ = MvPolynomial.esymm (Fin 3) ℚ 3
    have e : Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) = {{0, 1, 2}} := by decide
    rw [MvPolynomial.esymm, e, Finset.sum_singleton, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [upsilon.esymm, mul_assoc]

/-- The value of the polynomial `h` of exponent `k`, taken in three variables, at three elements
of a commutative `ℚ`-algebra. -/
theorem upsilon.aeval_powerSum {A : Type*} [CommRing A] [Algebra ℚ A] (k : ℕ) (c : Fin 3 → A) :
    aeval c (upsilon.powerSum k (X 0) (X 1) (X 2) : MvPolynomial (Fin 3) ℚ)
      = upsilon.powerSum k (c 0) (c 1) (c 2) := by
  have e := upsilon.map_powerSum
    (aeval c : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] A).toRingHom k (X 0) (X 1) (X 2)
  simpa using e

/-- The polynomial `h` of exponent `k` is the power sum `x₁ᵏ + x₂ᵏ + x₃ᵏ` written in the
elementary symmetric polynomials by the fundamental theorem of symmetric polynomials. -/
theorem upsilon.esymmAlgEquiv_symm_psum (k : ℕ) :
    (esymmAlgEquiv (Fin 3) ℚ (Fintype.card_fin 3)).symm
        ⟨psum (Fin 3) ℚ k, psum_isSymmetric (Fin 3) ℚ k⟩
      = upsilon.powerSum k (X 0) (X 1) (X 2) := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  show psum (Fin 3) ℚ k
    = ((esymmAlgHom (Fin 3) ℚ 3 (upsilon.powerSum k (X 0) (X 1) (X 2))
      : symmetricSubalgebra (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ)
  rw [esymmAlgHom_apply, upsilon.aeval_powerSum, ← upsilon.esymm_eq_esymm 0,
    ← upsilon.esymm_eq_esymm 1, ← upsilon.esymm_eq_esymm 2, upsilon.powerSum_esymm, psum,
    Fin.sum_univ_three]

/-- The value at `x` of a polynomial in one variable obtained from a polynomial in three
variables by substitution. -/
theorem upsilon.eval_aeval {A : Type*} [CommRing A] [Algebra ℚ A] (p : MvPolynomial (Fin 3) ℚ)
    (g : Fin 3 → Polynomial A) (x : A) :
    (aeval g p).eval x = aeval (fun i => (g i).eval x) p := by
  have e := comp_aeval_apply g ((Polynomial.aeval x).restrictScalars ℚ) p
  simpa using e

/-- The defining equation of Mathlib's quotient `Polynomial.evalSubFactor` for a polynomial in
one variable obtained from a polynomial in three variables by substitution. -/
theorem upsilon.evalSubFactor_aeval_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : MvPolynomial (Fin 3) ℚ) (g : Fin 3 → Polynomial A) (x y : A) :
    (Polynomial.evalSubFactor (aeval g p) x y).val * (x - y)
      = aeval (fun i => (g i).eval x) p - aeval (fun i => (g i).eval y) p := by
  rw [← (Polynomial.evalSubFactor _ _ _).2, upsilon.eval_aeval, upsilon.eval_aeval]

/-- The telescoping quotients of `h` between two points, through Mathlib's
`Polynomial.evalSubFactor` and the substitution into `h` taken in three variables. -/
theorem upsilon.quot_eq_evalSubFactor_aeval {A : Type*} [CommRing A] [Algebra ℚ A] (k : ℕ)
    (a b : Fin 3 → A) :
    upsilon.quot k a b
      = ![(Polynomial.evalSubFactor
            (aeval ![Polynomial.X, Polynomial.C (a 1), Polynomial.C (a 2)]
              (upsilon.powerSum k (X 0) (X 1) (X 2) : MvPolynomial (Fin 3) ℚ)) (a 0) (b 0)).val,
          (Polynomial.evalSubFactor
            (aeval ![Polynomial.C (b 0), Polynomial.X, Polynomial.C (a 2)]
              (upsilon.powerSum k (X 0) (X 1) (X 2) : MvPolynomial (Fin 3) ℚ)) (a 1) (b 1)).val,
          (Polynomial.evalSubFactor
            (aeval ![Polynomial.C (b 0), Polynomial.C (b 1), Polynomial.X]
              (upsilon.powerSum k (X 0) (X 1) (X 2) : MvPolynomial (Fin 3) ℚ)) (a 2) (b 2)).val] := by
  rw [upsilon.aeval_powerSum, upsilon.aeval_powerSum, upsilon.aeval_powerSum]
  rfl

/-- The defining equation of Mathlib's quotient for a polynomial in three variables with the
variable of the quotient in its first place. -/
theorem upsilon.evalSubFactor_aeval_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : MvPolynomial (Fin 3) ℚ) (x y b c : A) :
    (Polynomial.evalSubFactor
        (aeval ![Polynomial.X, Polynomial.C b, Polynomial.C c] p) x y).val * (x - y)
      = aeval ![x, b, c] p - aeval ![y, b, c] p := by
  rw [upsilon.evalSubFactor_aeval_mul]
  congr 3 <;> · funext i; fin_cases i <;> simp

/-- The defining equation of Mathlib's quotient for a polynomial in three variables with the
variable of the quotient in its second place. -/
theorem upsilon.evalSubFactor_aeval_one {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : MvPolynomial (Fin 3) ℚ) (a x y c : A) :
    (Polynomial.evalSubFactor
        (aeval ![Polynomial.C a, Polynomial.X, Polynomial.C c] p) x y).val * (x - y)
      = aeval ![a, x, c] p - aeval ![a, y, c] p := by
  rw [upsilon.evalSubFactor_aeval_mul]
  congr 3 <;> · funext i; fin_cases i <;> simp

/-- The defining equation of Mathlib's quotient for a polynomial in three variables with the
variable of the quotient in its third place. -/
theorem upsilon.evalSubFactor_aeval_two {A : Type*} [CommRing A] [Algebra ℚ A]
    (p : MvPolynomial (Fin 3) ℚ) (a b x y : A) :
    (Polynomial.evalSubFactor
        (aeval ![Polynomial.C a, Polynomial.C b, Polynomial.X] p) x y).val * (x - y)
      = aeval ![a, b, x] p - aeval ![a, b, y] p := by
  rw [upsilon.evalSubFactor_aeval_mul]
  congr 3 <;> · funext i; fin_cases i <;> simp

/-- The polynomials `vᵢ` of the Koszul factorization `Υ` through Mathlib: for the family `s` of
the elementary symmetric polynomials of `x₁, x₂, x₃` and of `x₄, x₅, x₆` and the polynomial `h`
given by the fundamental theorem of symmetric polynomials, they are the quotients
`Polynomial.evalSubFactor` of `h(T, s₂, s₃)` between `s₁` and `s₄`, of `h(s₄, T, s₃)` between
`s₂` and `s₅` and of `h(s₄, s₅, T)` between `s₃` and `s₆`. -/
theorem upsilon.v_eq_evalSubFactor (n : ℕ) (s : Fin 6 → MvPolynomial (Fin 6) ℚ)
    (hs : s = ![X 0 + X 1 + X 2, X 0 * X 1 + X 0 * X 2 + X 1 * X 2, X 0 * X 1 * X 2,
      X 3 + X 4 + X 5, X 3 * X 4 + X 3 * X 5 + X 4 * X 5, X 3 * X 4 * X 5]) :
    upsilon.v n
      = ![(Polynomial.evalSubFactor
            (aeval ![Polynomial.X, Polynomial.C (s 1), Polynomial.C (s 2)]
              ((esymmAlgEquiv (Fin 3) ℚ (Fintype.card_fin 3)).symm
                ⟨psum (Fin 3) ℚ (n + 1), psum_isSymmetric (Fin 3) ℚ (n + 1)⟩)) (s 0) (s 3)).val,
          (Polynomial.evalSubFactor
            (aeval ![Polynomial.C (s 3), Polynomial.X, Polynomial.C (s 2)]
              ((esymmAlgEquiv (Fin 3) ℚ (Fintype.card_fin 3)).symm
                ⟨psum (Fin 3) ℚ (n + 1), psum_isSymmetric (Fin 3) ℚ (n + 1)⟩)) (s 1) (s 4)).val,
          (Polynomial.evalSubFactor
            (aeval ![Polynomial.C (s 3), Polynomial.C (s 4), Polynomial.X]
              ((esymmAlgEquiv (Fin 3) ℚ (Fintype.card_fin 3)).symm
                ⟨psum (Fin 3) ℚ (n + 1), psum_isSymmetric (Fin 3) ℚ (n + 1)⟩)) (s 2) (s 5)).val] := by
  have ha : upsilon.esymm (X 0 : MvPolynomial (Fin 6) ℚ) (X 1) (X 2) = ![s 0, s 1, s 2] := by
    rw [hs]
    simp [upsilon.esymm]
  have hb : upsilon.esymm (X 3 : MvPolynomial (Fin 6) ℚ) (X 4) (X 5) = ![s 3, s 4, s 5] := by
    rw [hs]
    simp [upsilon.esymm]
  have hv : upsilon.v n = upsilon.quot (n + 1) (upsilon.esymm (X 0) (X 1) (X 2))
      (upsilon.esymm (X 3) (X 4) (X 5)) := rfl
  rw [hv, ha, hb, upsilon.quot_eq_evalSubFactor_aeval, upsilon.esymmAlgEquiv_symm_psum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end KhovanovRozansky
