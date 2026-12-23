import Canon.Lemmas.QHolonomic.Orthant.SkewPoly
import Canon.Published3.Algebra.SkewPolynomialRing

/-!
# Skew polynomial rings over a commutative ring

The proofs on `q`-holonomic functions build the skew polynomial ring of a commutative ring on the
polynomials of Mathlib, with a new product. It is isomorphic to the official skew polynomial ring,
and the isomorphism keeps the coefficients.

## Main definitions and results

* `equiv σ`: the isomorphism of rings.
* `coeff_equiv`, `equiv_C`, `equiv_X`: coefficients, constants and the variable.
* `coeff_mul_eq`: the twisted product of two polynomials is the official product.
-/

noncomputable section

open QHolonomic.Orthant (SkewPoly skewMul)

namespace Published3.Links.SkewPolynomialRing

open Published3.SkewPolynomialRing

variable {R : Type*} [CommRing R] (σ : R →+* R)

/-- The constants of the skew polynomial ring of the proofs, as a ring homomorphism. -/
def constants : R →+* SkewPoly R σ where
  toFun := SkewPoly.C σ
  map_one' := rfl
  map_mul' := SkewPoly.C_mul
  map_zero' := SkewPoly.C_zero
  map_add' := SkewPoly.C_add

/-- The homomorphism from the official ring that keeps the constants and the variable. -/
def ofOfficial : SkewPolynomialRing σ →+* SkewPoly R σ :=
  lift (constants σ) (SkewPoly.X σ) fun a => SkewPoly.ext <| by
    change (SkewPoly.X σ * SkewPoly.C σ a).toPoly = (SkewPoly.C σ (σ a) * SkewPoly.X σ).toPoly
    rw [SkewPoly.toPoly_X_mul, SkewPoly.toPoly_C_mul, SkewPoly.toPoly_C, SkewPoly.toPoly_X,
      Polynomial.map_C, mul_comm]

/-- The homomorphism keeps the constants. -/
theorem ofOfficial_C (a : R) : ofOfficial σ (C σ a) = SkewPoly.C σ a := lift_C _ _ _ a

/-- The homomorphism keeps the variable. -/
theorem ofOfficial_X : ofOfficial σ (X σ) = SkewPoly.X σ := lift_X _ _ _

/-- The homomorphism keeps monomials. -/
theorem ofOfficial_monomial (a : R) (n : ℕ) :
    ofOfficial σ (C σ a * X σ ^ n) = SkewPoly.C σ a * SkewPoly.X σ ^ n := by
  rw [map_mul, map_pow, ofOfficial_C, ofOfficial_X]

/-- The homomorphism keeps the coefficients. -/
theorem coeff_ofOfficial (p : SkewPolynomialRing σ) (n : ℕ) :
    (ofOfficial σ p).toPoly.coeff n = coeff p n := by
  let P (p : SkewPolynomialRing σ) : Prop := (ofOfficial σ p).toPoly.coeff n = coeff p n
  have hm (a : R) (k : ℕ) : P (C σ a * X σ ^ k) := by
    let := σ.iterateMulSemiringAction
    have h : coeff (C σ a * X σ ^ k) n = if k = n then a else 0 :=
      (congrArg (fun p => SkewPolynomial.coeff p n)
        (SkewPolynomial.C_mul_X_pow_eq_monomial (a := a) (n := k))).trans
          SkewPolynomial.coeff_monomial
    change (ofOfficial σ _).toPoly.coeff n = _
    rw [h, ofOfficial_monomial, SkewPoly.toPoly_C_mul_X_pow, Polynomial.coeff_monomial]
  have ha (p q : SkewPolynomialRing σ) (hp : P p) (hq : P q) : P (p + q) := by
    change (ofOfficial σ _).toPoly.coeff n = _
    rw [map_add, SkewPoly.toPoly_add, Polynomial.coeff_add, coeff_add, hp, hq]
  let := σ.iterateMulSemiringAction
  refine SkewPolynomial.induction (motive := P) p ?_ fun k a q _ _ hq => ?_
  · change (ofOfficial σ 0).toPoly.coeff n = coeff 0 n
    rw [map_zero]
    rfl
  · exact ha _ q ((SkewPolynomial.C_mul_X_pow_eq_monomial (a := a) (n := k)) ▸ hm a k) hq

/-- The homomorphism is bijective. -/
theorem ofOfficial_bijective : Function.Bijective (ofOfficial σ) := by
  constructor
  · intro p q h
    have h' (n : ℕ) : coeff p n = coeff q n := by
      rw [← coeff_ofOfficial, h, coeff_ofOfficial]
    exact SkewPolynomial.ext_iff.2 h'
  · intro p
    refine ⟨∑ i ∈ p.toPoly.support, C σ (p.toPoly.coeff i) * X σ ^ i, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => ofOfficial_monomial σ _ i).trans
      p.eq_sum_C_mul_X_pow.symm

/-- **The skew polynomial ring** of the proofs is isomorphic to the official one. -/
def equiv : SkewPoly R σ ≃+* SkewPolynomialRing σ :=
  (RingEquiv.ofBijective (ofOfficial σ) (ofOfficial_bijective σ)).symm

/-- The isomorphism keeps the coefficients. -/
theorem coeff_equiv (p : SkewPoly R σ) (n : ℕ) : coeff (equiv σ p) n = p.toPoly.coeff n := by
  rw [← coeff_ofOfficial]
  exact congrArg (fun p : SkewPoly R σ => p.toPoly.coeff n) ((equiv σ).symm_apply_apply p)

/-- **Constants.** The isomorphism sends the constants to the official constants. -/
theorem equiv_C (a : R) : equiv σ (SkewPoly.C σ a) = C σ a := by
  rw [← ofOfficial_C]
  exact (equiv σ).apply_symm_apply (C σ a)

/-- **The variable.** The isomorphism sends the variable to the official variable. -/
theorem equiv_X : equiv σ (SkewPoly.X σ) = X σ := by
  rw [← ofOfficial_X]
  exact (equiv σ).apply_symm_apply (X σ)

/-- **The product.** The twisted product of two polynomials has the coefficients of the official
product of the skew polynomials with their coefficients. -/
theorem coeff_mul_eq {p q : Polynomial R} {P Q : SkewPolynomialRing σ}
    (hP : ∀ n, coeff P n = p.coeff n) (hQ : ∀ n, coeff Q n = q.coeff n) (n : ℕ) :
    coeff (P * Q) n = (skewMul σ p q).coeff n := by
  rw [← coeff_ofOfficial, map_mul, SkewPoly.toPoly_mul]
  congr 2 <;> ext n
  · rw [coeff_ofOfficial, hP]
  · rw [coeff_ofOfficial, hQ]

end Published3.Links.SkewPolynomialRing
