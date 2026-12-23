import Canon.Lemmas.Homfly.SymmetricColoured.SkewDivision
import Canon.Lemmas.QHolonomic.Relations

/-!
# Skew polynomials and the `q`-Weyl algebra

The proofs about recursions write an operator `∑ α_i(Q) E ^ i` as a polynomial in `E` with
polynomials in `Q` as coefficients, and multiply such polynomials by `Homfly.SymColour.shiftMul` and
`Homfly.SymColour.skewMul`.  The polynomials are the normal forms of the elements of the official
`q`-Weyl algebra `QHolonomic.QWeylAlgebra` in one variable, and the two operations are its product.

## Main definitions

* `Published2.Links.QHolonomic.normalForm q`: the linear isomorphism of the polynomials with the
  `q`-Weyl algebra.

## Main results

* `Published2.Links.QHolonomic.normalForm_shiftMul`: `shiftMul q j` is the product with `E ^ j` on
  the left.
* `Published2.Links.QHolonomic.normalForm_skewMul`: `skewMul` is the product.
-/

noncomputable section

open Polynomial QHolonomic QHolonomic.QWeylAlgebra Homfly.SymColour

namespace Published2.Links.QHolonomic

variable {R : Type*} [CommRing R] (q : R)

/-- The basis `Q ^ a E ^ b` of the `q`-Weyl algebra in one variable. -/
def monomialBasis : Module.Basis (ℕ × ℕ) R (QWeylAlgebra R q Unit) :=
  .mk (linearIndependent_Q_pow_mul_E_pow q ()) (span_Q_pow_mul_E_pow (q := q) (ι := Unit)).ge

/-- The operator `∑ α_i(Q) E ^ i` of a polynomial `∑ α_i X ^ i`. -/
def operator : R[X][X] →ₗ[R] QWeylAlgebra R q Unit :=
  lsum fun i => (LinearMap.mulRight R (E q () ^ i)).comp (aeval (Q q ())).toLinearMap

/-- The operator of a monomial. -/
theorem operator_monomial (i : ℕ) (a : R[X]) :
    operator q (monomial i a) = aeval (Q q ()) a * E q () ^ i := by
  rw [operator, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

/-- **The normal form.**  The polynomials in `E` with polynomials in `Q` as coefficients are the
elements of the `q`-Weyl algebra in one variable. -/
def normalForm : R[X][X] ≃ₗ[R] QWeylAlgebra R q Unit :=
  .ofLinearMap (operator q) ((monomialBasis q).constr R fun p => monomial p.2 (monomial p.1 1))
    ((monomialBasis q).ext fun p => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, operator_monomial, aeval_monomial,
        map_one, one_mul, monomialBasis, Module.Basis.mk_apply, LinearMap.id_apply])
    (LinearMap.ext fun α => by
      induction α using Polynomial.induction_on' with
      | add α β hα hβ => rw [map_add, hα, hβ, map_add]
      | monomial i a =>
        induction a using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
        | monomial j c =>
          have h : aeval (Q q ()) (monomial j c) * E q () ^ i = c • monomialBasis q (j, i) := by
            rw [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, monomialBasis,
              Module.Basis.mk_apply]
          rw [LinearMap.comp_apply, operator_monomial, h, map_smul, Module.Basis.constr_basis,
            smul_monomial, smul_monomial, smul_eq_mul, mul_one, LinearMap.id_apply])

/-- The normal form of a monomial: `a X ^ i` stands for `a(Q) E ^ i`. -/
theorem normalForm_monomial (i : ℕ) (a : R[X]) :
    normalForm q (monomial i a) = aeval (Q q ()) a * E q () ^ i :=
  operator_monomial q i a

/-- The shift `E ^ j` passes a polynomial in `Q` by the substitution `Q ↦ q ^ j Q`. -/
theorem E_pow_mul_aeval (j : ℕ) (a : R[X]) :
    E q () ^ j * aeval (Q q ()) a = aeval (Q q ()) (scaleVar (q ^ j) a) * E q () ^ j := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]
  | monomial n c =>
    have h : scaleVar (q ^ j) (monomial n c) = monomial n (c * q ^ (n * j)) := by
      show (monomial n c).comp (C (q ^ j) * X) = _
      rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
        ← pow_mul, mul_comm j n]
    rw [h, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm,
      E_pow_mul_Q_pow, smul_smul, smul_mul_assoc]

/-- **The shifted polynomial is the product with a power of the shift.**  For every element `q` of a
commutative ring, `shiftMul q j β` is the normal form of `E ^ j β`. -/
theorem normalForm_shiftMul (j : ℕ) (β : R[X][X]) :
    normalForm q (shiftMul q j β) = E q () ^ j * normalForm q β := by
  induction β using Polynomial.induction_on' with
  | add α β hα hβ =>
    rw [map_add, mul_add, ← hα, ← hβ, ← map_add, shiftMul, Polynomial.map_add, mul_add]
    rfl
  | monomial i a =>
    rw [shiftMul, map_monomial, X_pow_mul_monomial, normalForm_monomial, normalForm_monomial,
      ← mul_assoc, E_pow_mul_aeval, mul_assoc, ← pow_add, add_comm i j]

/-- The product with a polynomial in `Q` on the left is that of the coefficients. -/
theorem normalForm_C_mul (u : R[X]) (α : R[X][X]) :
    normalForm q (C u * α) = aeval (Q q ()) u * normalForm q α := by
  induction α using Polynomial.induction_on' with
  | add α β hα hβ => rw [mul_add, map_add, map_add, mul_add, hα, hβ]
  | monomial i a =>
    rw [C_mul_monomial, normalForm_monomial, normalForm_monomial, map_mul, mul_assoc]

/-- **The skew product is the product of the `q`-Weyl algebra.**  For every element `q` of a
commutative ring, `skewMul q N δ β` is the normal form of the product of the operator
`∑ δ_j(Q) E ^ j`, `j < N`, with the operator of `β`. -/
theorem normalForm_skewMul (N : ℕ) (δ : ℕ → R[X]) (β : R[X][X]) :
    normalForm q (skewMul q N δ β) =
      normalForm q (∑ j ∈ Finset.range N, monomial j (δ j)) * normalForm q β := by
  rw [skewMul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [normalForm_C_mul, normalForm_shiftMul, normalForm_monomial, mul_assoc]

end Published2.Links.QHolonomic
