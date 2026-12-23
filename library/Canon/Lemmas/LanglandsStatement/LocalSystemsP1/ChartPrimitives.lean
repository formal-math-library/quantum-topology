/-
Primitives on the two kinds of charts of the projective line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartDeRham
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderClasses
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Primitives on the line and on the punctured line

In characteristic zero a derivation taking the coordinate to one has primitives on the polynomials,
and on the Laurent polynomials up to multiples of `T⁻¹`, whose coefficient is the residue.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_isPrimitive_polynomial`
* `LanglandsStatement.ProjectiveLine.exists_isPrimitive_laurent`
-/

noncomputable section

open Polynomial LanglandsStatement.ProjectiveLineDeRham
open scoped LaurentPolynomial

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k]

/-- On the line every element has a primitive. -/
theorem exists_isPrimitive_polynomial (D : Derivation k k[X] k[X]) (hD : D X = 1) :
    ∃ (P : k[X] →ₗ[k] k[X]) (c₀ : k[X] →ₗ[k] k), IsPrimitive D 0 P 0 c₀ := by
  let P : k[X] →ₗ[k] k[X] :=
    (Polynomial.basisMonomials k).constr k fun n ↦ monomial (n + 1) ((n + 1 : k)⁻¹)
  have hP : ∀ (n : ℕ) (c : k), P (monomial n c) = monomial (n + 1) (c * (n + 1 : k)⁻¹) :=
    fun n c ↦ by
      rw [show monomial n c = c • monomial n (1 : k) by rw [smul_monomial, smul_eq_mul, mul_one],
        map_smul, show monomial n (1 : k) = Polynomial.basisMonomials k n by
          simp [Polynomial.coe_basisMonomials],
        Module.Basis.constr_basis, smul_monomial, smul_eq_mul]
  have hD' : D = Polynomial.derivative' := Polynomial.derivation_ext (hD.trans (by simp))
  have hDm : ∀ (n : ℕ) (c : k), D (monomial n c) = monomial (n - 1) (c * n) := fun n c ↦ by
    rw [hD']
    exact derivative_monomial c n
  refine ⟨P, Polynomial.lcoeff k 0, fun a ↦ ?_, fun a ↦ rfl, fun a ↦ ?_⟩
  · rw [LinearMap.zero_apply, zero_smul, add_zero]
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [hP, hDm, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), mul_one]
  · induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_smul]
      conv_rhs => rw [← hp, ← hq]
      abel
    | monomial n c =>
      rw [hDm, Polynomial.lcoeff_apply, coeff_monomial]
      rcases n with - | n
      · simp [smul_eq_C_mul]
      · rw [if_neg (Nat.succ_ne_zero n), zero_smul, add_zero, Nat.add_sub_cancel, hP,
          Nat.cast_add, Nat.cast_one, mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n),
          mul_one]

/-- On the punctured line every element has a primitive up to its residue times `T⁻¹`. -/
theorem exists_isPrimitive_laurent (D : Derivation k k[T;T⁻¹] k[T;T⁻¹])
    (hD : D (LaurentPolynomial.T 1) = 1) :
    ∃ (P : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹]) (res c₀ : k[T;T⁻¹] →ₗ[k] k),
      IsPrimitive D (LaurentPolynomial.T (-1)) P res c₀ ∧
        res (LaurentPolynomial.T (-1)) = 1 := by
  let e : k[T;T⁻¹] ≃ₗ[k] (ℤ →₀ k) := AddMonoidAlgebra.coeffLinearEquiv k
  have heT : ∀ n : ℤ, e (LaurentPolynomial.T n) = Finsupp.single n 1 := fun n ↦ rfl
  have hDT : ∀ n : ℤ, D (LaurentPolynomial.T n) = n • LaurentPolynomial.T (n - 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [LaurentPolynomial.T_add, Derivation.leibniz, hD, ih, smul_eq_mul, smul_eq_mul, mul_one,
        mul_smul_comm, ← LaurentPolynomial.T_add, show (1 : ℤ) + ((n : ℤ) - 1) = n by omega,
        add_sub_cancel_right, add_smul, one_smul, add_comm]
    | pred n ih =>
      have h := congrArg D (LaurentPolynomial.T_add (R := k) (-(n : ℤ) - 1) 1)
      rw [sub_add_cancel, ih, Derivation.leibniz, hD, smul_eq_mul, smul_eq_mul, mul_one] at h
      have e' : LaurentPolynomial.T 1 * D (LaurentPolynomial.T (R := k) (-(n : ℤ) - 1)) =
          (-(n : ℤ) - 1) • LaurentPolynomial.T (-(n : ℤ) - 1) := by
        rw [sub_smul, one_smul, h]
        abel
      have h2 := congrArg (LaurentPolynomial.T (-1) * ·) e'
      simp only [← mul_assoc, mul_smul_comm, ← LaurentPolynomial.T_add] at h2
      rw [show (-1 : ℤ) + 1 = 0 from rfl, LaurentPolynomial.T_zero, one_mul] at h2
      rw [h2, show (-1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) - 1 - 1 by omega]
  have hDe : ∀ a, e (D a) = deriv k k (e a) := fun a ↦ by
    refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ D.toLinearMap)
      (g := deriv k k ∘ₗ e.toLinearMap) (AddMonoidAlgebra.lhom_ext' fun n ↦ LinearMap.ext_ring ?_) a
    show e (D (LaurentPolynomial.T n)) = deriv k k (e (LaurentPolynomial.T n))
    rw [hDT, map_zsmul, heT, heT]
    simp [ProjectiveLineDeRham.deriv]
  let prim : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k) :=
    { toFun := primitive k
      map_add' := fun a b ↦ Finsupp.ext fun i ↦ by simp [primitive_apply]
      map_smul' := fun c a ↦ Finsupp.ext fun i ↦ by
        simp only [RingHom.id_apply, Finsupp.smul_apply, primitive_apply, smul_eq_mul]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  let res : k[T;T⁻¹] →ₗ[k] k := Finsupp.lapply (-1) ∘ₗ e.toLinearMap
  have hres : res (LaurentPolynomial.T (-1)) = 1 := by simp [res, heT]
  refine ⟨e.symm.toLinearMap ∘ₗ prim ∘ₗ e.toLinearMap, res, Finsupp.lapply 0 ∘ₗ e.toLinearMap,
    ⟨fun a ↦ e.injective ?_, fun a ↦ ?_, fun a ↦ e.injective ?_⟩, hres⟩
  · rw [map_add, map_smul, hDe, heT, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.apply_symm_apply]
    ext j
    show deriv k k (primitive k (e a)) j + e a (-1) • (Finsupp.single (-1) (1 : k)) j = e a j
    rw [deriv_apply, primitive_apply, add_sub_cancel_right]
    by_cases hj : j + 1 = 0
    · rw [hj, zero_smul, show j = -1 by omega]
      simp
    · rw [Finsupp.single_eq_of_ne (show j ≠ -1 by omega), smul_zero, add_zero,
        ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hj), one_smul]
  · show e (D a) (-1) = 0
    rw [hDe, deriv_apply]
    simp
  · rw [map_add, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.apply_symm_apply, LinearEquiv.coe_coe, hDe, ← LaurentPolynomial.T_zero, heT]
    ext j
    show primitive k (deriv k k (e a)) j + e a 0 • (Finsupp.single (0 : ℤ) (1 : k)) j = e a j
    rw [primitive_apply, deriv_apply, sub_add_cancel]
    by_cases hj : j = 0
    · subst hj
      simp
    · rw [Finsupp.single_eq_of_ne hj, smul_zero, add_zero, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        inv_mul_cancel₀ (Int.cast_ne_zero.2 hj), one_smul]

end LanglandsStatement.ProjectiveLine

end
