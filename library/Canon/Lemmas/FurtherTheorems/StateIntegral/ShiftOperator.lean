/-
Polynomials in the shifts of a lattice as operators on functions.
-/
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomials in the shifts of a lattice

The q-difference equations of a state integral are written with polynomials in the shifts
`E_j : l_j ↦ l_j + 1` of its integer parameters.

## Main definitions

* `FurtherTheorems.StateIntegral.shiftOperator`: these operators.

## Main results

* `FurtherTheorems.StateIntegral.shiftOperator_mul`: products of polynomials act one after the other.
* `FurtherTheorems.StateIntegral.shiftOperator_eq_eval`: the action on exponential functions.
-/

open MvPolynomial

namespace FurtherTheorems.StateIntegral

variable {ι K : Type*} [Field K]

/-- The polynomials in the shifts `E_j : l_j ↦ l_j + 1` as operators on the functions of `l`: the
linear map that takes `X ^ k` to `y ↦ (l ↦ y (l + k))`. -/
noncomputable def shiftOperator : MvPolynomial ι K →ₗ[K] Module.End K ((ι → ℤ) → K) :=
  (basisMonomials ι K).constr K fun k => LinearMap.funLeft K K fun l j => l j + k j

theorem shiftOperator_monomial (k : ι →₀ ℕ) (y : (ι → ℤ) → K) :
    shiftOperator (monomial k 1) y = fun l => y fun j => l j + k j := by
  have h := (basisMonomials ι K).constr_basis K
    (fun k : ι →₀ ℕ => LinearMap.funLeft K K fun (l : ι → ℤ) j => l j + k j) k
  rw [coe_basisMonomials] at h
  rw [shiftOperator, h]
  rfl

/-- Products of polynomials act one after the other. -/
theorem shiftOperator_mul (P Q : MvPolynomial ι K) :
    shiftOperator (P * Q) = shiftOperator P * shiftOperator Q := by
  have h : (LinearMap.mul K (MvPolynomial ι K)).compr₂ shiftOperator =
      (LinearMap.mul K (Module.End K ((ι → ℤ) → K))).compl₁₂ shiftOperator shiftOperator := by
    refine (basisMonomials ι K).ext fun k => (basisMonomials ι K).ext fun k' => ?_
    refine LinearMap.ext fun y => funext fun l => ?_
    simp only [coe_basisMonomials, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', monomial_mul, mul_one, Module.End.mul_apply, shiftOperator_monomial]
    exact congrArg y (funext fun j => by push_cast [Finsupp.add_apply]; ring)
  exact LinearMap.congr_fun₂ h P Q

@[simp] theorem shiftOperator_one : shiftOperator (1 : MvPolynomial ι K) = 1 := by
  refine LinearMap.ext fun y => ?_
  rw [← C_1, ← monomial_zero', shiftOperator_monomial]
  simp

@[simp] theorem shiftOperator_X [DecidableEq ι] (j : ι) (y : (ι → ℤ) → K) (l : ι → ℤ) :
    shiftOperator (X j) y l = y (l + Pi.single j 1) := by
  rw [X, shiftOperator_monomial]
  refine congrArg y (funext fun i => ?_)
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h.symm]

theorem shiftOperator_one_sub [DecidableEq ι] (c : K) (j : ι) (y : (ι → ℤ) → K) (l : ι → ℤ) :
    shiftOperator (1 - C c * X j) y l = y l - c * y (l + Pi.single j 1) := by
  rw [map_sub, ← smul_eq_C_mul, map_smul, shiftOperator_one]
  simp

/-- On a function that every shift multiplies by a constant, a polynomial in the shifts acts as its
value at these constants. -/
theorem shiftOperator_eq_eval [DecidableEq ι] {x : ι → K} {y : (ι → ℤ) → K}
    (h : ∀ l j, y (l + Pi.single j 1) = x j * y l) (P : MvPolynomial ι K) (l : ι → ℤ) :
    shiftOperator P y l = eval x P * y l := by
  induction P using MvPolynomial.induction_on generalizing l with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, shiftOperator_one]
    simp [smul_eval]
  | add P Q hP hQ => simp [hP, hQ, add_mul]
  | mul_X P j hP =>
    rw [mul_comm, shiftOperator_mul, Module.End.mul_apply, shiftOperator_X, hP, h]
    simp only [map_mul, eval_X]
    ring

end FurtherTheorems.StateIntegral
