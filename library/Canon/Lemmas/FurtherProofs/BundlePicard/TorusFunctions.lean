/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Functions on a complex torus

The Laurent polynomials in several variables are the algebraic functions on a complex torus.  They
are determined by their values, and a function without zeros is a monomial.

## Main definitions

* `TorusFunctions`: the Laurent polynomials in the coordinates of a torus.
* `TorusFunctions.evalAt`: their values at a point.

## Main results

* `TorusFunctions.eq_zero_of_forall`: the values determine a function.
* `TorusFunctions.exists_monomial`: **functions without zeros are monomials.**
-/

noncomputable section

open MvPolynomial

/-- The functions on a torus: the Laurent polynomials in its coordinates. -/
abbrev TorusFunctions (σ : Type) [Fintype σ] : Type :=
  Localization.Away (∏ i, X i : MvPolynomial σ ℂ)

namespace TorusFunctions

variable {σ : Type} [Fintype σ]

/-- The coordinates have no zero. -/
theorem isUnit_X (i : σ) : IsUnit (algebraMap (MvPolynomial σ ℂ) (TorusFunctions σ) (X i)) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit (∏ i, X i : MvPolynomial σ ℂ))

/-- The coordinates of a torus. -/
def coord (i : σ) : (TorusFunctions σ)ˣ := (isUnit_X i).unit

/-- The product of the coordinates is not zero. -/
theorem prod_X_ne_zero : (∏ i, X i : MvPolynomial σ ℂ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i

/-- Powers of the product of the coordinates have no zero on the torus. -/
theorem isUnit_aeval (y : σ → ℂˣ) (a : Submonoid.powers (∏ i, X i : MvPolynomial σ ℂ)) :
    IsUnit (aeval (fun i => (y i : ℂ)) (a : MvPolynomial σ ℂ)) := by
  obtain ⟨_, n, rfl⟩ := a
  simp only [map_pow, map_prod, aeval_X]
  exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (y i).ne_zero)).pow n

/-- The values of the functions on a torus at a point. -/
def evalAt (y : σ → ℂˣ) : TorusFunctions σ →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (∏ i, X i : MvPolynomial σ ℂ)) (isUnit_aeval y)

/-- The values of polynomials. -/
theorem evalAt_algebraMap (y : σ → ℂˣ) (a : MvPolynomial σ ℂ) :
    evalAt y (algebraMap _ _ a) = aeval (fun i => (y i : ℂ)) a :=
  IsLocalization.lift_eq _ a

/-- The values of the coordinates. -/
theorem evalAt_coord (y : σ → ℂˣ) (i : σ) : evalAt y (coord i) = y i := by
  rw [coord, IsUnit.unit_spec, evalAt_algebraMap, aeval_X]

/-- The values of the inverse coordinates. -/
theorem evalAt_coord_inv (y : σ → ℂˣ) (i : σ) :
    evalAt y (((coord i)⁻¹ : (TorusFunctions σ)ˣ) : TorusFunctions σ) = ((y i)⁻¹ : ℂˣ) := by
  have h : Units.map (evalAt y : TorusFunctions σ →* ℂ) (coord i) = y i :=
    Units.ext (evalAt_coord y i)
  rw [← h, ← map_inv]
  rfl

/-- Every complex point of the algebra of functions is a point of the torus. -/
theorem exists_eq_evalAt (f : TorusFunctions σ →ₐ[ℂ] ℂ) : ∃ y, f = evalAt y := by
  refine ⟨fun i => Units.map (f : TorusFunctions σ →* ℂ) (coord i), AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (∏ i, X i : MvPolynomial σ ℂ))
      (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_))⟩
  · exact (f.commutes c).trans ((evalAt _).commutes c).symm
  · exact (evalAt_coord (fun i => Units.map (f : TorusFunctions σ →* ℂ) (coord i)) i).symm

/-- A function with all values `0` is `0`. -/
theorem eq_zero_of_forall {r : TorusFunctions σ} (h : ∀ y, evalAt y r = 0) : r = 0 := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (∏ i, X i : MvPolynomial σ ℂ) r
  have ha0 : a * ∏ i, X i = 0 := MvPolynomial.funext fun y => by
    by_cases hy : ∀ i, y i ≠ 0
    · have h1 := congrArg (evalAt fun i => Units.mk0 (y i) (hy i)) ha
      rw [map_mul, h, zero_mul, evalAt_algebraMap] at h1
      rw [map_mul, map_zero]
      exact mul_eq_zero_of_left h1.symm _
    · obtain ⟨i, hi⟩ := not_forall_not.1 hy
      simp [Finset.prod_eq_zero (Finset.mem_univ i) hi]
  rw [(mul_eq_zero.1 ha0).resolve_right prod_X_ne_zero, map_zero] at ha
  exact (IsUnit.mul_left_eq_zero ((IsLocalization.Away.algebraMap_isUnit _).pow n)).1 ha

/-- **Functions without zeros on a torus** are monomials. -/
theorem exists_monomial (u : (TorusFunctions σ)ˣ) : ∃ (k : ℂˣ) (m : σ → ℤ), ∀ y,
    Units.map (evalAt y : TorusFunctions σ →* ℂ) u = k * ∏ i, y i ^ m i := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (∏ i, X i : MvPolynomial σ ℂ) (u : TorusFunctions σ)
  obtain ⟨n', b, hb⟩ := IsLocalization.Away.surj (∏ i, X i : MvPolynomial σ ℂ)
    (↑u⁻¹ : TorusFunctions σ)
  have hab : a * b = (∏ i, X i) ^ (n + n') := by
    refine IsLocalization.injective (TorusFunctions σ)
      (powers_le_nonZeroDivisors_of_noZeroDivisors prod_X_ne_zero) ?_
    rw [map_mul, ← ha, ← hb, mul_mul_mul_comm, Units.mul_inv, one_mul, map_pow, pow_add]
  have hm : (∏ i, X i : MvPolynomial σ ℂ) ^ (n + n') =
      monomial (Finsupp.equivFunOnFinite.symm fun _ => n + n') 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp [Finset.prod_pow]
  obtain ⟨m, k, -, hk, rfl⟩ := dvd_monomial_one_iff_exists.1 (hm ▸ Dvd.intro b hab)
  refine ⟨hk.unit, fun i => m i - n, fun y => ?_⟩
  have h1 := congrArg (evalAt y) ha
  rw [map_mul, map_pow, evalAt_algebraMap, evalAt_algebraMap, aeval_monomial,
    Finsupp.prod_fintype _ _ fun i => pow_zero _] at h1
  simp only [map_prod, aeval_X] at h1
  have h2 : Units.map (evalAt y : TorusFunctions σ →* ℂ) u * (∏ i, y i) ^ n =
      hk.unit * ∏ i, y i ^ m i := Units.ext (by simpa using h1)
  simp only [zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_pow]
  rw [← mul_assoc, ← h2, mul_inv_cancel_right]

end TorusFunctions
