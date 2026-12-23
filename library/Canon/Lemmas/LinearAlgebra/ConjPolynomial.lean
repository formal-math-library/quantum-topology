/-
Polynomials of endomorphisms that a linear equivalence relates.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomials of related endomorphisms

A linear equivalence that relates two endomorphisms relates their polynomials.

## Main results

* `LinearEquiv.conjAlgEquiv_aeval`: the polynomials are conjugate.
* `LinearEquiv.map_aeval_apply`: the same on vectors.
* `LinearEquiv.aeval_eq_neg_ofNat_iff`: the polynomials are the same negative integers.
-/

open Polynomial

namespace LinearEquiv

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (e : V ≃ₗ[R] W) {T : Module.End R V} {S : Module.End R W}

/-- The polynomials of two related endomorphisms are conjugate. -/
theorem conjAlgEquiv_aeval (h : ∀ v, e (T v) = S (e v)) (P : R[X]) :
    e.conjAlgEquiv R (aeval T P) = aeval S P := by
  have hS : e.conjAlgEquiv R T = S := LinearMap.ext fun w => by
    rw [conjAlgEquiv_apply_apply, h, e.apply_symm_apply]
  rw [← hS]
  exact (aeval_algHom_apply (e.conjAlgEquiv R).toAlgHom T P).symm

/-- An equivalence that relates two endomorphisms relates their polynomials. -/
theorem map_aeval_apply (h : ∀ v, e (T v) = S (e v)) (P : R[X]) (v : V) :
    e (aeval T P v) = aeval S P (e v) := by
  rw [← e.conjAlgEquiv_aeval h, conjAlgEquiv_apply_apply, e.symm_apply_apply]

/-- A polynomial is the same negative integer at two related endomorphisms. -/
theorem aeval_eq_neg_ofNat_iff (h : ∀ v, e (T v) = S (e v)) (P : R[X]) (n : ℕ) [n.AtLeastTwo] :
    aeval T P = -ofNat(n) ↔ aeval S P = -ofNat(n) := by
  rw [← e.conjAlgEquiv_aeval h, ← (e.conjAlgEquiv R).injective.eq_iff, map_neg, map_ofNat]

end LinearEquiv
