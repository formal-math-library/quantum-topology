/-
Polynomials as Laurent polynomials.
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomials among Laurent polynomials

An injective homomorphism on Laurent polynomials stays injective on integer polynomials.

## Main statements

* `FockGoncharov.injective_eval₂Hom`: evaluation at the coordinate characters is injective.
-/

open MvPolynomial

noncomputable section

namespace FockGoncharov

variable {I : Type}

/-- The Laurent polynomial of a polynomial, monomial by monomial, evaluated by a ring
homomorphism is the polynomial evaluated at the images of the coordinate characters. -/
theorem eval₂Hom_eq_comp_mapDomain {R : Type*} [CommRing R]
    (φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun i => φ (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) =
      φ.comp (AddMonoidAlgebra.mapDomainRingHom ℤ
        (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) : (I →₀ ℕ) →+ (I →₀ ℤ))) := by
  refine MvPolynomial.ringHom_ext (fun n => ?_) fun i => ?_
  · simp
  · rw [eval₂Hom_X', RingHom.comp_apply]
    congr 1
    show _ = AddMonoidAlgebra.mapDomain _
      (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : ℤ))
    rw [AddMonoidAlgebra.mapDomain_single]
    simp

/-- An injective homomorphism on Laurent polynomials stays injective on polynomials. -/
theorem injective_eval₂Hom {R : Type*} [CommRing R]
    {φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* R} (hφ : Function.Injective φ) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom R)
      fun i => φ (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) := by
  rw [eval₂Hom_eq_comp_mapDomain, RingHom.coe_comp]
  exact hφ.comp (AddMonoidAlgebra.mapDomain_injective
    (Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective))

end FockGoncharov
