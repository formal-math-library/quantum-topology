import Canon.Lemmas.Homfly.SymmetricColoured.TorusTwoMoments
import Canon.Published2.SymmetricHomfly.Recursion

/-!
# The coefficients of the recursion of the trefoil

The recursion of the HOMFLY-PT invariants of the trefoil coloured by the symmetric powers is a
polynomial of degree two in the shift, with coefficients that are polynomials in `a`, `q` and `x`.
The proofs take the values of the coefficients at arbitrary `a`, `q` and `x`, without the common
factor `a` of the first and the last one.

## Main results

* `coeff_zero_trefoilRecursion`, `coeff_one_trefoilRecursion`, `coeff_two_trefoilRecursion`: the
  coefficients of the official recursion.
-/

open Polynomial

namespace Published2.Links.SymmetricHomfly

open Homfly.SymColour Published2.SymmetricHomfly

variable {R : Type*} [CommRing R] (a q : R)

/-- The coefficient without shift of the official recursion of the trefoil is `a` times the one of
the proofs. -/
theorem coeff_zero_trefoilRecursion :
    (trefoilRecursion a q).coeff 0 = C a * trefoilC₀ (C a) (C q) X := by
  simp only [trefoilRecursion, trefoilC₀, coeff_add, coeff_sub, coeff_C_mul, coeff_C_zero,
    coeff_X_zero, coeff_X_pow, mul_zero]
  norm_num
  ring

/-- **The middle coefficient**: the coefficient of the single shift in the official recursion of the
trefoil is the one of the proofs, `Homfly.SymColour.trefoilC₁`. -/
theorem coeff_one_trefoilRecursion :
    (trefoilRecursion a q).coeff 1 = trefoilC₁ (C a) (C q) X := by
  simp only [trefoilRecursion, trefoilC₁, coeff_add, coeff_sub, coeff_C_mul, coeff_C_succ,
    coeff_X_one, coeff_X_pow]
  norm_num
  ring

/-- The coefficient of the double shift in the official recursion of the trefoil is `a` times the
one of the proofs. -/
theorem coeff_two_trefoilRecursion :
    (trefoilRecursion a q).coeff 2 = C a * trefoilC₂ (C a) (C q) X := by
  simp only [trefoilRecursion, trefoilC₂, coeff_add, coeff_sub, coeff_C_mul, coeff_C_succ,
    coeff_X_pow, coeff_X]
  norm_num
  ring

end Published2.Links.SymmetricHomfly
