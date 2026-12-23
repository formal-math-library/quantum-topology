/-
The Magnus expansion over a ring from the Magnus expansion over the integers.
-/
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Coefficients of the Magnus expansion over a ring

The coefficients of the Magnus expansion over any commutative ring are the images of the integer
coefficients.

## Main results

* `FreeGroup.wordCoeffL_magnus_intCast`: the coefficients.
-/

open GradedCompletion

namespace FreeGroup

universe u

variable (R : Type u) [CommRing R] {X : Type*}

/-- The coefficient on a word of length `d` of the Magnus expansion of the inverse of a generator
`x` is `(-1) ^ d` if the word is `x ⋯ x` and zero otherwise. -/
theorem wordCoeffL_magnus_of_inv (x : X) (w : FreeMonoid X)
    [Decidable (FreeMonoid.of x ^ w.length = w)] :
    FreeAlgebra.wordCoeffL R w
        (magnus R X (of x)⁻¹ : GradedCompletion (FreeAlgebra.gradedPart R X)) =
      if FreeMonoid.of x ^ w.length = w then (-1) ^ w.length else 0 := by
  classical
  have e : (-FreeAlgebra.ι R x) ^ w.length = ((-1 : R) ^ w.length) •
      FreeAlgebra.basisFreeMonoid R X (FreeMonoid.of x ^ w.length) := by
    rw [FreeAlgebra.basisFreeMonoid_apply, map_pow, FreeMonoid.lift_eval_of, ← smul_pow,
      neg_one_smul]
  rw [FreeAlgebra.wordCoeffL_apply_of_length rfl, component_magnus_of_inv, e, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- The coefficient of the Magnus expansion over `R` on a word is the image of the coefficient of
the expansion over the integers. -/
theorem wordCoeffL_magnus_intCast (g : FreeGroup X) (w : FreeMonoid X) :
    FreeAlgebra.wordCoeffL R w (magnus R X g : GradedCompletion (FreeAlgebra.gradedPart R X)) =
      ((FreeAlgebra.wordCoeffL ℤ w
        (magnus ℤ X g : GradedCompletion (FreeAlgebra.gradedPart ℤ X)) : ℤ) : R) := by
  classical
  induction g using FreeGroup.induction_on generalizing w with
  | C1 =>
    rw [_root_.map_one, _root_.map_one, Units.val_one, Units.val_one,
      FreeAlgebra.wordCoeffL_one, FreeAlgebra.wordCoeffL_one, Int.cast_ite, Int.cast_one,
      Int.cast_zero]
  | of x =>
    rw [magnus_of, magnus_of, map_add, map_add, Int.cast_add, FreeAlgebra.wordCoeffL_one,
      FreeAlgebra.wordCoeffL_one, FreeAlgebra.wordCoeffL_magnusVar,
      FreeAlgebra.wordCoeffL_magnusVar]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  | mul a b ha hb =>
    rw [_root_.map_mul, _root_.map_mul, Units.val_mul, Units.val_mul,
      FreeAlgebra.wordCoeffL_mul, FreeAlgebra.wordCoeffL_mul, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ha, hb, Int.cast_mul]
  | inv_of x _ =>
    rw [wordCoeffL_magnus_of_inv, wordCoeffL_magnus_of_inv]
    simp only [Int.cast_ite, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero]

end FreeGroup
