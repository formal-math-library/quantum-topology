/-
Rescaled coordinates are algebraically independent.
-/
import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.PositiveAtlas

/-!
# Rescaled coordinates

## Main results

* `Published2.HoleGrading.charZero`: the field of rational functions has characteristic zero.
* `Published2.HoleGrading.algebraicIndependent_mul_coord`: multiples of the variables by non-zero
  rational numbers are algebraically independent.
-/

namespace Published2.HoleGrading

open FockGoncharov

/-- The field of rational functions has characteristic zero. -/
theorem charZero (E : Type*) : CharZero (FractionRing (MvPolynomial E ℤ)) :=
  ((algebraMap (MvPolynomial E ℤ) _).charZero_iff (IsFractionRing.injective _ _)).1 inferInstance

/-- If the variables of the field of rational functions are multiplied by non-zero rational numbers,
then they stay algebraically independent. -/
theorem algebraicIndependent_mul_coord {E : Type*} [Finite E] (u : E → ℚˣ) :
    AlgebraicIndependent ℤ fun e => ((u e : ℚ) : FractionRing (MvPolynomial E ℤ)) * coord e := by
  refine algebraicIndependent_of_isAlgebraic fun e => ?_
  set T : E → FractionRing (MvPolynomial E ℤ) := fun e => ((u e : ℚ) : _) * coord e
  have := charZero E
  have h : coord e = (((u e)⁻¹ : ℚˣ) : ℚ) * T e := by
    rw [← mul_assoc, ← Rat.cast_mul, Units.inv_mul, Rat.cast_one, one_mul]
  change IsAlgebraic _ (coord e)
  rw [h, Rat.cast_def, div_eq_mul_inv]
  exact ((isAlgebraic_intCast _).mul (isAlgebraic_natCast _).inv).mul (isAlgebraic_algebraMap
    (⟨T e, Algebra.subset_adjoin (Set.mem_range_self e)⟩ : Algebra.adjoin ℤ (Set.range T)))

end Published2.HoleGrading
