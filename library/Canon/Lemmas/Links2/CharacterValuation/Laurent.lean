import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Canon.Lemmas.GroupTheory.BiOrder.MalcevNeumannField
import Canon.Published2.HughesFree

/-!
# Laurent polynomials in the field of Laurent series

The embedding of the rational Laurent polynomials in the field of Laurent series is strongly
Hughes-free.
-/

namespace Published2.CharacterValuation

open Group.BiOrder

/-- The embedding of the rational Laurent polynomials in the field of Laurent series. -/
noncomputable def laurent : MonoidAlgebra ℚ (Multiplicative ℤ) →+* Series (Multiplicative ℤ) ℚ :=
  (MonoidAlgebra.lift ℚ (Series (Multiplicative ℤ) ℚ) _ Series.ofGroup).toRingHom

theorem laurent_single (g : Multiplicative ℤ) (a : ℚ) :
    laurent (.single g a) = Series.single g a := by
  refine (MonoidAlgebra.lift_single Series.ofGroup g a).trans ?_
  rw [Rat.smul_def, ← map_ratCast (Series.constHom (G := Multiplicative ℤ) (K := ℚ))]
  change Series.single 1 _ * Series.single g 1 = _
  rw [Series.single_mul_single, one_mul, mul_one, Rat.cast_id]

theorem isStronglyHughesFree_laurent : HughesFree.IsStronglyHughesFree laurent := by
  have hle (H) : HughesFree.divisionClosure laurent H ≤ Series.subfield H := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← x.sum_coeff_single, Finsupp.sum, map_sum]
    refine sum_mem fun g hg b hb => ?_
    rw [laurent_single] at hb
    obtain rfl : b = g := by_contra fun h => hb (Series.coeff_single_of_ne _ h)
    exact hx hg
  refine fun H s a hs ha h => Series.eq_zero_of_sum_mul (H := H) (g := fun g => g)
    (fun g hg g' hg' hH => hs hg hg' (QuotientGroup.eq.2 hH)) (fun g hg => hle H (ha g hg)) ?_
  simpa only [laurent_single, Series.ofGroup_apply] using h

end Published2.CharacterValuation
