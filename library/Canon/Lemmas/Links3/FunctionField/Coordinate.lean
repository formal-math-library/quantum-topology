/-
The order of the coefficient of a differential does not depend on the coordinate.
-/
import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Coordinates at a place

* `Published3.FunctionField.isCurveField_ratFunc`: the field of rational functions in one variable.
* `Published3.FunctionField.ord_eq_of_smul_D_eq`: if `f dt = g ds` for elements `t`, `s` of order
  one at a place, then `f` and `g` have the same order there.
-/

namespace Published3.FunctionField

open AlgebraicSet CurveField KaehlerDifferential Polynomial

/-- The field of rational functions is finitely generated of transcendence degree one. -/
theorem isCurveField_ratFunc (k : Type*) [Field k] : IsCurveField k (RatFunc k) where
  toEssFiniteType :=
    have := Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
    Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  trdeg_eq_one := by
    have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors k[X])
    rw [← trdeg_add_eq k k[X] (A := RatFunc k), Polynomial.trdeg_of_isDomain, trdeg_eq_zero,
      add_zero]

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The order of the coefficient of a differential does not depend on the coordinate. -/
theorem ord_eq_of_smul_D_eq {x : Place k K} {t s f g : K} (ht : x.ord t = 1) (hs : x.ord s = 1)
    (h : f • D k K t = g • D k K s) : x.ord f = x.ord g := by
  have key : ∀ {t s f g : K}, x.ord t = 1 → x.ord s = 1 → f • D k K t = g • D k K s → f ≠ 0 →
      g ≠ 0 ∧ x.ord f ≤ x.ord g := by
    intro t s f g ht hs h hf
    have hg : g ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h
      exact (smul_ne_zero hf (D_ne_zero_of_ord_eq_one x ht)) h
    refine ⟨hg, ?_⟩
    have h1 := (smul_D_mem_regularForms_iff x ht (f⁻¹ * f)).2 (by
      rw [inv_mul_cancel₀ hf]
      exact one_mem x.ring)
    rw [← smul_smul, h, smul_smul, smul_D_mem_regularForms_iff x hs, ← Place.ord_nonneg_iff,
      Place.ord_mul x (inv_ne_zero hf) hg, Place.ord_inv] at h1
    omega
  rcases eq_or_ne f 0 with rfl | hf
  · rcases eq_or_ne g 0 with rfl | hg
    · rfl
    · exact absurd rfl (key hs ht h.symm hg).1
  · obtain ⟨hg, h1⟩ := key ht hs h hf
    exact le_antisymm h1 (key hs ht h.symm hg).2

end Published3.FunctionField
