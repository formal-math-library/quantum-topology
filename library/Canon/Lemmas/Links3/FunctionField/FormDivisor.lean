/-
The order of a differential does not depend on the coordinate.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.Links3.FunctionField.Coordinate
import Canon.Published3.FunctionField.FormDivisor

/-!
# The order of a differential at a place

* `Published3.FunctionField.formOrder_smul_D`: the order of `f dt` is that of `f`.
* `Published3.FunctionField.formDivisor_apply`: a differential has finitely many zeros and poles.
* `Published3.FunctionField.formDivisor_eq`: its divisor is the one of the Riemann–Roch theorem.
-/

namespace Published3.FunctionField

open AlgebraicSet CurveField KaehlerDifferential

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The order of `f dt` at a place where `t` has order one is the order of `f`. -/
theorem formOrder_smul_D {x : Place k K} {t : K} (ht : x.ord t = 1) (f : K) :
    formOrder x (f • D k K t) = x.ord f := by
  have h : ∃ g s : K, x.ord s = 1 ∧ f • D k K t = g • D k K s := ⟨f, t, ht, rfl⟩
  rw [formOrder, dif_pos h]
  obtain ⟨hs, h'⟩ := h.choose_spec.choose_spec
  exact (ord_eq_of_smul_D_eq ht hs h').symm

variable [CharZero k]

/-- The order of a differential describes its multiples regular at the place. -/
theorem formOrder_eq (x : Place k K) (ω : Ω[K⁄k]) : formOrder x ω = CurveField.formOrder x ω := by
  obtain ⟨t, ht0, ht⟩ := exists_ord_eq_one x
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one x ht) ω
  rw [formOrder_smul_D ht]
  rcases eq_or_ne g 0 with rfl | hg
  · rw [zero_smul, CurveField.formOrder, dif_neg (not_not.2 rfl), Place.ord_zero]
  have hω := smul_ne_zero hg (D_ne_zero_of_ord_eq_one x ht)
  have key : ∀ n : ℤ, 0 ≤ n + x.ord g ↔ -CurveField.formOrder x (g • D k K t) ≤ n := fun n => by
    have hn : ord x (t ^ n) = n := by
      rw [ord_zpow, ht, mul_one]
    have h := smul_mem_regularForms_iff x hω (t ^ n)
    rw [smul_smul, smul_D_mem_regularForms_iff x ht, ← Place.ord_nonneg_iff,
      Place.ord_mul x (zpow_ne_zero n ht0) hg, show x.ord (t ^ n) = n from hn] at h
    rw [h, mem_ordGE, hn]
    exact or_iff_right (zpow_ne_zero n ht0)
  have h1 := (key (-x.ord g)).1 (by omega)
  have h2 := (key (-CurveField.formOrder x (g • D k K t))).2 le_rfl
  omega

/-- The coefficients of the divisor of a differential are its orders. -/
theorem formDivisor_apply (ω : Ω[K⁄k]) (x : Place k K) : formDivisor ω x = formOrder x ω := by
  have h : (Function.support fun x : Place k K => formOrder x ω).Finite := by
    rw [funext fun x => formOrder_eq x ω]
    exact finite_setOf_formOrder_ne_zero ω
  rw [formDivisor, dif_pos h]
  rfl

/-- The divisor of a differential is the one used for the Riemann–Roch theorem. -/
theorem formDivisor_eq (ω : Ω[K⁄k]) : formDivisor ω = CurveField.formDivisor ω :=
  Finsupp.ext fun x => (formDivisor_apply ω x).trans (formOrder_eq x ω)

end Published3.FunctionField
