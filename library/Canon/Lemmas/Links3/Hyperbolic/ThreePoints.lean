/-
The action of PSL(2, C) on triples of points of the sphere.
-/
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction

/-!
# Three points of the Riemann sphere

## Main results

* `Hyperbolic.exists_smul_eq_of_injective`: a Möbius transformation takes three different points to
  three different points.
* `Hyperbolic.eq_of_smul_eq`: there is only one.
-/

namespace Hyperbolic

open scoped MatrixGroups OnePoint

attribute [local instance] sphereMoebiusAction

/-- Three different points are taken to `∞`, `0` and `1`. -/
theorem exists_smul_eq_normal {a : Fin 3 → OnePoint ℂ} (ha : Function.Injective a) :
    ∃ g : PSL(2, ℂ), ∀ i, g • a i =
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] : Fin 3 → OnePoint ℂ) i := by
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one ![a 0, a 1, a 2, a 1] (ha.ne (by decide))
    (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  refine ⟨(g : PSL(2, ℂ)), fun i => ?_⟩
  fin_cases i
  exacts [congrFun hg 0, congrFun hg 1, congrFun hg 2]

/-- Three different points are taken to three different points. -/
theorem exists_smul_eq_of_injective {a b : Fin 3 → OnePoint ℂ} (ha : Function.Injective a)
    (hb : Function.Injective b) : ∃ g : PSL(2, ℂ), ∀ i, g • a i = b i := by
  obtain ⟨g, hg⟩ := exists_smul_eq_normal ha
  obtain ⟨h, hh⟩ := exists_smul_eq_normal hb
  exact ⟨h⁻¹ * g, fun i => by rw [mul_smul, hg, ← hh, inv_smul_smul]⟩

/-- Only the identity fixes `∞`, `0` and `1`. -/
theorem eq_one_of_smul_normal {g : PSL(2, ℂ)} (h₀ : g • (∞ : OnePoint ℂ) = ∞)
    (h₁ : g • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h₂ : g • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) : g = 1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hc : A 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 (h₀ : A.toGL • (∞ : OnePoint ℂ) = ∞)
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have hd : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have key (z : ℂ) : A.toGL • (z : OnePoint ℂ) = ((A 0 0 * z + A 0 1) / A 1 1 : ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    change (if A 1 0 * z + A 1 1 = 0 then (∞ : OnePoint ℂ) else
      ((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ℂ)) = _
    rw [hc, zero_mul, zero_add, if_neg hd]
  have e₁ := OnePoint.coe_injective ((key 0).symm.trans h₁)
  have e₂ := OnePoint.coe_injective ((key 1).symm.trans h₂)
  rw [mul_zero, zero_add, div_eq_zero_iff, or_iff_left hd] at e₁
  rw [e₁, add_zero, mul_one, div_eq_one_iff_eq hd] at e₂
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  rw [e₂] at hdet
  refine ⟨A 1 1, by rw [Fintype.card_fin, sq, hdet], Matrix.ext fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hc, e₁, e₂]

/-- A Möbius transformation is determined by the images of three different points. -/
theorem eq_of_smul_eq {a : Fin 3 → OnePoint ℂ} (ha : Function.Injective a) {g h : PSL(2, ℂ)}
    (e : ∀ i, g • a i = h • a i) : g = h := by
  obtain ⟨k, hk⟩ := exists_smul_eq_normal ha
  have key (i : Fin 3) : (k * (h⁻¹ * g) * k⁻¹) • (k • a i) = k • a i := by
    rw [mul_smul, inv_smul_smul, mul_smul, mul_smul, e, inv_smul_smul]
  have h₀ := key 0
  have h₁ := key 1
  have h₂ := key 2
  rw [hk] at h₀ h₁ h₂
  have h' := eq_one_of_smul_normal h₀ h₁ h₂
  rw [mul_inv_eq_one, mul_eq_left, inv_mul_eq_one] at h'
  exact h'.symm

end Hyperbolic
