/-
The factor of state integrals in front of the integral over the shapes.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShapeIntegral
import Canon.FurtherTheorems.NeumannZagierIntegral

/-!
# The prefactor of state integrals

The state integral with its prefactor is the integral over the shapes alone times a number that is
not zero.  As a function of `b` this number is a constant times a power of `b`, a rational power of
`exp (2 π i b²)` and one of `exp (-2 π i / b²)`.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.prefactor_ne_zero`
* `FurtherTheorems.NeumannZagierIntegral.hasStateIntegral_iff`
* `FurtherTheorems.NeumannZagierIntegral.exists_prefactor_eq`
-/

noncomputable section

open Complex

open scoped Matrix Real

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {s : ℂ}

/-- **The prefactor as a function of `b`.** -/
theorem exists_prefactor_eq (hB : D.B.det ≠ 0) : ∃ (c : ℂ) (x : ℚ), c ≠ 0 ∧ ∀ b : ℂ, b ≠ 0 →
    prefactor D b = c * b ^ (-3 : ℤ) *
      (exp (2 * π * I * b ^ 2 * x) * exp (-(2 * π * I) / b ^ 2 * (-x : ℚ))) := by
  have h (x y : ℂ) (hx : x ≠ 0) : x ^ y ≠ 0 := fun h => hx ((cpow_eq_zero_iff x y).1 h).1
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hB' : (D.B.det : ℂ) ≠ 0 := Int.cast_ne_zero.2 hB
  have hR : (2 * π * I) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (by simp)
  have hS : (2 * π : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (by simp)
  have hC : (8 * π ^ 3 / D.B.det : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := h _ _ (div_ne_zero (by simp) hB')
  set x : ℚ :=
    ((fun j => (D.f j : ℚ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun j => (D.ν j : ℚ)) / 8 with hx
  have hi : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = (D.B.map (Int.cast : ℤ → ℚ))⁻¹.map (Rat.cast) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : (D.B.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have := (Int.castRingHom ℚ).map_det D.B
      rw [RingHom.mapMatrix_apply] at this
      exact fun h0 => hB (Int.cast_injective (α := ℚ) ((this.trans h0).trans Int.cast_zero.symm))
    have h2 := congrArg (Matrix.map · (Rat.castHom ℂ))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1))
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    refine Eq.trans ?_ h2
    congr 1
  have hs : ((fun j => (D.f j : ℂ)) ⬝ᵥ (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) =
      8 * x := by
    rw [hi, hx]
    simp [dotProduct, Matrix.mulVec]
    ring
  refine ⟨(8 * π ^ 3 / D.B.det) ^ (1 / 2 : ℂ) / ((2 * π * I) ^ (1 / 2 : ℂ)) ^ 3 *
    ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))⁻¹ ^ Fintype.card ι * exp (4 * π * I * x), x,
    mul_ne_zero (mul_ne_zero (div_ne_zero hC (pow_ne_zero 3 hR)) (pow_ne_zero _ (inv_ne_zero
      (mul_ne_zero hS hR)))) (exp_ne_zero _), fun b hb => ?_⟩
  have e₁ : b / ((2 * π) ^ (1 / 2 : ℂ) * ((2 * π * I) ^ (1 / 2 : ℂ) * b)) =
      ((2 * π) ^ (1 / 2 : ℂ) * (2 * π * I) ^ (1 / 2 : ℂ))⁻¹ := by
    field_simp
  have e₂ : (π * I + 2 * π * I * b ^ 2 / 2) ^ 2 / (2 * (2 * π * I * b ^ 2)) * (8 * x) =
      4 * π * I * x + (2 * π * I * b ^ 2 * x + -(2 * π * I) / b ^ 2 * (-x : ℚ)) := by
    push_cast
    field_simp
    ring
  rw [prefactor, hs, e₁, e₂, exp_add, exp_add, mul_pow, zpow_neg]
  field_simp

/-- The prefactor is not zero. -/
theorem prefactor_ne_zero (hb : b ≠ 0) (hB : D.B.det ≠ 0) : prefactor D b ≠ 0 := by
  obtain ⟨c, x, hc, h⟩ := exists_prefactor_eq hB
  simp [h b hb, hc, hb]

/-- **The state integral with its prefactor** is the integral over the shapes alone, times the
prefactor. -/
theorem hasStateIntegral_iff : HasStateIntegral D b l m s ↔
    StateIntegral.HasShapeIntegral D b l m (s / prefactor D b) := by
  refine and_congr_right fun hb => and_congr_right fun hB => and_congr_right fun _ =>
    forall₂_congr fun θ _ => ?_
  rw [eq_div_iff (prefactor_ne_zero (fun h => by simp [h] at hb) hB), mul_comm]
  rfl

/-- Multiplication by the prefactor gives the state integral with its prefactor. -/
theorem hasStateIntegral_prefactor_mul_iff (hb : b ≠ 0) (hB : D.B.det ≠ 0) :
    HasStateIntegral D b l m (prefactor D b * s) ↔ StateIntegral.HasShapeIntegral D b l m s := by
  rw [hasStateIntegral_iff, mul_div_cancel_left₀ _ (prefactor_ne_zero hb hB)]

end FurtherTheorems.NeumannZagierIntegral

end
