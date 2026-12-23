/-
Multiples of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Annihilator
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightAngleValues
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightDatum
import Canon.Lemmas.StateIntegral.FigureEightValue
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Multiples of the state integral of the figure-eight knot

A multiple of the state integral of the figure-eight knot by a function of `b` satisfies the same
linear q-difference equations in `l`, among them two of first order.  At `b = 1` the integral is not
zero.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.firstOrder_of_multiple`
* `FurtherTheorems.StateIntegral.FigureEight.exists_hasShapeIntegral_one`
* `FurtherTheorems.StateIntegral.FigureEight.sq_eq_of_mul_eq_neg`
-/

noncomputable section

open Complex

open scoped Matrix Real UpperHalfPlane

namespace FurtherTheorems.StateIntegral.FigureEight

/-- Multiples `H` of the state integral by a function `P` of `b` satisfy the two equations of first
order. -/
theorem firstOrder_of_multiple {H : ℂ → (Bool → ℤ) → (Bool → ℤ) → ℂ → Prop} {P : ℂ → ℂ}
    (hH : ∀ b l m v, H b l m v → ∃ u, HasShapeIntegral sourceDatum b l m u ∧ v = P b * u)
    (j : Bool) (τ : ℍ) (b : ℂ) (l m : Bool → ℤ) (v : Fin 3 → ℂ) (hb : b * b = τ)
    (hv : ∀ i, H b (l + ![0, Pi.single j 1, 1] i) m (v i)) :
    ∑ i, ![1, -1, 1] i * Function.Periodic.qParam 1 τ ^ ((![0, 0, 1] : Fin 3 → ℤ) i +
      (![0, 0, Pi.single j 1] : Fin 3 → Bool → ℤ) i ⬝ᵥ l) * v i = 0 := by
  choose u hu hu' using fun i => hH _ _ _ _ (hv i)
  have h := sum_eq_zero_of_forall (c := ![1, -1, 1]) (k := ![0, 0, 1])
    (e := ![0, 0, Pi.single j 1]) (s := ![0, Pi.single j 1, 1]) ⟨rfl, rfl, rfl⟩
    (fun z y hz hy l => ?_) (b := b) (by rw [pow_two, hb]; exact τ.im_pos) hu
  · have hq : Function.Periodic.qParam 1 τ = exp (2 * π * I * b ^ 2) := by
      simp [Function.Periodic.qParam, pow_two, hb]
    simp only [hq, hu', mul_left_comm _ (P b), ← Finset.mul_sum, h, mul_zero]
  · rw [← pair_eta l]
    have h₁ := hy.1 (l false) (l true)
    have h₂ := hy.2 (l false) (l true)
    have e : (1 : Bool → ℤ) = pair 1 1 := by
      funext j
      cases j <;> rfl
    cases j
    · simp [Fin.sum_univ_succ, single_false, pair_add, pair_dot, e, add_comm 1 (l false)]
      linear_combination h₁
    · simp [Fin.sum_univ_succ, single_true, pair_add, pair_dot, e, add_comm 1 (l true)]
      linear_combination h₂

/-- At `b = 1` the state integral of the figure-eight knot, without the factor that does not depend
on the shapes, is a non-zero multiple of that of Andersen and Kashaev. -/
theorem exists_hasShapeIntegral_one : ∃ v : ℂ, v ≠ 0 ∧
    HasShapeIntegral sourceDatum 1 0 0 v ∧
      StateIntegral.dilogRatioIntegral 1 (1 / 2) = -(exp (π * I / 4) / (4 * π ^ 2) * v) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := hasShapeIntegral_zero (D := sourceDatum) ⟨rfl, rfl, rfl⟩ one_pos one_half_pos
    (by norm_num)
  have e : StateIntegral.dilogRatioIntegral 1 (1 / 2) = _ :=
    StateIntegral.dilogRatioIntegral_eq one_pos one_half_pos (by norm_num)
  obtain ⟨r, hr, hr'⟩ :=
    StateIntegral.dilogRatioIntegral_one_pos (1 / 2) one_half_pos one_half_lt_one
  have hv : StateIntegral.value 1 2 1 (1 / 2) ≠ 0 := fun hv => by
    rw [hr', hv, mul_zero, ofReal_eq_zero] at e
    exact hr.ne' e
  rw [ofReal_one] at h e
  have key : exp (-(π * I * (1 ^ 2 + (1 ^ 2)⁻¹) / 12)) =
      -(exp (π * I / 4) * exp (-(π * (4 * (1 ^ 2 + (1 ^ 2)⁻¹) + 9) / 12 * I))) := by
    rw [← exp_add, ← exp_add_pi_mul_I]
    congr 1
    norm_num
    ring
  refine ⟨_, mul_ne_zero (mul_ne_zero (by simp) (exp_ne_zero _)) hv, h, e.trans ?_⟩
  rw [key]
  field_simp

/-- A factor that turns the state integral at `b = 1` into minus that of Andersen and Kashaev has
the square `i / (16 π⁴)`. -/
theorem sq_eq_of_mul_eq_neg {P : ℂ} (h : ∀ v, HasShapeIntegral sourceDatum 1 0 0 v →
    P * v = -StateIntegral.dilogRatioIntegral 1 (1 / 2)) : P ^ 2 = I / (16 * π ^ 4) := by
  obtain ⟨v, hv, hv', e⟩ := exists_hasShapeIntegral_one
  have h₁ : exp (π * I / 4) ^ 2 = I := by
    rw [← exp_nat_mul, Nat.cast_ofNat, show 2 * (π * I / 4) = π / 2 * I by ring,
      exp_pi_div_two_mul_I]
  rw [mul_right_cancel₀ hv ((h v hv').trans (by rw [e, neg_neg])), div_pow, h₁]
  ring

end FurtherTheorems.StateIntegral.FigureEight

end
