/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Frames
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Theta functions of degree one

The functions of two real variables with `θ(x + 1, y) = θ(x, y)` and
`θ(x, y + 1) = e^(2πix) θ(x, y)`.  There are two without common zeros.

## Main definitions

* `KTheory.SpaceK.theta`, `KTheory.SpaceK.theta'`: two such functions.
-/

noncomputable section

open scoped FourierTransform

namespace KTheory.SpaceK

/-- A function with `θ(x + 1, y) = θ(x, y)` and `θ(x, y + 1) = e^(2πix) θ(x, y)`. -/
def theta (x y : ℝ) : ℂ :=
  𝐞 (x * ⌊y⌋) * (1 - Int.fract y + Int.fract y * 𝐞 x)

theorem fourierChar_eq_iff {x y : ℝ} : 𝐞 x = 𝐞 y ↔ ∃ m : ℤ, y = x + m := by
  rw [Real.fourierChar_apply', Real.fourierChar_apply', eq_comm, Circle.exp_eq_exp]
  refine exists_congr fun m => ?_
  rw [show (2 * Real.pi * x + m * (2 * Real.pi)) = 2 * Real.pi * (x + m) by ring]
  exact mul_right_inj' Real.two_pi_pos.ne'

theorem fourierChar_intCast (m : ℤ) : 𝐞 (m : ℝ) = 1 := by
  rw [← AddChar.map_zero_eq_one 𝐞, eq_comm, fourierChar_eq_iff]
  exact ⟨m, (zero_add _).symm⟩

theorem fourierChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    𝐞 (∑ i ∈ s, f i) = ∏ i ∈ s, 𝐞 (f i) :=
  map_sum (AddChar.toAddMonoidHom 𝐞) f s

theorem coe_fourierChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (𝐞 (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (𝐞 (f i) : ℂ) := by
  rw [fourierChar_sum]
  exact map_prod Circle.coeHom (fun i => 𝐞 (f i)) s

theorem continuous_theta : Continuous fun p : ℝ × ℝ => theta p.1 p.2 := by
  let K (x t : ℝ) : ℂ := 𝐞 (-(x * t)) * (1 - t + t * 𝐞 x)
  have hK : Continuous (Function.uncurry K) := by
    simp only [K, Function.uncurry_def]
    fun_prop
  have h : (fun p : ℝ × ℝ => theta p.1 p.2) = fun p => 𝐞 (p.1 * p.2) * K p.1 (Int.fract p.2) := by
    funext p
    rw [theta, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
      ← mul_sub, Int.self_sub_fract]
  rw [h]
  refine Continuous.mul (by fun_prop) (hK.continuousOn.comp_fract' fun s => ?_)
  simp [K, AddChar.map_neg_eq_inv]

theorem theta_add_int (x y : ℝ) (m n : ℤ) : theta (x + m) (y + n) = 𝐞 (x * n) * theta x y := by
  have h : 𝐞 ((x + m) * ⌊y + n⌋) = 𝐞 (x * n) * 𝐞 (x * ⌊y⌋) := by
    rw [← AddChar.map_add_eq_mul, fourierChar_eq_iff]
    exact ⟨-(m * ⌊y + n⌋), by push_cast [Int.floor_add_intCast]; ring⟩
  rw [theta, theta, h, Int.fract_add_intCast, AddChar.map_add_eq_mul, fourierChar_intCast, mul_one,
    Circle.coe_mul, mul_assoc]

/-- Zeros of the functions between a constant and a character. -/
theorem eq_neg_one_of_add_mul_eq_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {z : Circle}
    (h : (1 - t + t * z : ℂ) = 0) : t = 1 / 2 ∧ (z : ℂ) = -1 := by
  have h1 : (t : ℂ) * z = t - 1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos
    (by linarith)] at h2
  have h3 : t = 1 / 2 := by linarith
  rw [h3] at h1
  push_cast at h1
  exact ⟨h3, by linear_combination 2 * h1⟩

theorem theta_eq_zero {x y : ℝ} (h : theta x y = 0) : (𝐞 x : ℂ) = -1 :=
  (eq_neg_one_of_add_mul_eq_zero (Int.fract_nonneg y) (Int.fract_lt_one y).le
    ((mul_eq_zero.1 h).resolve_left (Circle.coe_ne_zero _))).2

/-- The function `θ` translated by one half. -/
def theta' (x y : ℝ) : ℂ :=
  𝐞 (y / 2) * theta (x + 1 / 2) y

theorem continuous_theta' : Continuous fun p : ℝ × ℝ => theta' p.1 p.2 :=
  Continuous.mul (by fun_prop) (continuous_theta.comp (f := fun p : ℝ × ℝ => (p.1 + 1 / 2, p.2))
    (by fun_prop))

theorem theta'_add_int (x y : ℝ) (m n : ℤ) : theta' (x + m) (y + n) = 𝐞 (x * n) * theta' x y := by
  have h : 𝐞 ((y + n) / 2) * 𝐞 ((x + 1 / 2) * n) = 𝐞 (x * n) * 𝐞 (y / 2) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, fourierChar_eq_iff]
    exact ⟨-n, by push_cast; ring⟩
  rw [theta', theta', add_right_comm, theta_add_int, ← mul_assoc, ← Circle.coe_mul, h,
    Circle.coe_mul, mul_assoc]

theorem fourierChar_half : (𝐞 (1 / 2) : ℂ) = -1 := by
  rw [Real.fourierChar_apply, ← Complex.exp_pi_mul_I, show 2 * Real.pi * (1 / 2) = Real.pi by ring]

theorem theta'_eq_zero {x y : ℝ} (h : theta' x y = 0) : (𝐞 x : ℂ) = 1 := by
  have h1 := theta_eq_zero ((mul_eq_zero.1 h).resolve_left (Circle.coe_ne_zero _))
  rw [AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_half] at h1
  linear_combination -h1

theorem theta_eq {x y x' y' : ℝ} (h : 𝐞 x = 𝐞 x') (h' : 𝐞 y = 𝐞 y') :
    theta x' y' = 𝐞 (x * (y' - y)) * theta x y := by
  obtain ⟨m, rfl⟩ := fourierChar_eq_iff.1 h
  obtain ⟨n, rfl⟩ := fourierChar_eq_iff.1 h'
  rw [theta_add_int, add_sub_cancel_left]

theorem theta'_eq {x y x' y' : ℝ} (h : 𝐞 x = 𝐞 x') (h' : 𝐞 y = 𝐞 y') :
    theta' x' y' = 𝐞 (x * (y' - y)) * theta' x y := by
  obtain ⟨m, rfl⟩ := fourierChar_eq_iff.1 h
  obtain ⟨n, rfl⟩ := fourierChar_eq_iff.1 h'
  rw [theta'_add_int, add_sub_cancel_left]

/-- The line is a covering of the circle. -/
theorem isOpenQuotientMap_fourierChar : IsOpenQuotientMap 𝐞 where
  surjective z := by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    exact ⟨x / (2 * Real.pi), by
      rw [Real.fourierChar_apply', mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  continuous := Real.continuous_fourierChar
  isOpenMap := isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap

end KTheory.SpaceK
