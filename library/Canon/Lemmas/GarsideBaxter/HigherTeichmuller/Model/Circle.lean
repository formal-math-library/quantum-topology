/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Rotation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The absolute of the symmetric model of a closed surface

The symmetric model of the surface of genus `g` lives on the circle divided into `8 n` equal steps,
`n = 2 g - 1`: the point `quarterPoint n t` is `t` steps from the origin.  The rotation by four
steps, a half turn exchanging the pairs `(1, -3)` and `(3, -1)`, and a half turn exchanging `1` and
`3` generate every element of the model.  This file gives their action on the circle as strictly
increasing functions of the step.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.quarterPoint`: the point at a given step.
* `GarsideBaxter.HigherTeichmuller.turn`: the rotation by a given number of steps.
* `GarsideBaxter.HigherTeichmuller.sideFlip`, `GarsideBaxter.HigherTeichmuller.axisFlip`: the two
  half turns, acting through `sideTime` and `axisTime`.
-/

open Matrix FockGoncharov Projectivization Set GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-! ### Half turns at any angle -/

/-- The half turn `x ↦ -exp (2 l) / x` in the coordinate `tan`. -/
def scaleFlip (l : ℝ) : SL(2, ℝ) :=
  ⟨!![0, -Real.exp l; Real.exp (-l), 0], by
    rw [det_fin_two_of]
    simp [← Real.exp_add]⟩

/-- A half turn squares to minus the identity. -/
theorem scaleFlip_mul_self (l : ℝ) : scaleFlip l * scaleFlip l = -1 :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [scaleFlip, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]

/-- The angle to which `scaleFlip l` sends the angle `α ∈ (0, π)`. -/
def flipAngle (l α : ℝ) : ℝ :=
  Real.arctan (-(Real.exp (2 * l) * (Real.cos α / Real.sin α)))

/-- The half turn acts on the circle through `flipAngle`. -/
theorem scaleFlip_smul (l : ℝ) {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) :
    scaleFlip l • circlePoint α = circlePoint (flipAngle l α) := by
  have hs := (Real.sin_pos_of_mem_Ioo hα).ne'
  set y := -(Real.exp (2 * l) * (Real.cos α / Real.sin α)) with hy
  have hc := (Real.cos_arctan_pos y).ne'
  have ht : Real.sin (flipAngle l α) = y * Real.cos (flipAngle l α) := by
    have h := Real.tan_mul_cos hc
    rw [Real.tan_arctan] at h
    exact h.symm
  refine smul_circlePoint_eq (Real.exp (-l) * Real.sin α / Real.cos (Real.arctan y))
    (funext fun i => ?_)
  fin_cases i
  · simp [scaleFlip, ht, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.exp_neg]
    rw [show flipAngle l α = Real.arctan y from rfl]
    have hl := (Real.exp_pos l).ne'
    field_simp
    rw [hy, two_mul, Real.exp_add]
    field_simp
  · simp [scaleFlip, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show flipAngle l α = Real.arctan y from rfl]
    field_simp

/-- The half turn increases angles strictly on one period. -/
theorem flipAngle_strictMonoOn (l : ℝ) : StrictMonoOn (flipAngle l) (Ioo 0 Real.pi) := by
  intro α hα β hβ hlt
  refine Real.arctan_strictMono (neg_lt_neg (mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)))
  rw [div_lt_div_iff₀ (Real.sin_pos_of_mem_Ioo hβ) (Real.sin_pos_of_mem_Ioo hα)]
  have h := Real.sin_pos_of_mem_Ioo (show β - α ∈ Ioo 0 Real.pi from
    ⟨by linarith, by linarith [hα.1, hβ.2]⟩)
  rw [Real.sin_sub] at h
  linarith

/-- The angle map of a half turn commutes with reflection of the angle. -/
theorem flipAngle_pi_sub (l α : ℝ) : flipAngle l (Real.pi - α) = -flipAngle l α := by
  simp [flipAngle, neg_div, ← Real.arctan_neg]

/-- The half turn whose scale is the product of two tangents carries one angle to minus the
other. -/
theorem flipAngle_eq {l α β : ℝ} (hs : Real.sin α ≠ 0) (hc : Real.cos α ≠ 0)
    (hl : Real.exp (2 * l) = Real.tan α * Real.tan β)
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : flipAngle l α = -β := by
  rw [flipAngle, hl, Real.arctan_neg, neg_inj,
    show Real.tan α * Real.tan β * (Real.cos α / Real.sin α) = Real.tan β by
      rw [Real.tan_eq_sin_div_cos α]; field_simp]
  exact Real.arctan_tan hβ.1 hβ.2

/-! ### The steps -/

/-- One step of the circle of the model. -/
def step (n : ℕ) : ℝ :=
  Real.pi / (8 * n)

/-- The point `t` steps from the origin. -/
def quarterPoint (n : ℕ) (t : ℝ) : ℙ ℝ (Fin 2 → ℝ) :=
  circlePoint (t * step n)

/-- The unit vector over `quarterPoint n t`. -/
def quarterVec (n : ℕ) (t : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (t * step n), Real.cos (t * step n)]

/-- The open arc between two steps. -/
def openArc (n : ℕ) (a b : ℝ) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
  quarterPoint n '' Ioo a b

variable {n : ℕ}

/-- A step is positive. -/
theorem step_pos [NeZero n] : 0 < step n :=
  div_pos Real.pi_pos (mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos n)))

/-- The circle has `8 n` steps. -/
theorem period_mul_step [NeZero n] : (8 * n : ℝ) * step n = Real.pi := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [step]
  field_simp

/-- The vector over a step is not zero. -/
theorem quarterVec_ne_zero (t : ℝ) : quarterVec n t ≠ 0 := fun h => by
  have h0 : Real.sin (t * step n) = 0 := congrFun h 0
  have h1 : Real.cos (t * step n) = 0 := congrFun h 1
  simpa [h0, h1] using Real.sin_sq_add_cos_sq (t * step n)

/-- Two steps give one point exactly when they differ by whole periods. -/
theorem quarterPoint_eq_iff [NeZero n] {t t' : ℝ} :
    quarterPoint n t = quarterPoint n t' ↔ ∃ m : ℤ, t' = t + 8 * n * m := by
  rw [quarterPoint, quarterPoint, circlePoint_eq_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · refine mul_right_cancel₀ (step_pos (n := n)).ne' ?_
    rw [h, ← period_mul_step (n := n)]
    ring
  · rw [h, ← period_mul_step (n := n)]
    ring

/-- Whole periods do not change the point. -/
theorem quarterPoint_add_period [NeZero n] (t : ℝ) (m : ℤ) :
    quarterPoint n (t + 8 * n * m) = quarterPoint n t :=
  (quarterPoint_eq_iff.2 ⟨m, rfl⟩).symm

/-- Steps within one period give different points. -/
theorem quarterPoint_injOn [NeZero n] (a : ℝ) : InjOn (quarterPoint n) (Ico a (a + 8 * n)) := by
  intro t ht t' ht' h
  obtain ⟨m, hm⟩ := quarterPoint_eq_iff.1 h
  have hn : (0 : ℝ) < 8 * n := mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos n))
  have h₁ : (-1 : ℝ) < m := by
    by_contra hc
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  have h₂ : (m : ℝ) < 1 := by
    by_contra hc
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  obtain rfl : m = 0 := by
    have : (-1 : ℤ) < m := by exact_mod_cast h₁
    have : m < (1 : ℤ) := by exact_mod_cast h₂
    omega
  simpa using hm.symm

/-- Steps in increasing order within one turn are positively ordered. -/
theorem isInPositiveOrder_quarterPoint [NeZero n] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    (hspan : ∀ i j, t j < t i + 8 * n) : IsInPositiveOrder (quarterPoint n ∘ t) := by
  refine isInPositiveOrder_iff_exists_angle.2 ⟨fun i => t i * step n,
    fun i j hij => mul_lt_mul_of_pos_right (hmono hij) step_pos, fun i j => ?_, fun i => rfl⟩
  calc t j * step n < (t i + 8 * n) * step n := mul_lt_mul_of_pos_right (hspan i j) step_pos
    _ = t i * step n + Real.pi := by rw [← period_mul_step (n := n)]; ring

/-! ### The three generators -/

/-- The rotation by `t` steps. -/
def turn (n : ℕ) (t : ℝ) : SL(2, ℝ) :=
  planeRotation (-(t * step n))

/-- The rotation by zero steps is the identity. -/
theorem turn_zero : turn n 0 = 1 := by simp [turn, planeRotation_zero]

/-- Rotations compose by adding their steps. -/
theorem turn_add (t t' : ℝ) : turn n (t + t') = turn n t * turn n t' := by
  rw [turn, add_mul, neg_add, planeRotation_add]
  rfl

/-- The rotation by a whole period is minus the identity. -/
theorem turn_period [NeZero n] : turn n (8 * n) = -1 := by
  rw [turn, period_mul_step, planeRotation_neg_pi]

/-- A rotation adds its steps to a point. -/
theorem turn_smul (t u : ℝ) : turn n t • quarterPoint n u = quarterPoint n (u + t) := by
  rw [turn, quarterPoint, planeRotation_smul_circlePoint, quarterPoint, add_mul, sub_neg_eq_add]

/-- A rotation adds its steps to the vector over a step. -/
theorem turn_mulVec (t u : ℝ) :
    (turn n t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n u = quarterVec n (u + t) := by
  rw [turn, quarterVec, planeRotation_mulVec, quarterVec, add_mul, sub_neg_eq_add]

/-- The scale of `sideFlip`, the mean of `log tan` at one and three steps. -/
def sideScale (n : ℕ) : ℝ :=
  (Real.log (Real.tan (step n)) + Real.log (Real.tan (3 * step n))) / 2

/-- The half turn exchanging the steps `1, -3` and `3, -1`. -/
def sideFlip (n : ℕ) : SL(2, ℝ) :=
  scaleFlip (sideScale n)

/-- The step to which `sideFlip` sends a step in `(0, 8 n)`. -/
def sideTime (n : ℕ) (t : ℝ) : ℝ :=
  flipAngle (sideScale n) (t * step n) / step n

/-- The half turn exchanging the steps `1` and `3`. -/
def axisFlip (n : ℕ) : SL(2, ℝ) :=
  turn n 2 * scaleFlip (Real.log (Real.tan (step n))) * turn n (-2)

/-- The step to which `axisFlip` sends a step in `(2, 8 n + 2)`. -/
def axisTime (n : ℕ) (t : ℝ) : ℝ :=
  flipAngle (Real.log (Real.tan (step n))) ((t - 2) * step n) / step n + 2

/-- The half turn of a side squares to minus the identity. -/
theorem sideFlip_mul_self (n : ℕ) : sideFlip n * sideFlip n = -1 :=
  scaleFlip_mul_self _

/-- The half turn of an axis squares to minus the identity. -/
theorem axisFlip_mul_self (n : ℕ) : axisFlip n * axisFlip n = -1 := by
  have h : turn n (-2) * turn n 2 = 1 := by rw [← turn_add, neg_add_cancel, turn_zero]
  have h' : turn n 2 * turn n (-2) = 1 := by rw [← turn_add, add_neg_cancel, turn_zero]
  simp only [axisFlip, mul_assoc]
  rw [← mul_assoc (turn n (-2)) (turn n 2), h, one_mul,
    ← mul_assoc (scaleFlip _) (scaleFlip _), scaleFlip_mul_self]
  simp [h']

/-- Steps within the first period give angles between `0` and `π`. -/
theorem mem_Ioo_step [NeZero n] {t : ℝ} (ht : t ∈ Ioo 0 (8 * n : ℝ)) :
    t * step n ∈ Ioo 0 Real.pi :=
  ⟨mul_pos ht.1 step_pos, by
    rw [← period_mul_step (n := n)]; exact mul_lt_mul_of_pos_right ht.2 step_pos⟩

/-- The half turn of a side acts on steps through `sideTime`. -/
theorem sideFlip_smul [NeZero n] {t : ℝ} (ht : t ∈ Ioo 0 (8 * n : ℝ)) :
    sideFlip n • quarterPoint n t = quarterPoint n (sideTime n t) := by
  rw [sideFlip, quarterPoint, scaleFlip_smul _ (mem_Ioo_step ht), quarterPoint, sideTime,
    div_mul_cancel₀ _ step_pos.ne']

/-- The half turn of an axis acts on steps through `axisTime`. -/
theorem axisFlip_smul [NeZero n] {t : ℝ} (ht : t ∈ Ioo 2 (2 + 8 * n : ℝ)) :
    axisFlip n • quarterPoint n t = quarterPoint n (axisTime n t) := by
  rw [axisFlip, mul_smul, mul_smul, turn_smul, ← sub_eq_add_neg, quarterPoint,
    scaleFlip_smul _ (mem_Ioo_step ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    show circlePoint _ = quarterPoint n (axisTime n t - 2) by
      rw [quarterPoint, axisTime, add_sub_cancel_right, div_mul_cancel₀ _ step_pos.ne'],
    turn_smul, sub_add_cancel]

/-- The half turn of a side increases steps strictly on a period. -/
theorem sideTime_strictMonoOn [NeZero n] : StrictMonoOn (sideTime n) (Ioo 0 (8 * n : ℝ)) :=
  fun _ ht _ ht' hlt => div_lt_div_of_pos_right
    (flipAngle_strictMonoOn _ (mem_Ioo_step ht) (mem_Ioo_step ht')
      (mul_lt_mul_of_pos_right hlt step_pos)) step_pos

/-- The half turn of an axis increases steps strictly on a period. -/
theorem axisTime_strictMonoOn [NeZero n] : StrictMonoOn (axisTime n) (Ioo 2 (2 + 8 * n : ℝ)) := by
  intro t ht t' ht' hlt
  refine add_lt_add_left (div_lt_div_of_pos_right (flipAngle_strictMonoOn _
    (mem_Ioo_step ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (mem_Ioo_step ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      (mul_lt_mul_of_pos_right (by linarith) step_pos)) step_pos) _

/-- Three steps are less than a right angle. -/
theorem three_step_lt [NeZero n] : 3 * step n < Real.pi / 2 := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  rw [← period_mul_step (n := n)]
  nlinarith [step_pos (n := n)]

/-- The tangents of one and of three steps are positive. -/
theorem tan_mul_step_pos [NeZero n] : 0 < Real.tan (step n) ∧ 0 < Real.tan (3 * step n) :=
  have h := step_pos (n := n)
  have h' := three_step_lt (n := n)
  ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h (by linarith),
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) h'⟩

/-- The scale of the half turn of a side is the product of the tangents of one and three steps. -/
theorem exp_sideScale [NeZero n] :
    Real.exp (2 * sideScale n) = Real.tan (step n) * Real.tan (3 * step n) := by
  obtain ⟨h₁, h₃⟩ := tan_mul_step_pos (n := n)
  rw [show 2 * sideScale n = Real.log (Real.tan (step n)) + Real.log (Real.tan (3 * step n)) by
    rw [sideScale]; ring, Real.exp_add, Real.exp_log h₁, Real.exp_log h₃]

/-- One and three steps are angles strictly inside the first quadrant. -/
theorem sin_cos_step_ne_zero [NeZero n] {c : ℝ} (hc : c = 1 ∨ c = 3) :
    Real.sin (c * step n) ≠ 0 ∧ Real.cos (c * step n) ≠ 0 ∧
      c * step n ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have h := step_pos (n := n)
  have h' := three_step_lt (n := n)
  have hmem : c * step n ∈ Ioo 0 (Real.pi / 2) := by
    rcases hc with rfl | rfl <;> constructor <;> linarith
  exact ⟨(Real.sin_pos_of_pos_of_lt_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])).ne',
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩).ne',
    by linarith [hmem.1, Real.pi_pos], hmem.2⟩

/-- The half turn of a side takes step `1` to step `-3`. -/
theorem sideTime_one [NeZero n] : sideTime n 1 = -3 := by
  obtain ⟨hs, hc, -⟩ := sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)
  rw [sideTime, flipAngle_eq (β := 3 * step n) hs hc (by rw [exp_sideScale, one_mul])
    (sin_cos_step_ne_zero (Or.inr rfl)).2.2]
  field_simp [(step_pos (n := n)).ne']

/-- The half turn of a side takes step `3` to step `-1`. -/
theorem sideTime_three [NeZero n] : sideTime n 3 = -1 := by
  obtain ⟨hs, hc, -⟩ := sin_cos_step_ne_zero (n := n) (c := 3) (Or.inr rfl)
  rw [sideTime, flipAngle_eq (β := 1 * step n) hs hc (by rw [exp_sideScale, one_mul, mul_comm])
    (sin_cos_step_ne_zero (Or.inl rfl)).2.2]
  field_simp [(step_pos (n := n)).ne']

/-- The step map of the half turn of a side is odd about the origin. -/
theorem sideTime_period_sub [NeZero n] (t : ℝ) : sideTime n (8 * n - t) = -sideTime n t := by
  rw [sideTime, sub_mul, period_mul_step, flipAngle_pi_sub, neg_div]
  rfl

/-- The half turn of an axis takes step `3` to step `1`. -/
theorem axisTime_three [NeZero n] : axisTime n 3 = 1 := by
  obtain ⟨hs, hc, hmem⟩ := sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)
  have he : Real.exp (2 * Real.log (Real.tan (step n))) =
      Real.tan (1 * step n) * Real.tan (1 * step n) := by
    rw [two_mul, Real.exp_add, Real.exp_log tan_mul_step_pos.1, one_mul]
  rw [axisTime, show ((3 : ℝ) - 2) = 1 by norm_num, flipAngle_eq hs hc he hmem]
  field_simp [(step_pos (n := n)).ne']
  norm_num

/-- The half turn of an axis takes step `1`, a period on, to step `3`. -/
theorem axisTime_period_add_one [NeZero n] : axisTime n (8 * n + 1) = 3 := by
  have h := axisTime_three (n := n)
  rw [axisTime] at h
  rw [axisTime, show ((8 : ℝ) * n + 1 - 2) * step n = Real.pi - (3 - 2) * step n by
    rw [← period_mul_step (n := n)]; ring, flipAngle_pi_sub, neg_div]
  linarith

end GarsideBaxter.HigherTeichmuller
