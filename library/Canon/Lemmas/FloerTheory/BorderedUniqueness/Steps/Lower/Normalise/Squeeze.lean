/-
A smooth map of the line that is the identity up to a point and then stops soon after.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Squeezing a half line

`squeeze x₀ w D` is the identity up to `x₀`, stays in `[x₀, x₀ + w]` after it and is constant
`x₀ + w` from `x₀ + w + D` on.  When `w` is small against `D` its derivative is less than one
after `x₀`, so that `X - squeeze x₀ w D X` increases there.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.squeeze`: the map.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_squeeze_bound`: the derivative is less than one.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The identity up to `x₀`, then squeezed into `[x₀, x₀ + w]`, then constant. -/
def squeeze (x₀ w D X : ℝ) : ℝ :=
  X - (X - x₀) * Real.smoothTransition ((X - x₀) / w) +
    w * Real.smoothTransition ((X - x₀ - w) / D)

variable {x₀ w D X : ℝ}

/-- It is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze x₀ w D) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold squeeze
  fun_prop

/-- Up to `x₀` it is the identity. -/
theorem squeeze_of_le (hw : 0 < w) (hD : 0 < D) (h : X ≤ x₀) : squeeze x₀ w D X = X := by
  rw [squeeze, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)]
  ring

/-- From `x₀ + w + D` on it is constant. -/
theorem squeeze_of_ge (hw : 0 < w) (hD : 0 < D) (h : x₀ + w + D ≤ X) :
    squeeze x₀ w D X = x₀ + w := by
  rw [squeeze, Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hD).2 (by linarith))]
  ring

/-- After `x₀` it stays between `x₀` and both `x₀ + w` and the point. -/
theorem squeeze_mem (hw : 0 < w) (hD : 0 < D) (h : x₀ ≤ X) :
    squeeze x₀ w D X ∈ Icc x₀ (min X (x₀ + w)) := by
  have h0 := Real.smoothTransition.nonneg ((X - x₀) / w)
  have h1 := Real.smoothTransition.le_one ((X - x₀) / w)
  have h2 := Real.smoothTransition.nonneg ((X - x₀ - w) / D)
  have h3 := Real.smoothTransition.le_one ((X - x₀ - w) / D)
  rcases le_total X (x₀ + w) with hX | hX
  · have hz : Real.smoothTransition ((X - x₀ - w) / D) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)
    rw [squeeze, hz, min_eq_left hX]
    constructor <;> nlinarith
  · rw [squeeze, Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith)),
      min_eq_right hX]
    constructor <;> nlinarith

/-- After `x₀` it is below the point. -/
theorem squeeze_lt (hw : 0 < w) (hD : 0 < D) (h : x₀ < X) : squeeze x₀ w D X < X := by
  rcases le_total X (x₀ + w) with hX | hX
  · have hp := Real.smoothTransition.pos_of_pos (x := (X - x₀) / w) (div_pos (by linarith) hw)
    rw [squeeze, Real.smoothTransition.zero_of_nonpos (x := (X - x₀ - w) / D)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)]
    nlinarith
  · rw [squeeze, Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (by linarith))]
    rcases hX.eq_or_lt with rfl | hlt
    · simp [hw]
    · nlinarith [Real.smoothTransition.le_one ((X - x₀ - w) / D)]

/-- The derivative of the transition vanishes off the unit interval. -/
theorem deriv_smoothTransition_eq_zero {s : ℝ} (h : s ≤ 0 ∨ 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [Real.smoothTransition.zero_of_nonpos h]
      exact Real.smoothTransition.nonneg x)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
      rw [Real.smoothTransition.one_of_one_le h]
      exact Real.smoothTransition.le_one x)

/-- **The derivative is less than one after `x₀`** when `w` is small against `D`. -/
theorem exists_squeeze_bound : ∃ M, 0 < M ∧ ∀ x₀ w D X : ℝ, 0 < w → w * M < D → x₀ < X →
    deriv (squeeze x₀ w D) X < 1 := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hσ.continuous_deriv (by simp)).continuousOn
  have hM' : ∀ s, deriv Real.smoothTransition s ≤ max M 1 := fun s => by
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hM s h).trans (le_max_left _ _))
    · rw [deriv_smoothTransition_eq_zero]
      · exact le_max_of_le_right zero_le_one
      · simp only [mem_Icc, not_and_or, not_le] at h
        exact h.imp le_of_lt le_of_lt
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun x₀ w D X hw hwD hX => ?_⟩
  have hD : 0 < D := lt_trans (mul_pos hw (lt_max_of_lt_right one_pos)) hwD
  have hd : ∀ s, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s := fun s =>
    (hσ.differentiable (by simp) s).hasDerivAt
  have h : HasDerivAt (squeeze x₀ w D) (1 - (1 * Real.smoothTransition ((X - x₀) / w) +
      (X - x₀) * (deriv Real.smoothTransition ((X - x₀) / w) * (1 / w))) +
      w * (deriv Real.smoothTransition ((X - x₀ - w) / D) * (1 / D))) X :=
    ((hasDerivAt_id X).sub (((hasDerivAt_id X).sub_const x₀).mul
      ((hd _).comp X (((hasDerivAt_id X).sub_const x₀).div_const w)))).add
      (((hd _).comp X ((((hasDerivAt_id X).sub_const x₀).sub_const w).div_const D)).const_mul w)
  rw [h.deriv]
  have hσ' : ∀ s, 0 ≤ deriv Real.smoothTransition s := fun s =>
    Real.smoothTransition.monotone.deriv_nonneg
  rcases le_or_gt X (x₀ + w) with hXw | hXw
  · rw [deriv_smoothTransition_eq_zero (s := (X - x₀ - w) / D)
      (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le))]
    have h1 := Real.smoothTransition.pos_of_pos (x := (X - x₀) / w) (div_pos (by linarith) hw)
    have h2 : 0 ≤ (X - x₀) * (deriv Real.smoothTransition ((X - x₀) / w) * (1 / w)) :=
      mul_nonneg (by linarith) (mul_nonneg (hσ' _) (by positivity))
    linarith
  · have h1 : 1 ≤ (X - x₀) / w := (one_le_div hw).2 (by linarith)
    rw [deriv_smoothTransition_eq_zero (Or.inr h1), Real.smoothTransition.one_of_one_le h1]
    have h2 : w * (deriv Real.smoothTransition ((X - x₀ - w) / D) * (1 / D)) ≤
        w * max M 1 / D := by
      rw [mul_one_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hM' _) hD.le) hw.le
    have h3 : w * max M 1 / D < 1 := (div_lt_one hD).2 hwD
    linarith

end FloerTheory.BorderedUniqueness.Lower

end
