/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.BridgeArc.Curve
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The profile of the lift of the canonical bridge

The lift `Knot.BridgeArc.bridgeLift L` of the canonical bridge is a sum of three bumps built
from `Real.smoothTransition`.  This file records its values and the sign of its derivative on
the pieces of the parameter interval `[0, 5]`: it vanishes up to `1 / 2` and from `9 / 2` on, it
is at most `1 / 2` up to `1` and from `4` on, it moves with non-zero speed over the two collars
`[1, 2]` and `[3, 4]`, and it is at least `1 + L` in between.

## Main statements

* `Knot.BridgeArc.hasDerivAt_bridgeLift`: the derivative of the lift.
* `Knot.BridgeArc.deriv_bridgeLift_pos`, `Knot.BridgeArc.deriv_bridgeLift_neg`: its sign on the
  two collars.
* `Knot.BridgeArc.le_bridgeLift`: the lift over the middle of the bridge.
-/

open Set

open scoped ContDiff

namespace Knot

namespace BridgeArc

/-- The derivative of a translate of the smooth transition function. -/
theorem hasDerivAt_smoothTransition_sub (c v : ℝ) :
    HasDerivAt (fun w => Real.smoothTransition (w - c))
      (deriv Real.smoothTransition (v - c)) v := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (v - c)) (v - c) :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt
  have h3 := h1.comp v ((hasDerivAt_id' v).sub_const c)
  rw [mul_one] at h3
  exact h3

/-- The derivative of a translate of the smooth transition function run at double speed. -/
theorem hasDerivAt_smoothTransition_two_mul_sub (c v : ℝ) :
    HasDerivAt (fun w => Real.smoothTransition (2 * w - c))
      (2 * deriv Real.smoothTransition (2 * v - c)) v := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * v - c))
      (2 * v - c) :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun w : ℝ => 2 * w - c) (2 * 1) v :=
    ((hasDerivAt_id' v).const_mul (2 : ℝ)).sub_const c
  have h3 := h1.comp v h2
  rw [mul_one, mul_comm] at h3
  exact h3

/-- The lift of the canonical bridge is a smooth function of the parameter. -/
theorem contDiff_bridgeLift (L : ℝ) : ContDiff ℝ ∞ (bridgeLift L) := by
  have hS : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun v => Real.smoothTransition (f v) := fun f hf =>
    Real.smoothTransition.contDiff.comp hf
  exact (((hS _ (by fun_prop)).sub (hS _ (by fun_prop))).add
    (contDiff_const.mul ((hS _ (by fun_prop)).sub (hS _ (by fun_prop))))).add
    ((hS _ (by fun_prop)).sub (hS _ (by fun_prop)))

/-- The derivative of the lift of the canonical bridge. -/
theorem hasDerivAt_bridgeLift (L v : ℝ) :
    HasDerivAt (bridgeLift L)
      ((deriv Real.smoothTransition (v - 1 / 2) - deriv Real.smoothTransition (v - 7 / 2)) +
        L * (2 * deriv Real.smoothTransition (2 * v - 5 / 2) -
          2 * deriv Real.smoothTransition (2 * v - 13 / 2)) +
        (deriv Real.smoothTransition (v - 3 / 2) - deriv Real.smoothTransition (v - 5 / 2)))
      v :=
  (((hasDerivAt_smoothTransition_sub (1 / 2) v).sub
    (hasDerivAt_smoothTransition_sub (7 / 2) v)).add
    (((hasDerivAt_smoothTransition_two_mul_sub (5 / 2) v).sub
      (hasDerivAt_smoothTransition_two_mul_sub (13 / 2) v)).const_mul L)).add
    ((hasDerivAt_smoothTransition_sub (3 / 2) v).sub
      (hasDerivAt_smoothTransition_sub (5 / 2) v))

/-- Up to the parameter `5 / 4` the lift of the canonical bridge is its first bump. -/
theorem bridgeLift_of_le {L v : ℝ} (hv : v ≤ 5 / 4) :
    bridgeLift L v = Real.smoothTransition (v - 1 / 2) := by
  unfold bridgeLift
  rw [Real.smoothTransition.zero_of_nonpos (show v - 7 / 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * v - 5 / 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 2 * v - 13 / 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show v - 3 / 2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show v - 5 / 2 ≤ 0 by linarith)]
  ring

/-- From the parameter `15 / 4` on the lift of the canonical bridge is the end of its first
bump. -/
theorem bridgeLift_of_ge {L v : ℝ} (hv : 15 / 4 ≤ v) :
    bridgeLift L v = 1 - Real.smoothTransition (v - 7 / 2) := by
  unfold bridgeLift
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ v - 1 / 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * v - 5 / 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * v - 13 / 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ v - 3 / 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ v - 5 / 2 by linarith)]
  ring

/-- The lift of the canonical bridge vanishes up to the parameter `1 / 2`. -/
theorem bridgeLift_of_le_half {L v : ℝ} (hv : v ≤ 1 / 2) : bridgeLift L v = 0 := by
  rw [bridgeLift_of_le (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- The lift of the canonical bridge vanishes from the parameter `9 / 2` on. -/
theorem bridgeLift_of_ge_nine_half {L v : ℝ} (hv : 9 / 2 ≤ v) : bridgeLift L v = 0 := by
  rw [bridgeLift_of_ge (by linarith), Real.smoothTransition.one_of_one_le (by linarith),
    sub_self]

/-- The lift of the canonical bridge is at most `1 / 2` up to the parameter `1`. -/
theorem bridgeLift_le_half_of_le {L v : ℝ} (hv : v ≤ 1) : bridgeLift L v ≤ 1 / 2 := by
  rw [bridgeLift_of_le (by linarith)]
  have h := Real.smoothTransition.monotone (show v - 1 / 2 ≤ 1 / 2 by linarith)
  rw [Real.smoothTransition_half] at h
  exact h

/-- The lift of the canonical bridge is at most `1 / 2` from the parameter `4` on. -/
theorem bridgeLift_le_half_of_ge {L v : ℝ} (hv : 4 ≤ v) : bridgeLift L v ≤ 1 / 2 := by
  rw [bridgeLift_of_ge (by linarith)]
  have h := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ v - 7 / 2 by linarith)
  rw [Real.smoothTransition_half] at h
  linarith

/-- Over the first collar, the parameters `[1, 2]`, the lift of the canonical bridge of
positive height increases with positive speed. -/
theorem deriv_bridgeLift_pos {L v : ℝ} (hL : 0 < L) (hv : v ∈ Icc (1 : ℝ) 2) :
    0 < deriv (bridgeLift L) v := by
  rw [(hasDerivAt_bridgeLift L v).deriv,
    Real.deriv_smoothTransition_of_nonpos (show v - 7 / 2 ≤ 0 by linarith [hv.2]),
    Real.deriv_smoothTransition_of_nonpos (show 2 * v - 13 / 2 ≤ 0 by linarith [hv.2]),
    Real.deriv_smoothTransition_of_nonpos (show v - 5 / 2 ≤ 0 by linarith [hv.2])]
  have h1 : 0 ≤ deriv Real.smoothTransition (v - 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h2 : 0 ≤ deriv Real.smoothTransition (2 * v - 5 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ deriv Real.smoothTransition (v - 3 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 : 0 ≤ L * (2 * deriv Real.smoothTransition (2 * v - 5 / 2)) :=
    mul_nonneg hL.le (by linarith)
  rcases lt_trichotomy v (3 / 2) with h | h | h
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < v - 1 / 2 by linarith [hv.1])
      (show v - 1 / 2 < 1 by linarith)
    linarith
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < 2 * v - 5 / 2 by linarith)
      (show 2 * v - 5 / 2 < 1 by linarith)
    have h6 : 0 < L * (2 * deriv Real.smoothTransition (2 * v - 5 / 2)) :=
      mul_pos hL (by linarith)
    linarith
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < v - 3 / 2 by linarith)
      (show v - 3 / 2 < 1 by linarith [hv.2])
    linarith

/-- Over the second collar, the parameters `[3, 4]`, the lift of the canonical bridge of
positive height decreases with negative speed. -/
theorem deriv_bridgeLift_neg {L v : ℝ} (hL : 0 < L) (hv : v ∈ Icc (3 : ℝ) 4) :
    deriv (bridgeLift L) v < 0 := by
  rw [(hasDerivAt_bridgeLift L v).deriv,
    Real.deriv_smoothTransition_of_one_le (show 1 ≤ v - 1 / 2 by linarith [hv.1]),
    Real.deriv_smoothTransition_of_one_le (show 1 ≤ 2 * v - 5 / 2 by linarith [hv.1]),
    Real.deriv_smoothTransition_of_one_le (show 1 ≤ v - 3 / 2 by linarith [hv.1])]
  have h1 : 0 ≤ deriv Real.smoothTransition (v - 7 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h2 : 0 ≤ deriv Real.smoothTransition (2 * v - 13 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ deriv Real.smoothTransition (v - 5 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 : 0 ≤ L * (2 * deriv Real.smoothTransition (2 * v - 13 / 2)) :=
    mul_nonneg hL.le (by linarith)
  rcases lt_trichotomy v (7 / 2) with h | h | h
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < v - 5 / 2 by linarith [hv.1])
      (show v - 5 / 2 < 1 by linarith)
    linarith
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < 2 * v - 13 / 2 by linarith)
      (show 2 * v - 13 / 2 < 1 by linarith)
    have h6 : 0 < L * (2 * deriv Real.smoothTransition (2 * v - 13 / 2)) :=
      mul_pos hL (by linarith)
    linarith
  · have h5 := Real.deriv_smoothTransition_pos (show 0 < v - 7 / 2 by linarith)
      (show v - 7 / 2 < 1 by linarith [hv.2])
    linarith

/-- Between the two collars, on the parameters `[7 / 4, 13 / 4]`, the lift of the canonical
bridge is at least `1 + L`. -/
theorem le_bridgeLift {L v : ℝ} (hv : v ∈ Icc (7 / 4 : ℝ) (13 / 4)) :
    1 + L ≤ bridgeLift L v := by
  unfold bridgeLift
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ v - 1 / 2 by linarith [hv.1]),
    Real.smoothTransition.zero_of_nonpos (show v - 7 / 2 ≤ 0 by linarith [hv.2]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * v - 5 / 2 by linarith [hv.1]),
    Real.smoothTransition.zero_of_nonpos (show 2 * v - 13 / 2 ≤ 0 by linarith [hv.2])]
  have h := Real.smoothTransition.monotone (show v - 5 / 2 ≤ v - 3 / 2 by linarith)
  linarith

end BridgeArc

end Knot
