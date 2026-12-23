/-
A change of the coordinate of the interval that is slow near the ends.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Slow ends

A change of the coordinate of the unit interval with a given small slope near the two ends.

## Main definitions

* `FurtherProofs.ContactClass.slowEnds ε`: the change of the coordinate with the slope `ε`.

## Main results

* `FurtherProofs.ContactClass.exists_hasDerivAt_slowEnds`: it has positive derivatives.
* `FurtherProofs.ContactClass.exists_inverse_slowEnds`: it has a continuous inverse.
* `FurtherProofs.ContactClass.exists_slowEnds_mem`: it keeps the middle third away from the ends,
  whatever the slope is.
-/

open Set Filter
open scoped ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A change of the coordinate of the unit interval with the slope `ε` near the ends. -/
def slowEnds (ε s : ℝ) : ℝ := ε * s + (1 - ε) * Real.smoothTransition (2 * s - 1 / 2)

variable {ε s : ℝ}

/-- Near `0` it is linear. -/
theorem slowEnds_of_le (h : s ≤ 1 / 4) : slowEnds ε s = ε * s := by
  rw [slowEnds, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- Near `1` it is linear. -/
theorem slowEnds_of_ge (h : 3 / 4 ≤ s) : slowEnds ε s = 1 - ε * (1 - s) := by
  rw [slowEnds, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- It is smooth. -/
theorem contDiff_slowEnds (ε : ℝ) : ContDiff ℝ ∞ (slowEnds ε) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Its derivatives are positive. -/
theorem exists_hasDerivAt_slowEnds (h0 : 0 < ε) (h1 : ε ≤ 1) (s : ℝ) :
    ∃ b, 0 < b ∧ HasDerivAt (slowEnds ε) b s := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * s - 1 / 2))
      (2 * s - 1 / 2) :=
    (Real.smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1 / 2) (2 * 1) s :=
    ((hasDerivAt_id s).const_mul 2).sub_const _
  refine ⟨_, ?_, ((hasDerivAt_id s).const_mul ε).add ((hd.comp s h2).const_mul (1 - ε))⟩
  have := Real.smoothTransition.monotone.deriv_nonneg (x := 2 * s - 1 / 2)
  have := mul_nonneg (sub_nonneg.2 h1) (mul_nonneg this two_pos.le)
  linarith

/-- It increases. -/
theorem strictMono_slowEnds (h0 : 0 < ε) (h1 : ε ≤ 1) : StrictMono (slowEnds ε) := fun s t h =>
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0) (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith)) (sub_nonneg.2 h1))

/-- It has a continuous inverse. -/
theorem exists_inverse_slowEnds (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ s, τ (slowEnds ε s) = s) ∧ ∀ s, slowEnds ε (τ s) = s := by
  have hs : Function.Surjective (slowEnds ε) := by
    refine (contDiff_slowEnds ε).continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono (fun s => ?_) (tendsto_id.const_mul_atTop h0)
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h1) (Real.smoothTransition.nonneg _))
    · refine tendsto_atBot_mono (fun s => ?_) (tendsto_atBot_add_const_right _ (1 - ε)
        (tendsto_id.const_mul_atBot h0))
      exact add_le_add_right (mul_le_of_le_one_right (sub_nonneg.2 h1)
        (Real.smoothTransition.le_one _)) _
  let e := (strictMono_slowEnds h0 h1).orderIsoOfSurjective _ hs
  exact ⟨e.symm, e.symm.continuous, e.symm_apply_apply, e.apply_symm_apply⟩

/-- It keeps the middle third away from the ends, whatever the slope is. -/
theorem exists_slowEnds_mem : ∃ m > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3),
    slowEnds ε s ∈ Icc m (1 - m) := by
  set a := Real.smoothTransition (1 / 6)
  set b := Real.smoothTransition (5 / 6)
  have ha : 0 < a := Real.smoothTransition.pos_of_pos (by norm_num)
  have hb : b < 1 := Real.smoothTransition.lt_one_of_lt_one (by norm_num)
  refine ⟨min (1 / 3) (min a (1 - b)), lt_min (by norm_num) (lt_min ha (sub_pos.2 hb)),
    fun ε hε s hs => ?_⟩
  have h1 : a ≤ Real.smoothTransition (2 * s - 1 / 2) :=
    Real.smoothTransition.monotone (by linarith [hs.1])
  have h2 : Real.smoothTransition (2 * s - 1 / 2) ≤ b :=
    Real.smoothTransition.monotone (by linarith [hs.2])
  have h3 := min_le_left (1 / 3 : ℝ) (min a (1 - b))
  have h4 := (min_le_right (1 / 3 : ℝ) (min a (1 - b))).trans (min_le_left _ _)
  have h5 := (min_le_right (1 / 3 : ℝ) (min a (1 - b))).trans (min_le_right _ _)
  have hε1 := sub_nonneg.2 hε.2
  have h6 := mul_nonneg hε.1.le (sub_nonneg.2 (h3.trans hs.1))
  have h7 := mul_nonneg hε1 (sub_nonneg.2 (h4.trans h1))
  have h8 := mul_nonneg hε.1.le (sub_nonneg.2 hs.2)
  have h9 := mul_nonneg hε1 (sub_nonneg.2 h2)
  have h10 := mul_nonneg hε.1.le (sub_nonneg.2 h3)
  have h11 := mul_nonneg hε1 (sub_nonneg.2 h5)
  rw [slowEnds]
  constructor <;> nlinarith

end FurtherProofs.ContactClass

end
