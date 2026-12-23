/-
Smooth steps and bumps in one variable.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Tangle.StrandLinking

/-!
# Smooth steps

The step from `0` to `1` over `[a, a + w]`, with the sign of its derivative.

## Main definitions

* `Lasagna.TwistModel.rise a w`, `Lasagna.TwistModel.fall a w`: the steps up and down.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

/-- The step from `0` to `1` over `[a, a + w]`. -/
def rise (a w u : ℝ) : ℝ := Real.smoothTransition ((u - a) / w)

/-- The step from `1` to `0` over `[b - w, b]`. -/
def fall (b w u : ℝ) : ℝ := Real.smoothTransition ((b - u) / w)

variable {a b w u : ℝ}

theorem contDiff_rise : ContDiff ℝ ∞ (rise a w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)

theorem contDiff_fall : ContDiff ℝ ∞ (fall b w) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const w)

theorem rise_mem_Icc : rise a w u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem fall_mem_Icc : fall b w u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem rise_eq_zero (hw : 0 < w) (h : u ≤ a) : rise a w u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hw.le)

theorem rise_eq_one (hw : 0 < w) (h : a + w ≤ u) : rise a w u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (le_sub_iff_add_le'.2 h))

theorem fall_eq_zero (hw : 0 < w) (h : b ≤ u) : fall b w u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hw.le)

theorem fall_eq_one (hw : 0 < w) (h : u ≤ b - w) : fall b w u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hw).2 (le_sub_comm.1 h))

theorem hasDerivAt_step (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt

theorem deriv_step_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < deriv Real.smoothTransition x := by
  obtain ⟨d, hd, h⟩ := TangleB.Curve.exists_pos_hasDerivAt_smoothTransition h0 h1
  rwa [h.deriv]

theorem deriv_step_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_rise (u : ℝ) :
    deriv (rise a w) u = deriv Real.smoothTransition ((u - a) / w) / w := by
  have h := ((hasDerivAt_id u).sub_const a).div_const w
  simp only [id_eq] at h
  have h2 : HasDerivAt (rise a w) _ u := (hasDerivAt_step _).comp u h
  rw [h2.deriv]
  ring

theorem deriv_fall (u : ℝ) :
    deriv (fall b w) u = -(deriv Real.smoothTransition ((b - u) / w) / w) := by
  have h := ((hasDerivAt_id u).const_sub b).div_const w
  simp only [id_eq] at h
  have h2 : HasDerivAt (fall b w) _ u := (hasDerivAt_step _).comp u h
  rw [h2.deriv]
  ring

theorem deriv_rise_nonneg (hw : 0 < w) : 0 ≤ deriv (rise a w) u := by
  rw [deriv_rise]
  exact div_nonneg (deriv_step_nonneg _) hw.le

theorem deriv_rise_pos (hw : 0 < w) (h1 : a < u) (h2 : u < a + w) : 0 < deriv (rise a w) u := by
  rw [deriv_rise]
  exact div_pos (deriv_step_pos (div_pos (sub_pos.2 h1) hw) ((div_lt_one hw).2
      (sub_lt_iff_lt_add'.2 h2))) hw

theorem deriv_fall_nonpos (hw : 0 < w) : deriv (fall b w) u ≤ 0 := by
  rw [deriv_fall]
  exact neg_nonpos.2 (div_nonneg (deriv_step_nonneg _) hw.le)

theorem deriv_fall_neg (hw : 0 < w) (h1 : b - w < u) (h2 : u < b) : deriv (fall b w) u < 0 := by
  rw [deriv_fall]
  exact neg_lt_zero.2
    (div_pos (deriv_step_pos (div_pos (by linarith) hw) ((div_lt_one hw).2 (sub_lt_comm.1 h1))) hw)

end Lasagna.TwistModel

end
