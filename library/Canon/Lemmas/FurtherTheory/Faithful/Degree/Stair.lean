/-
Smooth stairs: functions that grow by one in each period, near the integers only.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Smooth stairs

The smooth stair of step `r` grows by one on `[n, n + r]` for every integer `n` and is constant in
between.  The product of the derivatives of two stairs has integral one over every unit square.

## Main definitions

* `FurtherTheory.Faithful.stair`: the stair.

## Main results

* `FurtherTheory.Faithful.setIntegral_deriv_stair_mul`: the integral over a unit square.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The smooth stair of step `r`. -/
def stair (r x : ℝ) : ℝ :=
  ⌊x⌋ + Real.smoothTransition (Int.fract x / r)

/-- In each period the stair grows by one. -/
theorem stair_add_intCast (r x : ℝ) (n : ℤ) : stair r (x + n) = stair r x + n := by
  simp only [stair, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

variable {r : ℝ}

/-- The stair near a point. -/
theorem stair_eventuallyEq (hr : 0 < r) (hr1 : r < 1) (x : ℝ) :
    stair r =ᶠ[𝓝 x] fun y => ⌊x⌋ + Real.smoothTransition ((y - ⌊x⌋) / r) := by
  have h1 : (⌊x⌋ : ℝ) - 1 + r < x := by linarith [Int.floor_le x]
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one x)] with y hy
  rcases le_or_gt (⌊x⌋ : ℝ) y with h | h
  · have hf : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨h, hy.2⟩
    rw [stair, Int.fract, hf]
  · have hf : ⌊y⌋ = ⌊x⌋ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hy.1], by
      push_cast; linarith⟩
    rw [stair, Int.fract, hf, Real.smoothTransition.one_of_one_le,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
    · push_cast
      ring
    · rw [one_le_div hr]
      push_cast
      linarith [hy.1]

/-- The stair is smooth. -/
theorem contDiff_stair (hr : 0 < r) (hr1 : r < 1) : ContDiff ℝ ∞ (stair r) :=
  contDiff_iff_contDiffAt.2 fun x => ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_const.add (Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_id.sub contDiffAt_const).div_const r))) (stair_eventuallyEq hr hr1 x)

/-- The derivative of the stair is periodic. -/
theorem deriv_stair_add_intCast (r x : ℝ) (n : ℤ) :
    deriv (stair r) (x + n) = deriv (stair r) x := by
  rw [← deriv_comp_add_const, funext fun y => stair_add_intCast r y n, deriv_add_const]

/-- The stair grows near the integers only. -/
theorem fract_le_of_deriv_stair_ne_zero (hr : 0 < r) {x : ℝ} (h : deriv (stair r) x ≠ 0) :
    Int.fract x ≤ r := by
  by_contra! hlt
  refine h ?_
  have e : stair r =ᶠ[𝓝 x] fun _ => (⌊x⌋ : ℝ) + 1 := by
    have h1 : (⌊x⌋ : ℝ) + r < x := by linarith [Int.floor_add_fract x]
    filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one x)] with y hy
    have hf : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨by linarith [hy.1], hy.2⟩
    rw [stair, Int.fract, hf, Real.smoothTransition.one_of_one_le]
    rw [one_le_div hr]
    linarith [hy.1]
  rw [e.deriv_eq, deriv_const]

/-- The integral over a period. -/
theorem setIntegral_deriv_stair (hr : 0 < r) (hr1 : r < 1) (a x₀ : ℝ) :
    ∫ x in Ioc a (a + 1), deriv (stair r) (x - x₀) = 1 := by
  have hd := contDiff_stair hr hr1
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd.differentiable (by simp) x)
    ((hd.continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  have := stair_add_intCast r (a - x₀) 1
  rw [Int.cast_one, sub_add_eq_add_sub] at this
  linarith

/-- **The integral over a unit square** of the product of the derivatives of two stairs. -/
theorem setIntegral_deriv_stair_mul (hr : 0 < r) (hr1 : r < 1) (a b x₀ y₀ : ℝ) :
    ∫ w in Ioc a (a + 1) ×ℂ Ioc b (b + 1),
      deriv (stair r) (w.re - x₀) * deriv (stair r) (w.im - y₀) = 1 := by
  have e := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => deriv (stair r) (p.1 - x₀) * deriv (stair r) (p.2 - y₀))
    (Ioc a (a + 1) ×ˢ Ioc b (b + 1))
  refine e.trans ((setIntegral_prod_mul (fun x => deriv (stair r) (x - x₀))
    (fun y => deriv (stair r) (y - y₀)) _ _).trans ?_)
  rw [setIntegral_deriv_stair hr hr1, setIntegral_deriv_stair hr hr1, one_mul]

end FurtherTheory.Faithful
