/-
The slope of the tip of the straightened fold seen from the centre of its ball.
-/
import Canon.Lemmas.Lasagna.TwoHandle.FoldModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The slope of the tip

Seen from `(36/25, 0, 0, 0)` the radius of the straightened surface over the distance along the
axis increases towards the centre: the tip is star-shaped.

## Main results

* `Lasagna.FoldModel.exists_hasDerivAt_tipWidth`: the derivative that makes the slope increase.
* `Lasagna.FoldModel.strictMonoOn_tipSlope`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Lasagna.FoldModel

open FoldProfile

/-- The radius of the straightened surface at a height below the apex. -/
def tipWidth (x : ℝ) : ℝ := stretch x * paraboloidRadius x

theorem tipWidth_sq {x : ℝ} (hx : x ≤ 13 / 5) : tipWidth x ^ 2 = radiusSq x := by
  rw [tipWidth, mul_pow, paraboloidRadius, Real.sq_sqrt (by linarith), radiusSq]

theorem tipWidth_nonneg (x : ℝ) : 0 ≤ tipWidth x :=
  mul_nonneg (stretch_pos x).le (Real.sqrt_nonneg _)

theorem continuous_tipWidth : Continuous tipWidth :=
  contDiff_stretch.continuous.mul
    ((continuous_const.sub continuous_id).div_const 5).sqrt

theorem tipWidth_straight {x : ℝ} (h₁ : 29 / 50 ≤ x) (h₂ : x ≤ 43 / 50) :
    tipWidth x = 2 * x - 1 := by
  have ha : |x| = x := abs_of_nonneg (by linarith)
  rw [tipWidth, stretch_mul_paraboloidRadius (by rw [ha]; exact h₂),
    radius_straight (by rw [ha]; exact h₁), ha]

/-- **The slope increases**: the derivative of the radius is more than minus the slope. -/
theorem exists_hasDerivAt_tipWidth {x : ℝ} (h₁ : 29 / 50 < x) (h₂ : x < 36 / 25) :
    ∃ d, HasDerivAt tipWidth d x ∧ 0 < d * (36 / 25 - x) + tipWidth x := by
  have hx : x < 13 / 5 := by linarith
  have hb : 0 < (13 / 5 - x) / 5 := by linarith
  have hp := paraboloidRadius_pos hx
  have hps : paraboloidRadius x ^ 2 = (13 / 5 - x) / 5 := Real.sq_sqrt hb.le
  set u' := -(1 / (10 * paraboloidRadius x)) with hu'
  have hu : HasDerivAt paraboloidRadius u' x := by
    refine ((((hasDerivAt_id x).const_sub (13 / 5)).div_const 5).sqrt hb.ne').congr_deriv ?_
    show (-1 / 5 : ℝ) / (2 * paraboloidRadius x) = u'
    rw [hu']; field_simp; ring
  have hpos : 0 < u' * (36 / 25 - x) + paraboloidRadius x := by
    have e : u' * (36 / 25 - x) + paraboloidRadius x =
        (10 * paraboloidRadius x ^ 2 - (36 / 25 - x)) / (10 * paraboloidRadius x) := by
      rw [hu']; field_simp; ring
    rw [e, hps]
    exact div_pos (by linarith) (by positivity)
  rcases le_or_gt x (87 / 100) with hw | hw
  · have hW : Antitone fun y : ℝ => Real.smoothTransition (87 - 100 * y) := fun a b hab =>
      Real.smoothTransition.monotone (by linarith)
    have hnw : neckWeight =ᶠ[𝓝 x] fun y => Real.smoothTransition (87 - 100 * y) := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < x by linarith)] with y hy
      rw [neckWeight, abs_of_pos (mem_Ioi.1 hy)]
    have hwd : HasDerivAt neckWeight (deriv neckWeight x) x :=
      (contDiff_neckWeight.differentiable (by simp) x).hasDerivAt
    have hw0 : deriv neckWeight x ≤ 0 := by rw [hnw.deriv_eq]; exact hW.deriv_nonpos
    have hr : HasDerivAt radius 2 x := by
      refine HasDerivAt.congr_of_eventuallyEq ((((hasDerivAt_id x).const_mul 2).sub_const 1
        ).congr_deriv (mul_one 2)) ?_
      filter_upwards [Ioi_mem_nhds h₁] with y hy
      rw [radius_straight (by linarith [mem_Ioi.1 hy, le_abs_self y]),
        abs_of_pos (by linarith [mem_Ioi.1 hy])]
      rfl
    have he : tipWidth =ᶠ[𝓝 x] fun y => (1 - neckWeight y) * (13 / 10 * paraboloidRadius y) +
        neckWeight y * radius y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact stretch_mul_paraboloidRadius_eq hy
    refine ⟨_, (((hwd.const_sub 1).fun_mul (hu.const_mul (13 / 10))).fun_add
      (hwd.fun_mul hr)).congr_of_eventuallyEq he, ?_⟩
    rw [he.eq_of_nhds]
    have hle := radius_le_paraboloidRadius (x := x) (by linarith [le_abs_self x])
      (by rwa [abs_of_pos (by linarith)])
    obtain ⟨hn0, hn1⟩ := neckWeight_mem x
    have hrv : radius x = 2 * x - 1 := by
      rw [radius_straight (by linarith [le_abs_self x]), abs_of_pos (by linarith)]
    have key : 0 < (1 - neckWeight x) * (13 / 10 * (u' * (36 / 25 - x) + paraboloidRadius x)) +
        neckWeight x * (2 * (36 / 25 - x) + radius x) := by
      have h5 : 0 < 2 * (36 / 25 - x) + radius x := by rw [hrv]; linarith
      rcases hn1.eq_or_lt with e | l
      · rw [e]; simpa using h5
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
          (mul_nonneg hn0 h5.le)
    have h6 : 0 ≤ deriv neckWeight x * (radius x - 13 / 10 * paraboloidRadius x) *
        (36 / 25 - x) :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hw0 (by linarith)) (by linarith)
    nlinarith
  · have he : tipWidth =ᶠ[𝓝 x] fun y => 13 / 10 * paraboloidRadius y := by
      filter_upwards [Ioi_mem_nhds hw] with y hy
      rw [tipWidth, stretch_of_ge (by linarith [mem_Ioi.1 hy, le_abs_self y])]
    refine ⟨_, (hu.const_mul (13 / 10)).congr_of_eventuallyEq he, ?_⟩
    rw [he.eq_of_nhds]
    nlinarith

/-- **Seen from the centre of the ball around it the tip is star-shaped.** -/
theorem strictMonoOn_tipSlope :
    StrictMonoOn (fun x => tipWidth x / (36 / 25 - x)) (Ioo (29 / 50) (36 / 25)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx =>
    (continuous_tipWidth.continuousAt.div (continuous_const.sub continuous_id).continuousAt
      (sub_pos.2 hx.2).ne').continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  obtain ⟨d, hd, hpos⟩ := exists_hasDerivAt_tipWidth hx.1 hx.2
  have h : HasDerivAt (fun y => tipWidth y / (36 / 25 - y)) _ x :=
    hd.fun_div ((hasDerivAt_id x).const_sub (36 / 25)) (sub_pos.2 hx.2).ne'
  rw [h.deriv]
  exact div_pos (by simpa using hpos) (pow_pos (sub_pos.2 hx.2) 2)

end Lasagna.FoldModel

end
