/-
The invariant function of the loops of the trajectory on the flat torus.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A function of the trace with a given slope

The rate `g s = (s - 1/16) (1/8 - s)` has two simple zeros.  With `φ s = g s - 2 s²` the function
`H` of the cosine is chosen so that `- H' (cos s) sin s = φ s` for `s` between the zeros.

## Main definitions

* `GaugeAnalysis.TorusTrajectory.rate`, `GaugeAnalysis.TorusTrajectory.slope`: the functions `g` and `φ`.
* `GaugeAnalysis.TorusTrajectory.profileFun`: the function `H`.

## Main results

* `GaugeAnalysis.TorusTrajectory.deriv_profileFun_mul_sin`: its defining property.
* `GaugeAnalysis.TorusTrajectory.deriv_deriv_profileFun_mul_sin_sq`: the second derivative.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The rate `(s - 1/16) (1/8 - s)`. -/
def rate (s : ℝ) : ℝ := (s - 1 / 16) * (1 / 8 - s)

/-- The slope `rate s - 2 s²`. -/
def slope (s : ℝ) : ℝ := rate s - 2 * s ^ 2

/-- A primitive of the slope. -/
def slopePrimitive (s : ℝ) : ℝ := -s ^ 3 + 3 / 32 * s ^ 2 - s / 128

/-- The primitive has the slope as derivative. -/
theorem hasDerivAt_slopePrimitive (s : ℝ) : HasDerivAt slopePrimitive (slope s) s := by
  unfold slopePrimitive
  exact ((((hasDerivAt_pow 3 s).fun_neg).add ((hasDerivAt_pow 2 s).const_mul (3 / 32))).sub
    ((hasDerivAt_id s).div_const 128)).congr_deriv (by simp [slope, rate]; ring)

/-- The derivative of the slope. -/
theorem hasDerivAt_slope (s : ℝ) : HasDerivAt slope (3 / 16 - 6 * s) s := by
  unfold slope rate
  exact ((((hasDerivAt_id s).sub_const (1 / 16)).mul ((hasDerivAt_id s).const_sub (1 / 8))).sub
    ((hasDerivAt_pow 2 s).const_mul 2)).congr_deriv (by simp; ring)

/-- The cut-off round the cosines of `[1/16, 1/8]`, inside `(-1, 1)`. -/
def cosineBump : ContDiffBump (199 / 200 : ℝ) := ⟨1 / 240, 1 / 210, by norm_num, by norm_num⟩

/-- The function of the trace. -/
def profileFun (c : ℝ) : ℝ := cosineBump c * slopePrimitive (Real.arccos c)

/-- The function is smooth on the whole line. -/
theorem contDiff_profileFun : ContDiff ℝ ∞ profileFun := by
  refine contDiff_iff_contDiffAt.2 fun c => ?_
  by_cases h : c ∈ Ioo (-1 : ℝ) 1
  · have hp : ContDiff ℝ ∞ slopePrimitive := by unfold slopePrimitive; fun_prop
    exact cosineBump.contDiff.contDiffAt.mul
      (hp.contDiffAt.comp c (Real.contDiffAt_arccos h.1.ne' h.2.ne))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hball : c ∉ Metric.closedBall (199 / 200 : ℝ) (1 / 210) := fun hc => h (by
      rw [Real.closedBall_eq_Icc] at hc
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hball] with x hx
    have : cosineBump x = 0 := cosineBump.zero_of_le_dist
      (not_le.1 (fun h' => hx (Metric.mem_closedBall.2 h'))).le
    simp [profileFun, this]

/-- The cosines of the interval lie in the interior of the plateau. -/
theorem cos_mem_plateau {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    Real.cos s ∈ Ioo (199 / 200 - 1 / 240 : ℝ) (199 / 200 + 1 / 240) := by
  have hπ := Real.pi_gt_three
  have hc : Real.cos s ≤ Real.cos (1 / 16) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hs.2]) hs.1
  have hsin : (31 / 1000 : ℝ) ≤ Real.sin (1 / 32) :=
    le_trans (by norm_num) (Real.sin_gt_sub_cube (x := (1 / 32 : ℝ)) (by norm_num)).le
  have h2 : Real.cos (1 / 16) = 1 - 2 * Real.sin (1 / 32) ^ 2 := by
    rw [show (1 / 16 : ℝ) = 2 * (1 / 32) by norm_num, Real.cos_two_mul, Real.cos_sq']
    ring
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  exact ⟨by nlinarith [hs.1, hs.2], by nlinarith⟩

/-- Near the cosines of the interval the function is the primitive of the slope at the angle. -/
theorem profileFun_eventually_eq {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    (fun r => profileFun (Real.cos r)) =ᶠ[𝓝 s] slopePrimitive := by
  have hπ := Real.pi_gt_three
  filter_upwards [Real.continuous_cos.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (cos_mem_plateau hs)),
    isOpen_Ioo.mem_nhds (show s ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)] with r hr hr'
  have hb : cosineBump (Real.cos r) = 1 := cosineBump.one_of_mem_closedBall (by
    rw [Real.closedBall_eq_Icc]
    exact ⟨hr.1.le, hr.2.le⟩)
  simp [profileFun, hb, Real.arccos_cos hr'.1.le (by linarith [hr'.2])]

/-- **The slope.** -/
theorem deriv_profileFun_mul_sin {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    deriv profileFun (Real.cos s) * Real.sin s = -slope s := by
  have h1 := ((contDiff_profileFun.differentiable (by simp) (Real.cos s)).hasDerivAt.comp s
    (Real.hasDerivAt_cos s)).congr_of_eventuallyEq (profileFun_eventually_eq hs).symm
  have h2 := h1.unique (hasDerivAt_slopePrimitive s)
  linarith

/-- The slope on a neighbourhood of the interval. -/
theorem deriv_profileFun_mul_sin_eventually {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    (fun r => deriv profileFun (Real.cos r) * Real.sin r) =ᶠ[𝓝 s] fun r => -slope r := by
  filter_upwards [(profileFun_eventually_eq hs).eventuallyEq_nhds] with r hr
  have h1 := ((contDiff_profileFun.differentiable (by simp) (Real.cos r)).hasDerivAt.comp r
    (Real.hasDerivAt_cos r)).congr_of_eventuallyEq hr.symm
  have h2 := h1.unique (hasDerivAt_slopePrimitive r)
  linarith

/-- **The second derivative.** -/
theorem deriv_deriv_profileFun_mul_sin_sq {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    deriv (deriv profileFun) (Real.cos s) * Real.sin s ^ 2 =
      3 / 16 - 6 * s + deriv profileFun (Real.cos s) * Real.cos s := by
  have hd : Differentiable ℝ (deriv profileFun) :=
    (contDiff_infty_iff_deriv.1 contDiff_profileFun).2.differentiable (by simp)
  have h1 := (((hd (Real.cos s)).hasDerivAt.comp s (Real.hasDerivAt_cos s)).mul
    (Real.hasDerivAt_sin s)).congr_of_eventuallyEq
      (deriv_profileFun_mul_sin_eventually hs).symm
  have h2 := h1.unique (hasDerivAt_slope s).fun_neg
  simp only [Function.comp_apply] at h2
  linear_combination -h2

/-- **The bounds** on the interval. -/
theorem abs_deriv_profileFun_le {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) :
    |deriv profileFun (Real.cos s)| ≤ 1 ∧
      |deriv (deriv profileFun) (Real.cos s)| * Real.sin s ^ 2 ≤ 2 := by
  have hπ := Real.pi_gt_three
  have hsin : s / 2 ≤ Real.sin s :=
    le_trans (by nlinarith [hs.1, hs.2, mul_le_mul hs.2 hs.2 (by linarith [hs.1]) (by norm_num)])
      (Real.sin_gt_sub_cube (x := s) (by linarith [hs.1])).le
  have hpos : 0 < Real.sin s := by linarith [hs.1]
  have hφ : |slope s| ≤ 1 / 32 := abs_le.2 ⟨by unfold slope rate; nlinarith [hs.1, hs.2],
    by unfold slope rate; nlinarith [hs.1, hs.2]⟩
  have h1 : |deriv profileFun (Real.cos s)| ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← abs_of_pos hpos, ← abs_mul, deriv_profileFun_mul_sin hs, abs_neg, abs_of_pos hpos,
      one_mul]
    linarith [hs.1]
  refine ⟨h1, ?_⟩
  rw [← abs_of_nonneg (sq_nonneg (Real.sin s)), ← abs_mul,
    deriv_deriv_profileFun_mul_sin_sq hs]
  refine (abs_add_le _ _).trans ?_
  have h2 : |deriv profileFun (Real.cos s) * Real.cos s| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) (Real.abs_cos_le_one s)
  have h3 : |3 / 16 - 6 * s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  linarith

end GaugeAnalysis.TorusTrajectory

end
