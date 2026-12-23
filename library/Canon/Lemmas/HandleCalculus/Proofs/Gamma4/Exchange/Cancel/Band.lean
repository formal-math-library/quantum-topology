/-
The functions of the slab along the path of a cancellation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Functions

/-!
# The slab along a cancellation

In the chart of the cancellation and in relative heights, one affine family of functions joins
the slab with the capped loop to a slab without horizontal points. All its coefficients grow with
the height, so all its horizontal zeros have one sign, and at the end there is none.

## Main results

* `HandleCalculus.Gamma4.CancelFunctions.deriv_bandFun_pos`
* `HandleCalculus.Gamma4.CancelFunctions.fderiv_bandFun_one_ne_zero`
* `HandleCalculus.Gamma4.CancelFunctions.bandFun_mem_iff`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

open Canon.Alexander (capProfile)

namespace HandleCalculus.Gamma4

/-- How much the cap has closed at a relative height, for a cap of relative size `σ`. -/
def capLift (σ z : ℝ) : ℝ :=
  1 - capProfile ((z - 3) / σ + 2)

/-- The raise at the start: it begins above the top of the cap. -/
def lateRamp (σ z : ℝ) : ℝ :=
  2 * Real.smoothTransition ((z - (3 - σ)) / (σ / 2))

/-- The raise at the end: it grows all the way from `3/5`. -/
def earlyRamp (σ z : ℝ) : ℝ :=
  2 * Real.smoothTransition ((z - 3 / 5) / (12 / 5 - σ / 2))

/-- The closing of the cap is smooth. -/
theorem contDiff_capLift (σ : ℝ) : ContDiff ℝ ∞ (capLift σ) :=
  contDiff_const.sub (Canon.Alexander.contDiff_capProfile.comp
    (((contDiff_id.sub contDiff_const).div_const σ).add contDiff_const))

/-- The late ramp is smooth. -/
theorem contDiff_lateRamp (σ : ℝ) : ContDiff ℝ ∞ (lateRamp σ) :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- The early ramp is smooth. -/
theorem contDiff_earlyRamp (σ : ℝ) : ContDiff ℝ ∞ (earlyRamp σ) :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- The cap closes by a nonnegative amount. -/
theorem capLift_nonneg (σ z : ℝ) : 0 ≤ capLift σ z :=
  sub_nonneg.2 (Canon.Alexander.capProfile_le_one _)

/-- Below the cap nothing has closed. -/
theorem capLift_of_le {σ z : ℝ} (hσ : 0 < σ) (h : z ≤ 3 - 2 * σ) : capLift σ z = 0 := by
  have h' : (z - 3) / σ + 2 ≤ 0 := by
    have : (z - 3) / σ ≤ -2 := by rw [div_le_iff₀ hσ]; linarith
    linarith
  rw [capLift, Canon.Alexander.capProfile_of_nonpos h', sub_self]

/-- Above the top of the cap more than the whole disc has closed. -/
theorem one_lt_capLift {σ z : ℝ} (hσ : 0 < σ) (h : 3 - σ < z) : 1 < capLift σ z := by
  have h' : 1 < (z - 3) / σ + 2 := by
    have : -1 < (z - 3) / σ := by rw [lt_div_iff₀ hσ]; linarith
    linarith
  rw [capLift, Canon.Alexander.capProfile_eq_mul]
  nlinarith [Canon.Alexander.capFactor_pos ((z - 3) / σ + 2)]

/-- The late ramp lies between zero and two. -/
theorem lateRamp_mem_Icc (σ z : ℝ) : lateRamp σ z ∈ Icc (0 : ℝ) 2 := by
  rw [lateRamp, mem_Icc]
  constructor <;> linarith [Real.smoothTransition.nonneg ((z - (3 - σ)) / (σ / 2)),
    Real.smoothTransition.le_one ((z - (3 - σ)) / (σ / 2))]

/-- The late ramp is zero up to the top of the cap. -/
theorem lateRamp_of_le {σ z : ℝ} (hσ : 0 < σ) (h : z ≤ 3 - σ) : lateRamp σ z = 0 := by
  rw [lateRamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- The late ramp is two from half way between the top of the cap and `3`. -/
theorem lateRamp_of_ge {σ z : ℝ} (hσ : 0 < σ) (h : 3 - σ / 2 ≤ z) : lateRamp σ z = 2 := by
  rw [lateRamp, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]

/-- The early ramp lies between zero and two. -/
theorem earlyRamp_mem_Icc (σ z : ℝ) : earlyRamp σ z ∈ Icc (0 : ℝ) 2 := by
  rw [earlyRamp, mem_Icc]
  constructor <;> linarith [Real.smoothTransition.nonneg ((z - 3 / 5) / (12 / 5 - σ / 2)),
    Real.smoothTransition.le_one ((z - 3 / 5) / (12 / 5 - σ / 2))]

/-- The early ramp is zero up to `3/5`. -/
theorem earlyRamp_of_le {σ z : ℝ} (hσ : σ ≤ 1 / 20) (h : z ≤ 3 / 5) : earlyRamp σ z = 0 := by
  rw [earlyRamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

/-- The early ramp is two from half way between the top of the cap and `3`. -/
theorem earlyRamp_of_ge {σ z : ℝ} (hσ : σ ≤ 1 / 20) (h : 3 - σ / 2 ≤ z) : earlyRamp σ z = 2 := by
  rw [earlyRamp, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]

/-- The early ramp is at least one from `9/5`. -/
theorem one_le_earlyRamp {σ z : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 20) (h : 9 / 5 ≤ z) :
    1 ≤ earlyRamp σ z := by
  have h1 : (1 / 2 : ℝ) ≤ (z - 3 / 5) / (12 / 5 - σ / 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h2 := Real.smoothTransition.monotone h1
  rw [Canon.smoothTransition_half] at h2
  rw [earlyRamp]
  linarith

/-- The cap closes and the ramps rise with the height. -/
theorem monotone_ramps {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 20) :
    Monotone (capLift σ) ∧ Monotone (lateRamp σ) ∧ Monotone (earlyRamp σ) := by
  refine ⟨fun a b hab => sub_le_sub_left (Canon.Alexander.antitone_capProfile ?_) _,
    fun a b hab => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) zero_le_two,
    fun a b hab => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_) zero_le_two⟩
  · gcongr
  · gcongr
  · have : (0 : ℝ) < 12 / 5 - σ / 2 := by linarith
    gcongr

/-- Above its foot the cap closes strictly. -/
theorem deriv_capLift_pos {σ z : ℝ} (hσ : 0 < σ) (h : 3 - 2 * σ < z) : 0 < deriv (capLift σ) z := by
  have h' : 0 < (z - 3) / σ + 2 := by
    have : -2 < (z - 3) / σ := by rw [lt_div_iff₀ hσ]; linarith
    linarith
  have hd : HasDerivAt (capLift σ) (-(deriv capProfile ((z - 3) / σ + 2) * (1 / σ))) z :=
    ((Canon.Alexander.contDiff_capProfile.differentiable (by simp) _).hasDerivAt.comp z
      ((((hasDerivAt_id' z).sub_const 3).div_const σ).add_const 2)).const_sub 1
  rw [hd.deriv, ← neg_mul]
  exact mul_pos (neg_pos.2 (Canon.Alexander.deriv_capProfile_neg h')) (by positivity)

/-- The early ramp rises strictly where it varies. -/
theorem deriv_earlyRamp_pos {σ z : ℝ} (hσ : σ ≤ 1 / 20) (h1 : 3 / 5 < z) (h2 : z < 3 - σ / 2) :
    0 < deriv (earlyRamp σ) z := by
  have hL : (0 : ℝ) < 12 / 5 - σ / 2 := by linarith
  have hd : HasDerivAt (earlyRamp σ)
      (2 * (deriv Real.smoothTransition ((z - 3 / 5) / (12 / 5 - σ / 2)) *
        (1 / (12 / 5 - σ / 2)))) z :=
    (((Canon.hasDerivAt_smoothTransition _).comp z
      (((hasDerivAt_id' z).sub_const (3 / 5)).div_const (12 / 5 - σ / 2)))).const_mul 2
  rw [hd.deriv]
  refine mul_pos two_pos (mul_pos (Canon.deriv_smoothTransition_pos (div_pos (by linarith) hL) ?_)
    (by positivity))
  rw [div_lt_one hL]
  linarith

namespace CancelFunctions

variable {X : SaddlePair} {c : Cut} (D : CancelFunctions X c)

/-- The function at given weights. -/
def sliceFun (b q a : ℝ) (w : ℂ) : ℝ :=
  D.top w + b * saddleBump w + q * D.capMul w + a * D.raise w

/-- The weight of the bump along the family. -/
def bumpWeight (u z : ℝ) : ℝ :=
  (1 - u) * (saddleWeight (z - 3 / 2) - 1 / 100) + u * (saddleWeight (z - 23 / 10) - 1 / 100)

/-- The weight of the raise along the family. -/
def raiseWeight (σ u z : ℝ) : ℝ :=
  (1 - u) * lateRamp σ z + u * earlyRamp σ z

/-- The family in the chart and relative heights. -/
def bandFun (σ u : ℝ) (q : ℂ × ℝ) : ℝ :=
  D.sliceFun (bumpWeight u q.2) (capLift σ q.2) (raiseWeight σ u q.2) q.1

/-- The weight of the bump is smooth in the height. -/
theorem contDiff_bumpWeight (u : ℝ) : ContDiff ℝ ∞ (bumpWeight u) :=
  (contDiff_const.mul
    ((contDiff_saddleWeight.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).add
    (contDiff_const.mul
      ((contDiff_saddleWeight.comp (contDiff_id.sub contDiff_const)).sub contDiff_const))

/-- The weight of the raise is smooth in the height. -/
theorem contDiff_raiseWeight (σ u : ℝ) : ContDiff ℝ ∞ (raiseWeight σ u) :=
  (contDiff_const.mul (contDiff_lateRamp σ)).add (contDiff_const.mul (contDiff_earlyRamp σ))

/-- The family is smooth in point and height. -/
theorem contDiff_bandFun (σ u : ℝ) : ContDiff ℝ ∞ (D.bandFun σ u) :=
  (((D.contDiff_top.comp contDiff_fst).add (((contDiff_bumpWeight u).comp contDiff_snd).mul
    (contDiff_saddleBump.comp contDiff_fst))).add (((contDiff_capLift σ).comp contDiff_snd).mul
    (D.contDiff_capMul.comp contDiff_fst))).add
    (((contDiff_raiseWeight σ u).comp contDiff_snd).mul (D.contDiff_raise.comp contDiff_fst))

/-- The family is affine. -/
theorem bandFun_eq (σ u : ℝ) (q : ℂ × ℝ) :
    D.bandFun σ u q = (1 - u) * D.bandFun σ 0 q + u * D.bandFun σ 1 q := by
  simp only [bandFun, sliceFun, bumpWeight, raiseWeight]
  ring

/-- The horizontal differential is that of the function at the weights of the height. -/
theorem fderiv_bandFun_fst (σ u : ℝ) (w : ℂ) (z : ℝ) (v : ℂ) :
    fderiv ℝ (D.bandFun σ u) (w, z) (v, 0) =
      fderiv ℝ (D.sliceFun (bumpWeight u z) (capLift σ z) (raiseWeight σ u z)) w v := by
  have h := ((D.contDiff_bandFun σ u).differentiable (by simp) (w, z)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w z)
  rw [show D.sliceFun (bumpWeight u z) (capLift σ z) (raiseWeight σ u z) =
    D.bandFun σ u ∘ fun y => (y, z) from rfl, h.fderiv]
  rfl

/-- The vertical derivative. -/
theorem fderiv_bandFun_snd (σ u : ℝ) (w : ℂ) (z : ℝ) :
    fderiv ℝ (D.bandFun σ u) (w, z) (0, 1) = deriv (bumpWeight u) z * saddleBump w +
      deriv (capLift σ) z * D.capMul w + deriv (raiseWeight σ u) z * D.raise w := by
  have h1 : HasDerivAt (fun t => D.bandFun σ u (w, t))
      (fderiv ℝ (D.bandFun σ u) (w, z) (0, 1)) z :=
    ((D.contDiff_bandFun σ u).differentiable (by simp) (w, z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z w).prodMk (hasDerivAt_id' z))
  have h2 : HasDerivAt (fun t => D.bandFun σ u (w, t)) (deriv (bumpWeight u) z * saddleBump w +
      deriv (capLift σ) z * D.capMul w + deriv (raiseWeight σ u) z * D.raise w) z :=
    (((((contDiff_bumpWeight u).differentiable (by simp) z).hasDerivAt.mul_const
      (saddleBump w)).const_add (D.top w)).add
      (((contDiff_capLift σ).differentiable (by simp) z).hasDerivAt.mul_const (D.capMul w))).add
      (((contDiff_raiseWeight σ u).differentiable (by simp) z).hasDerivAt.mul_const (D.raise w))
  exact h1.unique h2

/-- The weight of the bump lies between `-1/50` and zero. -/
theorem bumpWeight_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    bumpWeight u z ∈ Icc (-(1 / 50) : ℝ) 0 := by
  obtain ⟨a0, a1⟩ := saddleWeight_mem_Icc (z - 3 / 2)
  obtain ⟨b0, b1⟩ := saddleWeight_mem_Icc (z - 23 / 10)
  rw [bumpWeight]
  constructor <;> nlinarith [hu.1, hu.2]

/-- From `14/5` the bump has weight zero. -/
theorem bumpWeight_of_ge (u : ℝ) {z : ℝ} (h : 14 / 5 ≤ z) : bumpWeight u z = 0 := by
  rw [bumpWeight, saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
  ring

/-- Up to `1` the bump has weight `-1/50`. -/
theorem bumpWeight_of_le (u : ℝ) {z : ℝ} (h : z ≤ 1) : bumpWeight u z = -(1 / 50) := by
  rw [bumpWeight, saddleWeight_of_le (by linarith), saddleWeight_of_le (by linarith)]
  ring

variable {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 20)
include hσ0 hσ

omit hσ0 hσ in
/-- The weight of the raise is nonnegative. -/
theorem raiseWeight_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ raiseWeight σ u z :=
  add_nonneg (mul_nonneg (by linarith [hu.2]) (lateRamp_mem_Icc σ z).1)
    (mul_nonneg hu.1 (earlyRamp_mem_Icc σ z).1)

/-- All the weights grow with the height. -/
theorem derivs_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 ≤ deriv (bumpWeight u) z ∧ 0 ≤ deriv (capLift σ) z ∧ 0 ≤ deriv (raiseWeight σ u) z := by
  obtain ⟨m1, m2, m3⟩ := monotone_ramps hσ0 hσ
  refine ⟨Monotone.deriv_nonneg fun a b hab => ?_, m1.deriv_nonneg,
    Monotone.deriv_nonneg fun a b hab => ?_⟩
  · have e1 := monotone_saddleWeight (sub_le_sub_right hab (3 / 2 : ℝ))
    have e2 := monotone_saddleWeight (sub_le_sub_right hab (23 / 10 : ℝ))
    simp only [bumpWeight]
    nlinarith [hu.1, hu.2]
  · simp only [raiseWeight]
    nlinarith [hu.1, hu.2, m2 hab, m3 hab]

omit hσ0 hσ in
/-- A critical zero of the top section with some bump is the saddle at its level. -/
theorem eq_zero_of_critical_top {b : ℝ} (hb : b ∈ Icc (-(1 / 50) : ℝ) 0) {w : ℂ}
    (h0 : D.top w + b * saddleBump w = 0)
    (hd : fderiv ℝ (fun y => D.top y + b * saddleBump y) w = 0) : w = 0 ∧ b = -(1 / 100) := by
  rcases lt_or_ge ‖w‖ (3 / 2) with hw | hw
  · have hev : (fun y => D.top y + b * saddleBump y) =ᶠ[𝓝 w] modelSection (1 / 100 + b) :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const hw).mono fun y hy => by
        simp only
        rw [D.top_eq y hy.le, modelSection_add]
    rw [hev.fderiv_eq] at hd
    have hw0 := eq_zero_of_fderiv_modelSection (s := 1 / 100 + b)
      (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (by linarith [(abs_le.1 (Complex.abs_re_le_norm w)).1]) hd
    refine ⟨hw0, ?_⟩
    rw [hw0, D.top_eq 0 (by rw [norm_zero]; norm_num), modelSection_eq (by simp),
      saddleBump_eq_one (by simp), saddleForm] at h0
    simp at h0
    linarith
  · exfalso
    have hev : (fun y => D.top y + b * saddleBump y) =ᶠ[𝓝 w] D.top :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt
        (show (1 : ℝ) < ‖w‖ by linarith)).mono fun y hy => by simp [saddleBump_eq_zero hy.le]
    exact D.fderiv_top_ne_zero w (hev.eq_of_nhds ▸ h0) (hev.fderiv_eq.symm.trans hd)

omit hσ0 hσ in
/-- A critical zero lies where the raise is positive. -/
theorem raise_pos_of_critical {b q a : ℝ} (hb : b ∈ Icc (-(1 / 50) : ℝ) 0) {w : ℂ}
    (h0 : D.sliceFun b q a w = 0) (hd : fderiv ℝ (D.sliceFun b q a) w = 0) : 0 < D.raise w := by
  by_contra! hle
  have hr : D.raise w = 0 := le_antisymm hle (D.raise_nonneg w)
  have hcap : D.capMul w = 0 := by_contra fun h => (D.raise_pos_of_capMul w h).not_ge hle
  have hr' : fderiv ℝ D.raise w = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => hr ▸ D.raise_nonneg y)
  have hcap' : fderiv ℝ D.capMul w = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => hcap ▸ D.capMul_nonneg y)
  have hd1 : DifferentiableAt ℝ (fun y => D.top y + b * saddleBump y) w :=
    (D.contDiff_top.add (contDiff_const.mul contDiff_saddleBump)).differentiable (by simp) w
  have hc1 := D.contDiff_capMul.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) w
  have hr1 := D.contDiff_raise.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) w
  have e : fderiv ℝ (D.sliceFun b q a) w =
      fderiv ℝ (fun y => D.top y + b * saddleBump y) w := by
    show fderiv ℝ (fun y => D.top y + b * saddleBump y + q * D.capMul y + a * D.raise y) w = _
    rw [fderiv_fun_add (hd1.fun_add (hc1.const_mul q)) (hr1.const_mul a),
      fderiv_fun_add hd1 (hc1.const_mul q), fderiv_const_mul hc1, fderiv_const_mul hr1, hcap', hr',
      smul_zero, smul_zero, add_zero, add_zero]
  obtain ⟨hw, -⟩ := D.eq_zero_of_critical_top hb (by simpa [sliceFun, hr, hcap] using h0)
    (e ▸ hd)
  rw [hw] at hr
  exact D.raise_pos_zero.ne' hr

omit hσ0 hσ in
/-- With the cap begun a zero under the raise is on the cap. -/
theorem capMul_pos_of_zero {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : 0 < D.raise w)
    (h0 : D.sliceFun 0 q 0 w = 0) : 0 < D.capMul w := by
  by_cases hD : w ∈ modelDisc
  · exact (D.capMul_pos w hD).1
  · exfalso
    have := D.top_pos w hw hD
    simp only [sliceFun, zero_mul, add_zero] at h0
    nlinarith [D.capMul_nonneg w]

/-- **Along the family every horizontal zero has one sign.** -/
theorem deriv_bandFun_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {w : ℂ} {z : ℝ}
    (h0 : D.bandFun σ u (w, z) = 0) (hd : ∀ v, fderiv ℝ (D.bandFun σ u) (w, z) (v, 0) = 0) :
    0 < fderiv ℝ (D.bandFun σ u) (w, z) (0, 1) := by
  set b := bumpWeight u z
  set q := capLift σ z
  set a := raiseWeight σ u z
  have h0' : D.sliceFun b q a w = 0 := h0
  have hd' : fderiv ℝ (D.sliceFun b q a) w = 0 := ContinuousLinearMap.ext fun v => by
    rw [← D.fderiv_bandFun_fst, hd]
    rfl
  have hb := bumpWeight_mem_Icc hu z
  have hraise := D.raise_pos_of_critical hb h0' hd'
  obtain ⟨d1, d2, d3⟩ := derivs_nonneg hσ0 hσ hu z
  rw [D.fderiv_bandFun_snd]
  have hB := (saddleBump_mem_Icc w).1
  have hcap := D.capMul_nonneg w
  have hq0 : 0 ≤ q := capLift_nonneg σ z
  -- strictly increasing raise
  by_cases hin : u ≠ 0 ∧ 3 / 5 < z ∧ z < 3 - σ / 2
  · obtain ⟨hu0, hz1, hz2⟩ := hin
    have hpos : 0 < deriv (raiseWeight σ u) z := by
      have hl := ((contDiff_lateRamp σ).differentiable (by simp) z).hasDerivAt
      have he := ((contDiff_earlyRamp σ).differentiable (by simp) z).hasDerivAt
      have hh : HasDerivAt (raiseWeight σ u) _ z := (hl.const_mul (1 - u)).add (he.const_mul u)
      rw [hh.deriv]
      have h1 := (monotone_ramps hσ0 hσ).2.1.deriv_nonneg (x := z)
      have h2 := deriv_earlyRamp_pos hσ hz1 hz2
      have hu1 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      nlinarith [hu.2]
    nlinarith [mul_nonneg d1 hB, mul_nonneg d2 hcap, mul_pos hpos hraise]
  -- otherwise the weights are those of the start
  have hweights : (z ≤ 3 / 5 ∧ b = -(1 / 50) ∧ q = 0 ∧ a = 0) ∨
      (3 - σ / 2 ≤ z ∧ b = 0 ∧ 1 < q ∧ a = 2) ∨ u = 0 := by
    rcases eq_or_ne u 0 with h | h
    · exact .inr (.inr h)
    rcases le_or_gt z (3 / 5) with h1 | h1
    · refine .inl ⟨h1, bumpWeight_of_le u (by linarith), capLift_of_le hσ0 (by linarith), ?_⟩
      simp only [a, raiseWeight, lateRamp_of_le hσ0 (by linarith : z ≤ 3 - σ),
        earlyRamp_of_le hσ h1]
      ring
    · have h2 : 3 - σ / 2 ≤ z := not_lt.1 fun h2 => hin ⟨h, h1, h2⟩
      refine .inr (.inl ⟨h2, bumpWeight_of_ge u (by linarith), one_lt_capLift hσ0 (by linarith),
        ?_⟩)
      simp only [a, raiseWeight, lateRamp_of_ge hσ0 h2, earlyRamp_of_ge hσ h2]
      ring
  have hflat : ∀ b' ∈ Icc (-(1 / 50) : ℝ) 0, D.sliceFun b' 0 0 w = 0 →
      fderiv ℝ (D.sliceFun b' 0 0) w = 0 → w = 0 ∧ b' = -(1 / 100) := fun b' hb' e1 e2 => by
    have e : D.sliceFun b' 0 0 = fun y => D.top y + b' * saddleBump y :=
      funext fun y => by simp [sliceFun]
    rw [e] at e1 e2
    exact D.eq_zero_of_critical_top hb' e1 e2
  rcases hweights with ⟨-, hb2, hq2, ha2⟩ | ⟨-, hb2, hq2, ha2⟩ | rfl
  · rw [hq2, ha2] at h0' hd'
    have := (hflat b hb h0' hd').2
    rw [hb2] at this
    norm_num at this
  · exfalso
    simp only [sliceFun, hb2, ha2] at h0'
    nlinarith [D.top_add_raise_pos w hraise]
  · have hba : a = lateRamp σ z := by simp only [a, raiseWeight]; ring
    have hbb : b = saddleWeight (z - 3 / 2) - 1 / 100 := by simp only [b, bumpWeight]; ring
    rcases eq_or_lt_of_le hq0 with hq | hq
    · -- at the saddle
      have hz : z ≤ 3 - σ := by
        by_contra! h
        linarith [one_lt_capLift hσ0 h, hq.symm.le]
      rw [← hq, hba, lateRamp_of_le hσ0 hz] at h0' hd'
      obtain ⟨hw, hb2⟩ := hflat b hb h0' hd'
      have hz0 : z - 3 / 2 = 0 := saddleWeight_eq_zero_iff.1 (by linarith)
      have hpos : 0 < deriv (bumpWeight 0) z := by
        have h : HasDerivAt (bumpWeight 0) (deriv saddleWeight (z - 3 / 2) * 1) z := by
          have h1 := ((contDiff_saddleWeight.differentiable (by simp) _).hasDerivAt.comp z
            ((hasDerivAt_id' z).sub_const (3 / 2 : ℝ))).sub_const (1 / 100 : ℝ)
          refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
          simp only [bumpWeight, comp_def]
          ring
        rw [h.deriv, hz0, mul_one]
        exact deriv_saddleWeight_zero_pos
      rw [hw] at hraise hcap ⊢
      rw [saddleBump_eq_one (by simp), mul_one]
      nlinarith [mul_nonneg d2 hcap, mul_nonneg d3 hraise.le]
    · -- the cap
      have hz : 3 - 2 * σ < z := not_le.1 fun h => hq.ne' (capLift_of_le hσ0 h)
      have hb0 : b = 0 := bumpWeight_of_ge 0 (by linarith)
      rcases le_or_gt z (3 - σ) with hz' | hz'
      · rw [hb0, hba, lateRamp_of_le hσ0 hz'] at h0' hd'
        have hc := D.capMul_pos_of_zero hq hraise h0'
        nlinarith [mul_nonneg d1 hB, mul_pos (deriv_capLift_pos hσ0 hz) hc,
          mul_nonneg d3 hraise.le]
      · exfalso
        have hq1 := one_lt_capLift hσ0 hz'
        have ha0 : 0 ≤ a := raiseWeight_nonneg hu z
        simp only [sliceFun, hb0] at h0'
        by_cases hD : w ∈ modelDisc
        · obtain ⟨hc, he⟩ := D.capMul_pos w hD
          rw [he] at h0'
          nlinarith [mul_nonneg ha0 hraise.le, sq_nonneg ‖c.chart.symm (D.plane w)‖,
            mul_pos hc (show 0 < q - 1 by linarith)]
        · nlinarith [D.top_pos w hraise hD, mul_nonneg ha0 hraise.le]

/-- **At the end no zero is horizontal.** -/
theorem fderiv_bandFun_one_ne_zero {w : ℂ} {z : ℝ} (h0 : D.bandFun σ 1 (w, z) = 0) :
    ∃ v, fderiv ℝ (D.bandFun σ 1) (w, z) (v, 0) ≠ 0 := by
  by_contra! hd
  set b := bumpWeight 1 z
  set q := capLift σ z
  set a := raiseWeight σ 1 z
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0' : D.sliceFun b q a w = 0 := h0
  have hd' : fderiv ℝ (D.sliceFun b q a) w = 0 := ContinuousLinearMap.ext fun v => by
    rw [← D.fderiv_bandFun_fst, hd]
    rfl
  have hb : b ∈ Icc (-(1 / 50) : ℝ) 0 := bumpWeight_mem_Icc hu z
  have hraise := D.raise_pos_of_critical hb h0' hd'
  have ha : a = earlyRamp σ z := by simp only [a, raiseWeight]; ring
  rcases eq_or_lt_of_le (capLift_nonneg σ z) with hq | hq
  · have hq' : q = 0 := hq.symm
    rw [hq'] at h0' hd'
    have e : D.sliceFun b 0 a = fun y => D.top y + b * saddleBump y + a * D.raise y :=
      funext fun y => by simp [sliceFun]
    rw [e] at h0' hd'
    refine D.fderiv_ne_zero w hraise b a hb (raiseWeight_nonneg hu z) (fun ha1 => ?_)
      h0' hd'
    have hz : z < 9 / 5 := not_le.1 fun h => by linarith [one_le_earlyRamp hσ0 hσ h]
    simp only [b, bumpWeight, saddleWeight_of_le (by linarith : z - 23 / 10 ≤ -1 / 2)]
    ring
  · have hz : 3 - 2 * σ < z := not_le.1 fun h => hq.ne' (capLift_of_le hσ0 h)
    have hb0 : b = 0 := bumpWeight_of_ge 1 (by linarith)
    have ha1 : 1 ≤ a := ha ▸ one_le_earlyRamp hσ0 hσ (by linarith)
    simp only [sliceFun, hb0] at h0'
    nlinarith [D.top_add_raise_pos w hraise, mul_nonneg hq.le (D.capMul_nonneg w)]

/-- The family is constant off the support. -/
theorem bandFun_one_eq {w : ℂ} {z : ℝ}
    (h : w ∉ D.support ∨ z ∉ Icc (3 / 5) (3 - σ / 2)) :
    D.bandFun σ 1 (w, z) = D.bandFun σ 0 (w, z) := by
  simp only [bandFun, sliceFun]
  rcases h with h | h
  · have hr : D.raise w = 0 := by_contra fun h' => h (D.mem_support w h')
    have hB : saddleBump w = 0 := saddleBump_eq_zero <| not_lt.1 fun h' =>
      h (D.ball_subset_support (mem_closedBall_zero_iff.2 h'.le))
    simp [hr, hB]
  · rcases not_and_or.1 h with h | h
    · have hz : z ≤ 3 / 5 := (not_le.1 h).le
      simp [bumpWeight_of_le _ (by linarith : z ≤ 1), raiseWeight,
        lateRamp_of_le hσ0 (by linarith : z ≤ 3 - σ), earlyRamp_of_le hσ hz]
    · have hz : 3 - σ / 2 ≤ z := (not_le.1 h).le
      simp [bumpWeight_of_ge _ (by linarith : 14 / 5 ≤ z), raiseWeight,
        lateRamp_of_ge hσ0 hz, earlyRamp_of_ge hσ hz]

omit hσ0 hσ in
/-- The bump in the chart of the saddle is the bump in the chart of the cancellation. -/
theorem saddleBump_plane (w : ℂ) : saddleBump ((X.chart 0).symm (D.plane w)) = saddleBump w := by
  by_cases hw : ‖w‖ ≤ 3 / 2
  · rw [D.plane_eq w hw, (X.chart 0).symm_apply_apply]
  · rw [saddleBump_eq_zero (by linarith [not_le.1 hw] : (1 : ℝ) ≤ ‖w‖)]
    refine saddleBump_eq_zero (not_lt.1 fun h => hw ?_)
    have e : D.plane ((X.chart 0).symm (D.plane w)) = D.plane w := by
      rw [D.plane_eq _ (by linarith), (X.chart 0).apply_symm_apply]
    rw [D.plane.injective e] at h
    linarith

end CancelFunctions

/-- **The family starts at the ball.** -/
theorem CancelFunctions.bandFun_mem_iff {X : SaddlePair} {c : Cut} (D : CancelFunctions X c)
    {r' : ℝ} (hr' : r' ≤ 0) {P : Set (ℂ × ℝ)} (hP : X.IsCappedBall (3 / 2) r' c P)
    {p : ℂ × ℝ} (hp : X.relHeight p ∈ Icc (1 / 2 : ℝ) (7 / 2)) :
    p ∈ P ↔ X.side * D.bandFun (c.scale / X.unit) 0 (D.plane.symm p.1, X.relHeight p) ≤ 0 := by
  set σ := c.scale / X.unit
  set w := D.plane.symm p.1
  set z := X.relHeight p
  have hσ0 : 0 < σ := hP.scale_pos
  have hσ : σ ≤ 1 / 20 := hP.scale_le
  have hpw : p.1 = D.plane w := (D.plane.apply_symm_apply p.1).symm
  have habs : |X.relHeight p| ≤ 7 / 2 := abs_le.2 ⟨by linarith [hp.1], hp.2⟩
  have hb : CancelFunctions.bumpWeight 0 z = saddleWeight (z - 3 / 2) - 1 / 100 := by
    simp [CancelFunctions.bumpWeight]
  have ha : CancelFunctions.raiseWeight σ 0 z = lateRamp σ z := by
    simp [CancelFunctions.raiseWeight]
  have hval : D.bandFun σ 0 (w, z) = D.top w + (saddleWeight (z - 3 / 2) - 1 / 100) * saddleBump w +
      capLift σ z * D.capMul w + lateRamp σ z * D.raise w := by
    simp only [CancelFunctions.bandFun, CancelFunctions.sliceFun, hb, ha]
  have htrans : ∀ a b k : ℝ, 0 < k → b = k * a → (X.side * a ≤ 0 ↔ X.side * b ≤ 0) := by
    intro a b k hk h
    rw [h, mul_left_comm]
    constructor <;> intro h' <;> nlinarith
  have hsymm : c.map.symm p = (c.chart.symm p.1, (z - 3) / σ) := by
    show ((c.chart.symm p.1, (p.2 - c.height) / c.scale) : ℂ × ℝ) = _
    rw [hP.height_eq]
    have := X.unit_ne_zero
    have := c.scale_ne_zero
    simp only [z, σ, SaddlePair.relHeight, Prod.mk.injEq, true_and]
    field_simp
    ring
  by_cases hcyl : ‖(c.map.symm p).1‖ ≤ 1 ∧ -2 ≤ (c.map.symm p).2
  · -- in the cap
    have h1 := hP.mem_iff_cap _ hcyl.1 hcyl.2 (by rw [c.map.apply_symm_apply]; exact habs)
    rw [c.map.apply_symm_apply] at h1
    rw [hsymm] at h1 hcyl
    simp only at h1 hcyl
    have hwD : w ∈ modelDisc := (D.plane_mem_iff w).1
      ⟨c.chart.symm p.1, mem_closedBall_zero_iff.2 hcyl.1, by rw [c.chart.apply_symm_apply, hpw]⟩
    obtain ⟨hc, he⟩ := D.capMul_pos w hwD
    rw [← hpw] at he
    have hz : 3 - 2 * σ ≤ z := by
      have := hcyl.2
      rw [le_div_iff₀ hσ0] at this
      linarith
    have hs : saddleWeight (z - 3 / 2) = 1 / 100 := saddleWeight_of_ge (by linarith)
    rw [h1, hval, hs, sub_self, zero_mul, add_zero]
    set e := ‖c.chart.symm p.1‖ ^ 2 - capProfile ((z - 3) / σ + 2) with hedef
    have e' : D.top w + capLift σ z * D.capMul w + lateRamp σ z * D.raise w =
        D.capMul w * e + lateRamp σ z * D.raise w := by
      rw [he, hedef, capLift]
      ring
    rw [e']
    rcases le_or_gt z (3 - σ) with hz' | hz'
    · rw [lateRamp_of_le hσ0 hz', zero_mul, add_zero]
      exact htrans _ _ _ hc rfl
    · have hepos : 0 < e := by
        have := one_lt_capLift hσ0 hz'
        rw [capLift] at this
        nlinarith [sq_nonneg ‖c.chart.symm p.1‖]
      have hnn : 0 ≤ lateRamp σ z * D.raise w :=
        mul_nonneg (lateRamp_mem_Icc σ z).1 (D.raise_nonneg w)
      refine htrans _ _ ((D.capMul w * e + lateRamp σ z * D.raise w) / e)
        (div_pos (by nlinarith [mul_pos hc hepos]) hepos) ?_
      rw [div_mul_cancel₀ _ hepos.ne']
  · -- in the slab
    rw [hP.mem_iff p habs hcyl]
    have hslab : X.slabFun (3 / 2) r' p = X.side * (X.factor 0 *
        (X.sectionFun (1 / 100) (-(1 / 100)) (D.plane w) / X.factor 0 +
          (saddleWeight (z - 3 / 2) - 1 / 100) * saddleBump w)) := by
      have hw1 : saddleWeight (X.relHeight p - r') = 1 / 100 :=
        saddleWeight_of_ge (by linarith [hp.1])
      have := (X.factor_pos 0).ne'
      rw [SaddlePair.slabFun, hw1, hpw]
      simp only [SaddlePair.sectionFun, D.saddleBump_plane, z]
      field_simp
      ring
    rw [hslab]
    have hout : 3 - 2 * σ < z → w ∉ modelDisc := fun h hw => hcyl <| by
      rw [hsymm]
      obtain ⟨v, hv, hv'⟩ := (D.plane_mem_iff w).2 hw
      refine ⟨?_, ?_⟩
      · show ‖c.chart.symm p.1‖ ≤ 1
        rw [hpw, ← hv', c.chart.symm_apply_apply]
        exact mem_closedBall_zero_iff.1 hv
      · show -2 ≤ (z - 3) / σ
        rw [le_div_iff₀ hσ0]
        linarith
    suffices h : ∃ k > 0, D.bandFun σ 0 (w, z) = k *
        (X.sectionFun (1 / 100) (-(1 / 100)) (D.plane w) / X.factor 0 +
          (saddleWeight (z - 3 / 2) - 1 / 100) * saddleBump w) by
      obtain ⟨k, hk, hk'⟩ := h
      exact htrans _ _ (k / X.factor 0) (div_pos hk (X.factor_pos 0))
        (by rw [hk']; field_simp [(X.factor_pos 0).ne'])
    rw [hval]
    obtain ⟨k, hk, hk'⟩ := D.exists_ratio w
    set f := X.sectionFun (1 / 100) (-(1 / 100)) (D.plane w) / X.factor 0 with hf
    rcases le_or_gt z (3 - 2 * σ) with hz | hz
    · rw [capLift_of_le hσ0 hz, lateRamp_of_le hσ0 (by linarith), zero_mul, zero_mul, add_zero,
        add_zero]
      rcases lt_or_ge ‖w‖ 1 with hw | hw
      · refine ⟨1, one_pos, ?_⟩
        have e1 : f = modelSection (1 / 100) w := by
          rw [hf, D.plane_eq w (by linarith), X.sectionFun_chart_zero (by linarith),
            mul_div_cancel_left₀ _ (X.factor_pos 0).ne']
        rw [one_mul, e1, D.top_eq w (by linarith)]
      · refine ⟨k, hk, ?_⟩
        rw [saddleBump_eq_zero hw, mul_zero, add_zero, add_zero, hk']
    · have hs : saddleWeight (z - 3 / 2) = 1 / 100 := saddleWeight_of_ge (by linarith)
      rw [hs, sub_self, zero_mul, add_zero, add_zero]
      by_cases hr : D.raise w = 0
      · have hc : D.capMul w = 0 :=
          by_contra fun h => (D.raise_pos_of_capMul w h).ne' hr
        exact ⟨k, hk, by rw [hr, hc, mul_zero, mul_zero, add_zero, add_zero, hk']⟩
      · have htop := D.top_pos w (lt_of_le_of_ne (D.raise_nonneg w) (Ne.symm hr)) (hout hz)
        have hfpos : 0 < f := pos_of_mul_pos_right (hk' ▸ htop) hk.le
        refine ⟨(D.top w + capLift σ z * D.capMul w + lateRamp σ z * D.raise w) / f,
          div_pos ?_ hfpos, (div_mul_cancel₀ _ hfpos.ne').symm⟩
        nlinarith [mul_nonneg (capLift_nonneg σ z) (D.capMul_nonneg w),
          mul_nonneg (lateRamp_mem_Icc σ z).1 (D.raise_nonneg w)]

end HandleCalculus.Gamma4

end
