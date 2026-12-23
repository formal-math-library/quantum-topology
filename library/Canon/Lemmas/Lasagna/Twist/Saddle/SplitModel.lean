/-
A family of levels of the plane that splits a small circle off a straight line.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.PlanePicture
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Basic

/-!
# A split saddle in the plane

The zeros of `im w + β(re w) · d(s, im w)`, with the bump `β` of
`Lasagna.Winding.heightBump` supported in `|re w| < 1` and a depth
`d` which is `0` at the time `0`, are the real line at the time `0` and the real line with a closed
curve above it at the time `1`.  In between the family passes one critical point, a saddle over
the middle of the bump, and it moves only over a compact set.

## Main definitions and results

* `Lasagna.Saddle.splitFn`: the family.
* `Lasagna.Saddle.splitFn_regular`: it is regular in time and point at its zeros.
* `Lasagna.Saddle.exists_split_saddle`: its one critical point, a saddle.
-/

open scoped ContDiff Topology
open Set Filter
open Lasagna.TwistModel (rise)
open Lasagna.Winding

noncomputable section

namespace Lasagna.Saddle

/-- A bounded function with a double zero at the origin. -/
def hump (p : ℝ) : ℝ := p ^ 2 / (1 + p ^ 2)

/-- The depth of the finger at a time and a height: it first grows, then comes back except over
the hump. -/
def depth (s p : ℝ) : ℝ :=
  5 * (rise (1 / 2) (1 / 2) s - rise 0 (1 / 2) s) - 4 * rise 0 (1 / 2) s * hump p

/-- **The split family.** -/
def splitFn (x : ℝ × ℂ) : ℝ := x.2.im + heightBump x.2.re * depth x.1 x.2.im

theorem deriv_heightBump_ne_zero {x : ℝ} (hx : x ≠ 0) (h : heightBump x ≠ 0) :
    deriv heightBump x ≠ 0 := fun e => by
  have hx1 : |x| < 1 := not_le.1 fun hc => h (heightBump_eq_zero hc)
  exact (mul_deriv_heightBump_neg hx hx1).ne (by rw [e, mul_zero])

/-- Where the bump is at least `1/2` it is `1 - x²`. -/
theorem heightBump_eq_of_half_le {x : ℝ} (h : 1 / 2 ≤ heightBump x) : heightBump x = 1 - x ^ 2 := by
  refine heightBump_eq (not_lt.1 fun hlt => ?_)
  rcases le_or_gt (1 - x ^ 2) 0 with h0 | h0
  · rw [heightBump_eq_zero (by nlinarith [sq_abs x, abs_nonneg x])] at h
    linarith
  · rw [heightBump] at h
    nlinarith [Real.smoothTransition.le_one ((1 - x ^ 2) / (1 / 10)),
      Real.smoothTransition.nonneg ((1 - x ^ 2) / (1 / 10))]

theorem deriv_heightBump_zero : deriv heightBump 0 = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [heightBump_zero]
    exact (heightBump_mem z).2)

theorem deriv_deriv_heightBump_zero : deriv (deriv heightBump) 0 = -2 := by
  have he : deriv heightBump =ᶠ[𝓝 0] fun x => -2 * x := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)]
      with x hx
    have hloc : heightBump =ᶠ[𝓝 x] fun y => 1 - y ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact heightBump_eq (by nlinarith [hy.1, hy.2])
    rw [hloc.deriv_eq, ((hasDerivAt_pow 2 x).const_sub 1).deriv]
    simp
  rw [he.deriv_eq, ((hasDerivAt_id' (0 : ℝ)).const_mul (-2)).deriv]
  norm_num

theorem hump_mem (p : ℝ) : 0 ≤ hump p ∧ hump p ≤ 1 := by
  refine ⟨by unfold hump; positivity, ?_⟩
  rw [hump, div_le_one (by positivity)]
  linarith

theorem contDiff_hump : ContDiff ℝ ∞ hump :=
  (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun p => by positivity

theorem hasDerivAt_hump (p : ℝ) : HasDerivAt hump (2 * p / (1 + p ^ 2) ^ 2) p := by
  have h := (hasDerivAt_pow 2 p).div ((hasDerivAt_pow 2 p).const_add 1) (by positivity)
  refine h.congr_deriv ?_
  field_simp
  norm_num
  ring

theorem deriv_deriv_hump (p : ℝ) : deriv (deriv hump) p = (2 - 6 * p ^ 2) / (1 + p ^ 2) ^ 3 := by
  rw [show deriv hump = fun p => 2 * p / (1 + p ^ 2) ^ 2 from funext fun p =>
    (hasDerivAt_hump p).deriv]
  have h := ((hasDerivAt_id' p).const_mul 2).div
    (((hasDerivAt_pow 2 p).const_add 1).pow 2)
      (pow_ne_zero 2 (show (1 : ℝ) + p ^ 2 ≠ 0 by positivity))
  refine h.deriv.trans ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem contDiff_splitFn : ContDiff ℝ ∞ splitFn := by
  unfold splitFn depth
  have h1 := contDiff_heightBump.comp (Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ)))
  have h2 := contDiff_hump.comp (Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ)))
  have h3 : ∀ a : ℝ, ContDiff ℝ ∞ fun x : ℝ × ℂ => rise a (1 / 2) x.1 :=
    fun a => TwistModel.contDiff_rise.comp contDiff_fst
  exact (Complex.imCLM.contDiff.comp contDiff_snd).add
    (h1.mul ((contDiff_const.mul ((h3 _).sub (h3 _))).sub ((contDiff_const.mul (h3 _)).mul h2)))

/-- The derivative of the family. -/
theorem fderiv_splitFn (x v : ℝ × ℂ) : fderiv ℝ splitFn x v =
    v.2.im + deriv heightBump x.2.re * depth x.1 x.2.im * v.2.re +
      heightBump x.2.re *
        ((5 * (deriv (rise (1 / 2) (1 / 2)) x.1 - deriv (rise 0 (1 / 2)) x.1) -
            4 * deriv (rise 0 (1 / 2)) x.1 * hump x.2.im) * v.1 -
          4 * rise 0 (1 / 2) x.1 * deriv hump x.2.im * v.2.im) := by
  have hr : ∀ a, HasFDerivAt (fun x : ℝ × ℂ => rise a (1 / 2) x.1)
      (deriv (rise a (1 / 2)) x.1 • ContinuousLinearMap.fst ℝ ℝ ℂ) x := fun a =>
    ((TwistModel.contDiff_rise.differentiable (by simp)) x.1).hasDerivAt.comp_hasFDerivAt x
      hasFDerivAt_fst
  have hb : HasFDerivAt (fun x : ℝ × ℂ => heightBump x.2.re)
      (deriv heightBump x.2.re • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (((contDiff_heightBump.differentiable (by simp)) x.2.re).hasDerivAt.comp_hasFDerivAt x
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt :)
  have hi : HasFDerivAt (fun x : ℝ × ℂ => x.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hh : HasFDerivAt (fun x : ℝ × ℂ => hump x.2.im)
      (deriv hump x.2.im • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    ((hasDerivAt_hump x.2.im).differentiableAt.hasDerivAt.comp_hasFDerivAt x hi :)
  have h := hi.add (hb.mul ((((hr (1 / 2)).sub (hr 0)).const_mul 5).sub
    (((hr 0).const_mul 4).mul hh)))
  refine (DFunLike.congr_fun (h.fderiv :) v).trans ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, depth, Pi.sub_apply, Pi.mul_apply]
  ring

theorem rise_late {s : ℝ} (h : 1 / 2 ≤ s) : rise 0 (1 / 2) s = 1 :=
  TwistModel.rise_eq_one (by norm_num) (by linarith)

theorem rise_early {s : ℝ} (h : s ≤ 1 / 2) : rise (1 / 2) (1 / 2) s = 0 :=
  TwistModel.rise_eq_zero (by norm_num) h

/-- The family at the time `0` is the line. -/
theorem splitFn_zero (w : ℂ) : splitFn (0, w) = w.im := by
  simp only [splitFn, depth, rise_early (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    TwistModel.rise_eq_zero (show (0 : ℝ) < 1 / 2 by norm_num) (le_refl (0 : ℝ))]
  ring

/-- The family at the time `1`. -/
theorem splitFn_one (w : ℂ) :
    splitFn (1, w) = w.im - 4 * heightBump w.re * hump w.im := by
  simp only [splitFn, depth, rise_late (show (1 / 2 : ℝ) ≤ 1 by norm_num),
    TwistModel.rise_eq_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 ≤ 1 by norm_num)]
  ring

/-- The depths of the family lie between `-9` and `5`. -/
theorem abs_depth_le (s p : ℝ) : |depth s p| ≤ 9 := by
  have h := hump_mem p
  have h1 : rise 0 (1 / 2) s ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have h2 : rise (1 / 2) (1 / 2) s ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have h3 := mul_le_mul h1.2 h.2 h.1 zero_le_one
  have h4 := mul_nonneg h1.1 h.1
  rw [depth, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The zeros lie within distance `9` of the line. -/
theorem abs_im_le_of_splitFn_eq_zero {x : ℝ × ℂ} (h : splitFn x = 0) : |x.2.im| ≤ 9 := by
  rw [splitFn, add_eq_zero_iff_eq_neg] at h
  rw [h, abs_neg, abs_mul, abs_of_nonneg ((heightBump_mem _).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((heightBump_mem _).2)).trans (abs_depth_le _ _)

/-- Off the strip `|re w| ≤ 1` the family stands still. -/
theorem eventually_fderiv_splitFn_eq_zero {s : ℝ} {w : ℂ} (h : 1 < |w.re|) :
    ∀ᶠ x in 𝓝 (s, w), fderiv ℝ splitFn x (1, 0) = 0 := by
  filter_upwards [(continuous_abs.comp (Complex.continuous_re.comp continuous_snd)).continuousAt
    |>.preimage_mem_nhds (x := (s, w)) (Ioi_mem_nhds h)] with x hx
  rw [fderiv_splitFn, heightBump_eq_zero (show 1 ≤ |x.2.re| from le_of_lt hx)]
  simp

/-- A critical point of a level at a zero lies over the middle of the bump, late, at the height
of the one critical point of `p - 4 hump p` with a value that is not negative. -/
theorem eq_of_critical {s : ℝ} {w : ℂ} (h0 : splitFn (s, w) = 0)
    (hc : ∀ u : ℂ, fderiv ℝ splitFn (s, w) (0, u) = 0) :
    w.re = 0 ∧ 1 / 2 < s ∧ s < 1 ∧ 0 < w.im ∧ w.im ≤ 1 / 2 ∧
      (1 + w.im ^ 2) ^ 2 = 8 * w.im := by
  have hq := hc 1
  have hp := hc Complex.I
  rw [fderiv_splitFn] at hq hp
  simp only [Complex.one_im, Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_add, add_zero, sub_zero] at hq hp
  simp only [splitFn] at h0
  have hb0 : heightBump w.re ≠ 0 := fun hb => by rw [hb] at hp; linarith
  have hre : w.re = 0 := by
    by_contra hre
    rcases mul_eq_zero.1 hq with hd | hd
    · exact deriv_heightBump_ne_zero hre hb0 hd
    · rw [hd, mul_zero, add_zero] at h0
      rw [h0, (hasDerivAt_hump 0).deriv] at hp
      simp at hp
  rw [hre, heightBump_zero, one_mul] at hp h0
  rw [(hasDerivAt_hump w.im).deriv] at hp
  rw [depth] at h0
  set p := w.im
  set τ := rise 0 (1 / 2) s
  set υ := rise (1 / 2) (1 / 2) s
  have hτ : τ ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have hυ : υ ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have hden : (0 : ℝ) < (1 + p ^ 2) ^ 2 := by positivity
  have hp' : (1 + p ^ 2) ^ 2 = 8 * τ * p := by
    field_simp at hp
    linarith
  have hp0 : 0 < p := by
    by_contra hpn
    nlinarith [mul_nonneg hτ.1 (neg_nonneg.2 (not_lt.1 hpn))]
  have hh := (hump_mem p).1
  have hs : 1 / 2 < s := by
    by_contra hsn
    have hu : υ = 0 := rise_early (not_lt.1 hsn)
    rw [hu] at h0
    have h5 : 5 * τ ≤ p := by nlinarith [mul_nonneg hτ.1 hh]
    nlinarith [sq_nonneg (1 - p ^ 2), mul_le_mul_of_nonneg_right h5 hp0.le]
  have hτ1 : τ = 1 := rise_late hs.le
  rw [hτ1] at h0 hp'
  have h4 : 4 * p ≤ 1 + p ^ 2 := by
    have hval : p - 4 * hump p = 5 * (1 - υ) := by linarith
    have : 0 ≤ p - 4 * hump p := by linarith [hυ.2]
    rw [hump, sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by positivity)] at this
    nlinarith
  have hhalf : p ≤ 1 / 2 := by nlinarith [mul_le_mul h4 h4 (by positivity) (by positivity)]
  refine ⟨hre, hs, ?_, hp0, hhalf, by linarith⟩
  by_contra hs1
  have hu : υ = 1 := TwistModel.rise_eq_one (by norm_num) (by linarith)
  rw [hu, hump] at h0
  field_simp at h0
  have hq4 : 1 + p ^ 2 = 4 * p := by nlinarith
  rw [hq4] at hp'
  nlinarith

/-- The height of the critical point is unique. -/
theorem critical_height_unique {p p' : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) (hp' : 0 < p')
    (hp2' : p' ≤ 1 / 2) (h : (1 + p ^ 2) ^ 2 = 8 * p) (h' : (1 + p' ^ 2) ^ 2 = 8 * p') :
    p = p' := by
  have e : (p' - p) * (1 - 2 * p * p' - p * p' * (p ^ 2 + p * p' + p' ^ 2)) = 0 := by
    linear_combination p' * h - p * h'
  have h1 : p * p' ≤ 1 / 4 := by nlinarith
  have h2 : p ^ 2 + p * p' + p' ^ 2 ≤ 3 / 4 := by nlinarith
  rcases mul_eq_zero.1 e with he | he
  · linarith
  · nlinarith [mul_le_mul h1 h2 (by positivity) (by norm_num)]

/-- The speed of the family over the middle of the bump in the second half. -/
theorem fderiv_splitFn_time_pos {s : ℝ} {w : ℂ} (hw : w.re = 0) (h0 : 1 / 2 < s) (h1 : s < 1) :
    0 < fderiv ℝ splitFn (s, w) (1, 0) := by
  have hd : deriv (rise 0 (1 / 2)) s = 0 := by
    have : rise 0 (1 / 2) =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h0] with t ht using rise_late (mem_Ioi.1 ht).le
    rw [this.deriv_eq]
    simp
  have hpos : 0 < deriv (rise (1 / 2) (1 / 2)) s :=
    TwistModel.deriv_rise_pos (by norm_num) h0 (by linarith)
  rw [fderiv_splitFn]
  simp only [hw, heightBump_zero, hd, Complex.zero_im, Complex.zero_re]
  linarith

/-- **The family is regular in time and point at its zeros.** -/
theorem splitFn_regular {x : ℝ × ℂ} (h0 : splitFn x = 0) : fderiv ℝ splitFn x ≠ 0 := by
  intro h
  obtain ⟨s, w⟩ := x
  obtain ⟨hre, hs, hs1, -⟩ := eq_of_critical h0 fun u => by rw [h]; rfl
  have := fderiv_splitFn_time_pos hre hs hs1
  rw [h] at this
  simp at this

/-- **The one critical point of the levels, a saddle.** -/
theorem exists_split_saddle :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∃ w₀ : ℂ, |w₀.re| ≤ 1 ∧ splitFn (s₀, w₀) = 0 ∧
      0 < fderiv ℝ splitFn (s₀, w₀) (1, 0) ∧
      (∀ s w, splitFn (s, w) = 0 →
        ((fderiv ℝ (fun z => splitFn (s, z)) w = 0) ↔ s = s₀ ∧ w = w₀)) ∧
      ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ ∀ u v : ℂ,
        fderiv ℝ (fderiv ℝ fun z => splitFn (s₀, z)) w₀ u v =
          a * u.re * v.re + b * u.im * v.im := by
  have hslice : ∀ (s : ℝ) (z u : ℂ),
      fderiv ℝ (fun z => splitFn (s, z)) z u = fderiv ℝ splitFn (s, z) (0, u) := fun s z u => by
    have h := ((contDiff_splitFn.differentiable (by simp)) (s, z)).hasFDerivAt.comp z
      ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) (h.fderiv :)
  -- the height
  obtain ⟨p, hp, hpe⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    (f := fun p : ℝ => (1 + p ^ 2) ^ 2 - 8 * p) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ by constructor <;> norm_num)
  have hp0 : 0 < p := hp.1.lt_of_ne fun e => by simp [← e] at hpe
  have hpe' : (1 + p ^ 2) ^ 2 = 8 * p := by simpa [sub_eq_zero] using hpe
  have h4 : 4 * p < 1 + p ^ 2 := by nlinarith [hp.2]
  have hval : 0 < p - 4 * hump p ∧ p - 4 * hump p < 5 := by
    refine ⟨?_, by linarith [hp.2, (hump_mem p).1]⟩
    rw [hump, sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  -- the time
  obtain ⟨s₀, hs₀, hs₀e⟩ := intermediate_value_Ioo' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    (f := fun s => 5 * (1 - rise (1 / 2) (1 / 2) s))
    (continuous_const.mul (continuous_const.sub TwistModel.contDiff_rise.continuous)).continuousOn
    (show p - 4 * hump p ∈ Ioo _ _ by
      simp only [TwistModel.rise_eq_one (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) + 1 / 2 ≤ 1 by norm_num), rise_early le_rfl]
      constructor <;> linarith [hval.1, hval.2])
  dsimp only at hs₀e
  set w₀ : ℂ := ⟨0, p⟩
  have hdep : depth s₀ p = -p := by
    rw [depth, rise_late hs₀.1.le]
    linarith
  have hzero : splitFn (s₀, w₀) = 0 := by simp [splitFn, w₀, heightBump_zero, hdep]
  refine ⟨s₀, ⟨by linarith [hs₀.1], hs₀.2⟩, w₀, by simp [w₀], hzero,
    fderiv_splitFn_time_pos rfl hs₀.1 hs₀.2, fun s w h0 => ⟨fun hc => ?_, ?_⟩, ?_⟩
  · obtain ⟨hre, hs, hs1, hw0, hw2, hwe⟩ :=
      eq_of_critical h0 fun u => by rw [← hslice, hc]; rfl
    have hwp : w.im = p := critical_height_unique hw0 hw2 hp0 (hp.2.trans (by norm_num)) hwe hpe'
    refine ⟨?_, Complex.ext hre hwp⟩
    simp only [splitFn, hre, heightBump_zero, one_mul, depth, rise_late hs.le, hwp] at h0
    have hmono : StrictMonoOn (rise (1 / 2) (1 / 2)) (Icc (1 / 2 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) TwistModel.contDiff_rise.continuous.continuousOn
        fun t ht => by
          rw [interior_Icc] at ht
          exact TwistModel.deriv_rise_pos (by norm_num) ht.1 (by linarith [ht.2])
    exact hmono.injOn ⟨hs.le, hs1.le⟩ ⟨hs₀.1.le, hs₀.2.le⟩ (by linarith)
  · rintro ⟨rfl, rfl⟩
    refine ContinuousLinearMap.ext fun u => ?_
    rw [hslice, fderiv_splitFn, (hasDerivAt_hump _).deriv]
    simp only [w₀, rise_late hs₀.1.le, heightBump_zero, deriv_heightBump_zero, zero_apply]
    field_simp
    linear_combination u.im * hpe'
  · have hd1 : fderiv ℝ (fun z => splitFn (s₀, z)) = fun z : ℂ =>
        (deriv heightBump z.re * depth s₀ z.im) • Complex.reCLM +
          (1 - 4 * heightBump z.re * deriv hump z.im) • Complex.imCLM := funext fun z => by
      refine ContinuousLinearMap.ext fun u => ?_
      rw [hslice, fderiv_splitFn, rise_late hs₀.1.le]
      simp only [add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul]
      ring
    have hdd : Differentiable ℝ (deriv heightBump) :=
      ((contDiff_succ_iff_deriv (n := ∞)).1 contDiff_heightBump).2.2.differentiable (by simp)
    have hdh : Differentiable ℝ (deriv hump) :=
      ((contDiff_succ_iff_deriv (n := ∞)).1 contDiff_hump).2.2.differentiable (by simp)
    have hre : HasFDerivAt (fun z : ℂ => deriv heightBump z.re)
        (deriv (deriv heightBump) 0 • Complex.reCLM) w₀ :=
      (hdd w₀.re).hasDerivAt.comp_hasFDerivAt w₀ Complex.reCLM.hasFDerivAt
    have hb : HasFDerivAt (fun z : ℂ => heightBump z.re) (deriv heightBump 0 • Complex.reCLM) w₀ :=
      ((contDiff_heightBump.differentiable (by simp)) w₀.re).hasDerivAt.comp_hasFDerivAt w₀
        Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun z : ℂ => deriv hump z.im)
        (deriv (deriv hump) p • Complex.imCLM) w₀ :=
      (hdh w₀.im).hasDerivAt.comp_hasFDerivAt w₀ Complex.imCLM.hasFDerivAt
    have hdepth : DifferentiableAt ℝ (fun z : ℂ => depth s₀ z.im) w₀ := by
      unfold depth
      have := contDiff_hump.differentiable (by simp)
      fun_prop
    have h2 := ((hre.mul hdepth.hasFDerivAt).smul_const Complex.reCLM).add
      ((((hb.const_mul 4).mul him).const_sub 1).smul_const Complex.imCLM)
    refine ⟨2 * p, -4 * ((2 - 6 * p ^ 2) / (1 + p ^ 2) ^ 3), by linarith, ?_, fun u v => ?_⟩
    · have : 0 < 2 - 6 * p ^ 2 := by nlinarith [hp.2]
      have : 0 < (2 - 6 * p ^ 2) / (1 + p ^ 2) ^ 3 := by positivity
      linarith
    · rw [hd1]
      refine (congrArg (fun L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ => L u v) (h2.fderiv :)).trans ?_
      simp [w₀, deriv_heightBump_zero, deriv_deriv_heightBump_zero, deriv_deriv_hump,
        heightBump_zero, hdep]
      ring

end Lasagna.Saddle

end
