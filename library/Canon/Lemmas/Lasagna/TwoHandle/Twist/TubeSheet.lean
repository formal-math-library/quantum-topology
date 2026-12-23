/-
The tube between two sheets as a cubic and as a straight neck.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Profiles

/-!
# The tube between two sheets

Near the tube the sheet is `x³ - x - f(w)`, where the bump `f` of the base has the value `1` at
one point and no other critical value above `0`.  It deforms regularly into
`(x - 1) (R(3x + 3/2) - 1 + f)`, a neck of profile `R` between the sheets `x = -1` and `x = 0`.
If `R` increases away from its negative middle, scaling `f` down to `0` turns the two caps into
the flat sheets.

## Main definitions and results

* `Lasagna.TwistModel.bump`, `Lasagna.TwistModel.neckSheet`: the base bump and the sheets.
* `Lasagna.TwistModel.IsNeckProfile`: the profiles.
* `Lasagna.TwistModel.fderiv_neckSheet_ne_zero`: regularity.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The bump of the base at the tube. -/
def bump (w : ℂ) : ℝ := dip (‖w‖ ^ 2) / 2 * (1 - w.re / root (‖w‖ ^ 2))

/-- The band around the tube in which the sheet is straightened. -/
def band (u : ℝ) : ℝ := rise (21 / 20) (1 / 25) u * fall (31 / 20) (1 / 125) u

/-- The profile is the square of half the straight radius outside the waist and below `1` on it. -/
structure IsNeckProfile (R : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ R
  straight : ∀ X, 29 / 50 ≤ |X| → R X = (2 * |X| - 1) ^ 2 / 4
  lt_one : ∀ X, |X| ≤ 29 / 50 → R X < 1

/-- The sheets with weight `s` of the neck of profile `R`, whose bump is scaled by `τ`. -/
def neckSheet (R : ℝ → ℝ) (s τ : ℝ) (q : Slice) : ℝ :=
  cubicSheet ramp tilt tilt q + s * band (‖q.1‖ ^ 2) *
    ((q.2 - 1) * (R (3 * q.2 + 3 / 2) - 1 + τ * bump q.1) - cubicSheet ramp tilt tilt q) -
    (1 - s) * bump q.1

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  ((contDiff_dip.comp (contDiff_norm_sq ℝ)).div_const 2).mul (contDiff_const.sub
    (Complex.reCLM.contDiff.div (contDiff_root.comp (contDiff_norm_sq ℝ))
      fun _ => (root_pos _).ne'))

theorem contDiff_band : ContDiff ℝ ∞ band := contDiff_rise.mul contDiff_fall

theorem band_mem_Icc (u : ℝ) : band u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := rise_mem_Icc (a := 21 / 20) (w := 1 / 25) (u := u)
  obtain ⟨c, d⟩ := fall_mem_Icc (b := 31 / 20) (w := 1 / 125) (u := u)
  exact ⟨by unfold band; positivity, mul_le_one₀ b c d⟩

theorem band_eq_zero {u : ℝ} (h : u ≤ 21 / 20 ∨ 31 / 20 ≤ u) : band u = 0 := by
  rcases h with h | h
  · rw [band, rise_eq_zero (by norm_num) h, zero_mul]
  · rw [band, fall_eq_zero (by norm_num) h, mul_zero]

theorem band_eq_one {u : ℝ} (h1 : 109 / 100 ≤ u) (h2 : u ≤ 771 / 500) : band u = 1 := by
  rw [band, rise_eq_one (by norm_num) (by linarith), fall_eq_one (by norm_num) (by linarith),
    one_mul]

theorem bump_eq {w : ℂ} (hu : 1 / 2 ≤ ‖w‖ ^ 2) :
    bump w = dip (‖w‖ ^ 2) * ((‖w‖ - w.re) / (2 * ‖w‖)) := by
  have hw : ‖w‖ ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  rw [bump, root_of_le hu, Real.sqrt_sq (norm_nonneg _)]
  field_simp

theorem bump_eq_zero {w : ℂ} (h : ‖w‖ ^ 2 ≤ 111 / 100 ∨ 77 / 50 ≤ ‖w‖ ^ 2) : bump w = 0 := by
  rw [bump, dip_eq_zero h]
  ring

/-- Off the tube nothing of the bump is left. -/
theorem mem_band_of_bump_ne_zero {w : ℂ} (h : bump w ≠ 0) :
    ‖w‖ ^ 2 ∈ Ioo (111 / 100 : ℝ) (77 / 50) := by
  constructor <;> by_contra hu
  · exact h (bump_eq_zero (Or.inl (not_lt.1 hu)))
  · exact h (bump_eq_zero (Or.inr (not_lt.1 hu)))

theorem bump_mem_Icc (w : ℂ) : bump w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : bump w = 0
  · simp [h]
  obtain ⟨h1, -⟩ := mem_band_of_bump_ne_zero h
  rw [bump_eq (by linarith)]
  obtain ⟨a, b⟩ := dip_mem_Icc (‖w‖ ^ 2)
  have hw : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hr := abs_le.1 (Complex.abs_re_le_norm w)
  have c : 0 ≤ (‖w‖ - w.re) / (2 * ‖w‖) := div_nonneg (by linarith) (by linarith)
  have d : (‖w‖ - w.re) / (2 * ‖w‖) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  exact ⟨mul_nonneg a c, mul_le_one₀ b c d⟩

/-- **The bump has one critical value above zero.** -/
theorem fderiv_bump_ne_zero {w : ℂ} (h0 : bump w ≠ 0) (h1 : bump w ≠ 1) :
    fderiv ℝ bump w ≠ 0 := by
  obtain ⟨ha, hb⟩ := mem_band_of_bump_ne_zero h0
  set u := ‖w‖ ^ 2 with hu
  set r := root u with hr
  have hr0 : 0 < r := root_pos u
  have hre : r ^ 2 = u := by rw [hr, root, clamp_of_le (by linarith), Real.sq_sqrt (sq_nonneg _)]
  have hrd : HasDerivAt root (1 / (2 * r)) u := by
    have he : root =ᶠ[𝓝 u] Real.sqrt :=
      eventually_of_mem (Ioi_mem_nhds (show (1 / 2 : ℝ) < u by linarith))
        fun v hv => root_of_le (le_of_lt hv)
    rw [hr, root_of_le (by linarith)]
    exact (Real.hasDerivAt_sqrt (by linarith)).congr_of_eventuallyEq he
  obtain ⟨d, -, hd, hdpos⟩ := hasDerivAt_dip u
  have hn : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hinv : HasDerivAt (fun v => (root v)⁻¹) (-(1 / (2 * r)) / r ^ 2) u := hrd.inv hr0.ne'
  have e : bump = fun y : ℂ => dip (‖y‖ ^ 2) / 2 * (1 - Complex.reCLM y * (root (‖y‖ ^ 2))⁻¹) :=
    funext fun y => by simp [bump, div_eq_mul_inv]
  have hF' := ((hd.div_const 2).comp_hasFDerivAt w hn).mul
    ((Complex.reCLM.hasFDerivAt.mul (hinv.comp_hasFDerivAt w hn)).const_sub 1)
  have hF : HasFDerivAt bump _ w := hF'.congr_of_eventuallyEq (EventuallyEq.of_eq e)
  intro hzero
  rw [hF.fderiv] at hzero
  have hval : ∀ v : ℂ, dip u / 2 *
      -(w.re * (-(1 / (2 * r)) / r ^ 2 * (2 * (w.re * v.re + w.im * v.im))) + r⁻¹ * v.re) +
      (1 - w.re / r) * (-d * (u - 53 / 40) / 2 * (2 * (w.re * v.re + w.im * v.im))) = 0 :=
    fun v => by
    have h := DFunLike.congr_fun hzero v
    simp only [add_apply, smul_apply, neg_apply, Pi.mul_apply, Complex.reCLM_apply,
      innerSL_apply_apply,
      comp_apply, zero_apply, smul_eq_mul, nsmul_eq_mul, Complex.inner, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, ← hu, ← hr] at h
    push_cast at h
    linear_combination h
  have hnorm : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
    rw [hre, hu, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hrot := hval (Complex.I * w)
  have hrad := hval w
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hrot
  ring_nf at hrot
  have hdip : dip u ≠ 0 := fun e => h0 (by rw [bump, ← hu, e]; ring)
  have him : w.im = 0 := by
    have : dip u * r⁻¹ * w.im = 0 := by linarith
    simpa [hdip, hr0.ne'] using this
  have hneg : w.re = -r := by
    rw [him] at hnorm
    have : (w.re - r) * (w.re + r) = 0 := by linear_combination hnorm
    rcases mul_eq_zero.1 this with e | e
    · refine absurd ?_ h0
      rw [bump, ← hu, ← hr, show w.re = r by linarith, div_self hr0.ne']
      ring
    · linarith
  rw [hneg, him] at hrad
  field_simp at hrad
  have hu0 : u = 53 / 40 := by
    have hd' := hdpos ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [mul_pos (mul_pos hd' (sub_pos.2 h)) (pow_pos hr0 2)]
    · nlinarith [mul_pos (mul_pos hd' (sub_pos.2 h)) (pow_pos hr0 2)]
  refine h1 ?_
  rw [bump, ← hu, ← hr, hneg, neg_div, div_self hr0.ne', hu0]
  norm_num [dip, capFun, rise_eq_one (a := 0) (by norm_num : (0 : ℝ) < 3 / 5)]

theorem contDiff_neckSheet {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => neckSheet R y.1.1 y.1.2 y.2 := by
  have hC : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => cubicSheet ramp tilt tilt y.2 :=
    contDiff_cubicSheet (p := fun _ => ramp) (qp := fun _ => tilt) (qm := fun _ => tilt)
      (contDiff_ramp.comp contDiff_snd) (contDiff_tilt.comp contDiff_snd)
      (contDiff_tilt.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => y.1.1 := contDiff_fst.comp contDiff_fst
  have hx : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => y.2.2 := contDiff_snd.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => y.2.1 := contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun y : (ℝ × ℝ) × Slice => bump y.2.1 := contDiff_bump.comp hw
  exact (hC.add ((hs.mul (contDiff_band.comp ((contDiff_norm_sq ℝ).comp hw))).mul
    (((hx.sub contDiff_const).mul (((hR.comp ((contDiff_const.mul hx).add contDiff_const)).sub
      contDiff_const).add ((contDiff_snd.comp contDiff_fst).mul hb))).sub hC))).sub
    ((contDiff_const.sub hs).mul hb)

/-- Without neck it is the cubic tube. -/
theorem neckSheet_zero {R : ℝ → ℝ} {q : Slice} (hu : 1 / 2 ≤ ‖q.1‖ ^ 2) (τ : ℝ) :
    neckSheet R 0 τ q = cubicSheet ramp tilt (fun u => tilt u - dip u) q := by
  rw [neckSheet, cubicSheet_eq hu, cubicSheet_eq hu, bump_eq hu]
  have : ‖q.1‖ ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  field_simp
  ring

theorem cubicSheet_band {q : Slice} (h2 : ‖q.1‖ ^ 2 ≤ 31 / 20) :
    cubicSheet ramp tilt tilt q = q.2 ^ 3 - q.2 := by
  rw [cubicSheet, ramp_eq_one (by linarith), tilt_eq_zero (Or.inl h2)]
  ring

variable {R : ℝ → ℝ} (hR : IsNeckProfile R)

include hR

/-- The straight part of a profile is above `1` from `3/2` on. -/
theorem IsNeckProfile.one_lt {X : ℝ} (h : 3 / 2 < |X|) : 1 < R X := by
  rw [hR.straight X (by linarith)]
  nlinarith

/-- A profile has the value `1` at `±3/2` only, and is below `1` between. -/
theorem IsNeckProfile.lt_one_of_lt {X : ℝ} (h : |X| < 3 / 2) : R X < 1 := by
  rcases le_or_gt |X| (29 / 50) with h' | h'
  · exact hR.lt_one X h'
  · rw [hR.straight X h'.le]
    nlinarith

theorem IsNeckProfile.eq_one {X : ℝ} (h : |X| = 3 / 2) : R X = 1 := by
  rw [hR.straight X (by linarith), h]
  norm_num

theorem IsNeckProfile.hasDerivAt {X : ℝ} (h : 29 / 50 < |X|) :
    HasDerivAt R ((2 * |X| - 1) * |X| / X) X := by
  have hX : X ≠ 0 := fun e => by norm_num [e] at h
  have hd : HasDerivAt (fun y : ℝ => (2 * |y| - 1) ^ 2 / 4) _ X :=
    ((((hasDerivAt_abs hX).const_mul 2).sub_const 1).pow 2).div_const 4
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact eventually_of_mem (continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))
      fun y hy => hR.straight y (le_of_lt hy)
  · rcases lt_or_gt_of_ne hX with hlt | hgt
    · simp [_root_.sign_neg hlt, abs_of_neg hlt]
      field_simp
      ring
    · simp [_root_.sign_pos hgt, abs_of_pos hgt]
      field_simp
      ring

/-- Right of `x = 1` the sheet increases in `x`. -/
theorem IsNeckProfile.right_ne_zero {x k c : ℝ} (hx : 1 ≤ x) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hc : 0 ≤ c) :
    3 * x ^ 2 - 1 + k * (R (3 * x + 3 / 2) - 1 + c +
      (x - 1) * (deriv R (3 * x + 3 / 2) * 3) - (3 * x ^ 2 - 1)) ≠ 0 := by
  have habs : |3 * x + 3 / 2| = 3 * x + 3 / 2 := abs_of_pos (by linarith)
  have hR1 : 1 < R (3 * x + 3 / 2) := hR.one_lt (by rw [habs]; linarith)
  have hR' : 0 ≤ deriv R (3 * x + 3 / 2) := by
    rw [(hR.hasDerivAt (X := 3 * x + 3 / 2) (by rw [habs]; linarith)).deriv, habs,
      mul_div_assoc, div_self (by linarith : 3 * x + 3 / 2 ≠ 0), mul_one]
    linarith
  have hB : 0 < R (3 * x + 3 / 2) - 1 + c + (x - 1) * (deriv R (3 * x + 3 / 2) * 3) := by
    have : 0 ≤ (x - 1) * (deriv R (3 * x + 3 / 2) * 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hA : 0 < 3 * x ^ 2 - 1 := by nlinarith
  intro h
  rcases eq_or_lt_of_le hk0 with e | e
  · rw [← e] at h
    linarith
  · nlinarith [mul_pos e hB, mul_nonneg (sub_nonneg.2 hk1) hA.le]

/-- The flat sheets are the roots `-1`, `0`, which are simple. -/
theorem IsNeckProfile.flat_ne_zero {x k : ℝ} (hx : x < 1) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (h0 : (x - 1) * ((1 - k) * (x * (x + 1)) + k * (R (3 * x + 3 / 2) - 1)) = 0) :
    3 * x ^ 2 - 1 + k * (R (3 * x + 3 / 2) - 1 +
      (x - 1) * (deriv R (3 * x + 3 / 2) * 3) - (3 * x ^ 2 - 1)) ≠ 0 := by
  set X := 3 * x + 3 / 2 with hX
  have hK := (mul_eq_zero.1 h0).resolve_left (by linarith)
  have hsq : x * (x + 1) = (|X| ^ 2 - 9 / 4) / 9 := by rw [hX, sq_abs]; ring
  rw [hsq] at hK
  have habs : |X| = 3 / 2 := by
    rcases lt_trichotomy |X| (3 / 2) with h | h | h
    · have hA : (|X| ^ 2 - 9 / 4) / 9 < 0 := by nlinarith [abs_nonneg X]
      have hB := sub_neg.2 (hR.lt_one_of_lt h)
      rcases eq_or_lt_of_le hk0 with e | e
      · rw [← e] at hK; linarith
      · nlinarith [mul_neg_of_pos_of_neg e hB,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hk1) hA.le]
    · exact h
    · have hA : 0 < (|X| ^ 2 - 9 / 4) / 9 := by nlinarith
      have hB := sub_pos.2 (hR.one_lt h)
      rcases eq_or_lt_of_le hk0 with e | e
      · rw [← e] at hK; linarith
      · nlinarith [mul_pos e hB, mul_nonneg (sub_nonneg.2 hk1) hA.le]
  intro h
  rw [(hR.hasDerivAt (X := X) (by linarith)).deriv, habs, hR.eq_one habs] at h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).1 habs with e | e
  · rw [e, show x = 0 by linarith] at h
    norm_num at h
    linarith
  · rw [e, show x = -1 by linarith] at h
    norm_num at h
    linarith

/-- **Regularity of the necks.**  For weight `1` any scaling is allowed at which the profile is
transversal, for other weights the bump is not scaled and the profile is positive. -/
theorem fderiv_neckSheet_ne_zero {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hcase : s ≠ 1 → τ = 1 ∧ ∀ X, 0 < R X) (hcrit : ∀ X, R X = 1 - τ → deriv R X ≠ 0)
    {q : Slice} (hu : 1 / 2 < ‖q.1‖ ^ 2) (h0 : neckSheet R s τ q = 0) :
    fderiv ℝ (neckSheet R s τ) q ≠ 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hτ0, hτ1⟩ := hτ
  set u := ‖q.1‖ ^ 2 with hu'
  obtain ⟨hb0, hb1⟩ := band_mem_Icc u
  obtain ⟨hf0, hf1⟩ := bump_mem_Icc q.1
  have hn : HasFDerivAt (fun y : Slice => ‖y.1‖ ^ 2)
      ((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hfd : HasFDerivAt (fun y : Slice => bump y.1)
      ((fderiv ℝ bump q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    ((contDiff_bump.differentiable (by simp) q.1).hasFDerivAt).comp q hasFDerivAt_fst
  have hCs : ContDiff ℝ ∞ (cubicSheet ramp tilt tilt) :=
    (contDiff_cubicSheet (E := ℝ) (p := fun _ => ramp) (qp := fun _ => tilt) (qm := fun _ => tilt)
      (contDiff_ramp.comp contDiff_snd) (contDiff_tilt.comp contDiff_snd)
      (contDiff_tilt.comp contDiff_snd)).comp (contDiff_const.prodMk contDiff_id) (f := fun y =>
        ((0 : ℝ), y))
  have hCd := (hCs.differentiable (by simp) q).hasFDerivAt
  set X := 3 * q.2 + 3 / 2 with hX
  have hRd : HasDerivAt R (deriv R X) X := (hR.contDiff.differentiable (by simp) X).hasDerivAt
  have hx : HasFDerivAt (fun y : Slice => y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) q := hasFDerivAt_snd
  have hK := (hx.sub_const 1).mul (((hRd.comp_hasFDerivAt q
    ((hx.const_mul 3).add_const (3 / 2))).sub_const 1).add (hfd.const_mul τ))
  have hband : HasDerivAt band (deriv band u) u :=
    (contDiff_band.differentiable (by simp) u).hasDerivAt
  have hG := (hCd.add (((hband.comp_hasFDerivAt q hn).const_mul s).mul (hK.sub hCd))).sub
    (hfd.const_mul (1 - s))
  have hG' : HasFDerivAt (neckSheet R s τ) _ q := hG
  rw [hG'.fderiv]
  intro hzero
  -- off the band only the cubic is left
  by_cases hb : band u = 0
  · have hd0 : deriv band u = 0 := (show IsLocalMin band u from
      Eventually.of_forall fun v => by rw [hb]; exact (band_mem_Icc v).1).deriv_eq_zero
    have hfz : bump q.1 = 0 := by
      by_contra hne
      obtain ⟨ha, hb'⟩ := mem_band_of_bump_ne_zero hne
      rw [band_eq_one (by linarith) (by linarith)] at hb
      exact one_ne_zero hb
    have hfd0 : fderiv ℝ bump q.1 = 0 := (show IsLocalMin bump q.1 from
      Eventually.of_forall fun v => by rw [hfz]; exact (bump_mem_Icc v).1).fderiv_eq_zero
    refine fderiv_cubicSheet_ne_zero contDiff_ramp contDiff_tilt contDiff_tilt hu
      (fun v => le_rfl) ?_ (noTangency_tilt u) (noTangency_tilt u) ?_
    · simpa [neckSheet, ← hu', hb, hfz] using h0
    · refine ContinuousLinearMap.ext fun v => ?_
      have h := DFunLike.congr_fun hzero v
      simpa [← hu', hb, hd0, hfd0] using h
  -- on the band the cubic is `x³ - x`
  obtain ⟨hu1, hu2⟩ : 21 / 20 < u ∧ u < 31 / 20 := by
    constructor <;> by_contra h
    · exact hb (band_eq_zero (Or.inl (not_lt.1 h)))
    · exact hb (band_eq_zero (Or.inr (not_lt.1 h)))
  have hbpos : 0 < band u := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hCeq : cubicSheet ramp tilt tilt =ᶠ[𝓝 q] fun y => y.2 ^ 3 - y.2 := by
    filter_upwards [hn.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hu1 hu2)] with y hy
    exact cubicSheet_band hy.2.le
  have hC' : fderiv ℝ (cubicSheet ramp tilt tilt) q =
      (3 * q.2 ^ 2 - 1) • ContinuousLinearMap.snd ℝ ℂ ℝ := by
    rw [hCeq.fderiv_eq]
    refine ((hx.pow 3).sub hx).fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have hval : ∀ v : Slice, (3 * q.2 ^ 2 - 1) * v.2 +
      s * deriv band u * (2 * (q.1.re * v.1.re + q.1.im * v.1.im)) *
        ((q.2 - 1) * (R X - 1 + τ * bump q.1) - (q.2 ^ 3 - q.2)) +
      s * band u * ((R X - 1 + τ * bump q.1) * v.2 +
        (q.2 - 1) * (deriv R X * (3 * v.2) + τ * fderiv ℝ bump q.1 v.1) -
          (3 * q.2 ^ 2 - 1) * v.2) -
      (1 - s) * fderiv ℝ bump q.1 v.1 = 0 := fun v => by
    have h := DFunLike.congr_fun hzero v
    simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      comp_apply, zero_apply, smul_eq_mul, nsmul_eq_mul, Complex.inner, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, hC', ← hu', ← hX, cubicSheet_band hu2.le] at h
    push_cast at h
    linear_combination h
  have hvx := hval (0, 1)
  simp at hvx
  have h0' : (q.2 ^ 3 - q.2) + s * band u * ((q.2 - 1) * (R X - 1 + τ * bump q.1) -
      (q.2 ^ 3 - q.2)) - (1 - s) * bump q.1 = 0 := by
    rw [← cubicSheet_band (q := q) hu2.le]
    exact h0
  set k := s * band u with hk
  have hk0 : 0 ≤ k := mul_nonneg hs0 hb0
  have hk1 : k ≤ 1 := mul_le_one₀ hs1 hb0 hb1
  rcases le_or_gt 1 q.2 with hx1 | hx1
  · exact hR.right_ne_zero hx1 hk0 hk1 (mul_nonneg hτ0 hf0) hvx
  by_cases hfz : bump q.1 = 0
  · rw [hfz] at h0' hvx
    exact hR.flat_ne_zero hx1 hk0 hk1 (by linear_combination h0') (by linear_combination hvx)
  -- on the tube
  obtain ⟨ha, hb'⟩ := mem_band_of_bump_ne_zero hfz
  have hb1' : band u = 1 := band_eq_one (by linarith) (by linarith)
  have hd0 : deriv band u = 0 := (show IsLocalMax band u from
    Eventually.of_forall fun v => by rw [hb1']; exact (band_mem_Icc v).2).deriv_eq_zero
  rw [hk, hb1', mul_one] at h0' hvx
  by_cases hf : bump q.1 = 1
  · rw [hf] at h0' hvx
    by_cases hs' : s = 1
    · subst hs'
      have hz : R X - 1 + τ = 0 := by
        have : (q.2 - 1) * (R X - 1 + τ) = 0 := by linear_combination h0'
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      refine hcrit X (by linarith) ?_
      have : (q.2 - 1) * (deriv R X * 3) = 0 := by
        linear_combination hvx - hz
      simpa [show q.2 - 1 ≠ 0 by linarith] using this
    · obtain ⟨rfl, hpos⟩ := hcase hs'
      have hneg : q.2 ^ 3 - q.2 - 1 < 0 := by
        nlinarith [sq_nonneg (q.2 + 1), sq_nonneg (q.2 - 1)]
      nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hs1 hs' |> sub_pos.2) hneg,
        mul_nonpos_of_nonneg_of_nonpos hs0
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx1.le) (hpos X).le)]
  · have hne := fderiv_bump_ne_zero hfz hf
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    have h := hval (v, 0)
    simp [hd0] at h
    rw [hk, hb1', mul_one] at h
    have hcoef : s * (q.2 - 1) * τ - (1 - s) ≠ 0 := by
      by_cases hs' : s = 1
      · subst hs'
        have hτ' : τ ≠ 0 := by
          rintro rfl
          -- without bump this would be a flat sheet
          simp only [zero_mul, add_zero, sub_self, sub_zero] at hvx h0'
          have hz : R X = 1 := by
            have : (q.2 - 1) * (R X - 1) = 0 := by linear_combination h0'
            linarith [(mul_eq_zero.1 this).resolve_left (by linarith)]
          refine hcrit X (by linarith) ?_
          have : (q.2 - 1) * (deriv R X * 3) = 0 := by linear_combination hvx - hz
          simpa [show q.2 - 1 ≠ 0 by linarith] using this
        simp [hτ', show q.2 - 1 ≠ 0 by linarith]
      · obtain ⟨rfl, -⟩ := hcase hs'
        have : s < 1 := lt_of_le_of_ne hs1 hs'
        nlinarith
    have : (s * (q.2 - 1) * τ - (1 - s)) * fderiv ℝ bump q.1 v = 0 := by linear_combination h
    simpa [hcoef] using this

end Lasagna.TwistModel

end
