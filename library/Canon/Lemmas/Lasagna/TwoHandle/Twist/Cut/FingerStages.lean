/-
Three regular families that retract the finger into its strand.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Chart
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Steps

/-!
# Retracting the finger

The finger with the tube is a function `g(b, x)` of the bump `b` and of `x`.  First the profile of
the neck becomes the quadratic `x (x + 1)`, then both coefficients become linear in `b`, so that the
sheet is `x³ + 1 - 2b`, and then this becomes `x³ + 1`, the straight strand.  At a zero either the
derivative in `x` is not zero or `0 < b < 1` and that in `b` is not, so the families are regular.

## Main definitions and results

* `Lasagna.TwistModel.fingerStage`: the three families.
* `Lasagna.TwistModel.fingerTube_eq`: they begin at the finger with the tube.
* `Lasagna.TwistModel.fingerStage_regular`, `Lasagna.TwistModel.fderiv_bumpSheet_ne_zero`:
  they are regular.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

/-- The narrowed bump as a function of the bump. -/
def neckDepth (b : ℝ) : ℝ := capFun (16 * b - 15)

theorem contDiff_neckDepth : ContDiff ℝ ∞ neckDepth :=
  (contDiff_id.mul contDiff_rise).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem neckDepth_eq_zero {b : ℝ} (h : b ≤ 15 / 16) : neckDepth b = 0 := by
  rw [neckDepth, capFun, rise_eq_zero (by norm_num) (by linarith), mul_zero]

theorem neckDepth_one : neckDepth 1 = 1 := by
  rw [neckDepth, capFun, rise_eq_one (by norm_num) (by norm_num)]
  norm_num

theorem neckDepth_mem {b : ℝ} (h : b ≤ 1) : neckDepth b ∈ Icc (0 : ℝ) 1 :=
  capFun_mem_Icc (by linarith)

/-- The depth increases where it is positive. -/
theorem deriv_neckDepth (b : ℝ) :
    0 ≤ deriv neckDepth b ∧ (15 / 16 < b → 0 < deriv neckDepth b) := by
  rcases le_or_gt b (15 / 16) with h | h
  · refine ⟨le_of_eq ?_, fun h' => absurd h' (not_lt.2 h)⟩
    have hmin : IsLocalMin neckDepth b := Eventually.of_forall fun c => by
      rw [neckDepth_eq_zero h, neckDepth, capFun]
      rcases le_total (16 * c - 15) 0 with h0 | h0
      · rw [rise_eq_zero (by norm_num) h0, mul_zero]
      · exact mul_nonneg h0 rise_mem_Icc.1
    exact hmin.deriv_eq_zero.symm
  · set t := 16 * b - 15 with ht
    have htp : 0 < t := by linarith
    have hd : HasDerivAt neckDepth
        ((1 * rise 0 (3 / 5) t + t * deriv (rise 0 (3 / 5)) t) * 16) b :=
      ((hasDerivAt_id t).mul ((contDiff_rise.differentiable (by simp) t).hasDerivAt)).comp b
        ((((hasDerivAt_id b).const_mul 16).sub_const 15).congr_deriv (by simp))
    have hr : 0 < rise 0 (3 / 5) t :=
      Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))
    have hn := mul_nonneg htp.le (deriv_rise_nonneg (a := 0) (u := t) (by norm_num : (0:ℝ) < 3 / 5))
    rw [hd.deriv]
    exact ⟨by positivity, fun _ => by positivity⟩

/-- The three families. -/
def fingerStage : Fin 3 → ℝ → ℝ → ℝ → ℝ
  | 0, s, b, x => x ^ 3 - x + (x + 1) * fall (5 / 8) (1 / 40) b + (x - 1) * neckDepth b +
      (1 - s) * rise (5 / 8) (1 / 8) b *
        ((x - 1) * (tubeProfile (3 * x + 3 / 2) - 1 - x * (x + 1)))
  | 1, s, b, x => x ^ 3 - x + (x + 1) * ((1 - s) * fall (5 / 8) (1 / 40) b + s * (1 - b)) +
      (x - 1) * ((1 - s) * neckDepth b + s * b)
  | 2, s, b, x => x ^ 3 + 1 - 2 * (1 - s) * b + s * (1 - s) * b * x

theorem contDiff_fingerStage (j : Fin 3) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => fingerStage j y.1 y.2.1 y.2.2 := by
  have hs : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => y.1 := contDiff_fst
  have hb : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => y.2.1 := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => y.2.2 := contDiff_snd.comp contDiff_snd
  have hF := (contDiff_fall (b := 5 / 8) (w := 1 / 40)).comp hb
  have hN := contDiff_neckDepth.comp hb
  have hu := contDiff_const (c := (1 : ℝ)).sub hs
  have hcub := (hx.pow 3).sub hx
  have hp := hx.add (contDiff_const (c := (1 : ℝ)))
  have hm := hx.sub (contDiff_const (c := (1 : ℝ)))
  fin_cases j
  · exact ((hcub.add (hp.mul hF)).add (hm.mul hN)).add
      ((hu.mul ((contDiff_rise (a := 5 / 8) (w := 1 / 8)).comp hb)).mul (hm.mul
        (((isNeckProfile_tubeProfile.contDiff.comp ((contDiff_const.mul hx).add contDiff_const)).sub
          contDiff_const).sub (hx.mul hp))))
  · exact (hcub.add (hp.mul ((hu.mul hF).add (hs.mul (contDiff_const.sub hb))))).add
      (hm.mul ((hu.mul hN).add (hs.mul hb)))
  · exact (((hx.pow 3).add contDiff_const).sub ((contDiff_const.mul hu).mul hb)).add
      (((hs.mul hu).mul hb).mul hx)

/-- The families begin at the finger with the tube. -/
theorem fingerTube_eq : fingerTube = fun q => fingerStage 0 0 (bump q.1) q.2 := by
  funext q
  simp only [fingerTube, sheetOver, fingerFn, fingerTerm, cutWeight, fingerStage, one_mul, sub_zero,
    show neckBump q.1 = neckDepth (bump q.1) from rfl]
  rcases le_or_gt (bump q.1) (5 / 8) with h | h
  · rw [rise_eq_zero (by norm_num) h, neckDepth_eq_zero (by linarith)]
    ring
  · rw [fall_eq_zero (by norm_num) h.le]
    rcases le_or_gt (bump q.1) (15 / 16) with h' | h'
    · rw [neckDepth_eq_zero h']
      ring
    · rw [rise_eq_one (by norm_num) (by linarith)]
      ring

/-- Each family begins where the last one ends. -/
theorem fingerStage_join (b x : ℝ) :
    fingerStage 0 1 b x = fingerStage 1 0 b x ∧ fingerStage 1 1 b x = fingerStage 2 0 b x ∧
      fingerStage 2 1 b x = x ^ 3 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fingerStage] <;> ring

/-- Off the bump all are the straight strand. -/
theorem fingerStage_zero (j : Fin 3) (s x : ℝ) : fingerStage j s 0 x = x ^ 3 + 1 := by
  have hF : fall (5 / 8) (1 / 40) 0 = 1 := fall_eq_one (by norm_num) (by norm_num)
  have hK : rise (5 / 8) (1 / 8) 0 = 0 := rise_eq_zero (by norm_num) (by norm_num)
  have hN : neckDepth 0 = 0 := neckDepth_eq_zero (by norm_num)
  fin_cases j <;> simp only [fingerStage, hF, hK, hN] <;> ring

variable {s b x : ℝ}

/-- The zeros are between the lanes `-1` and `1`. -/
theorem abs_le_of_fingerStage_eq_zero (j : Fin 3) (hs : s ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (h : fingerStage j s b x = 0) : |x| ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hF0, hF1⟩ := fall_mem_Icc (b := 5 / 8) (w := 1 / 40) (u := b)
  obtain ⟨hk0, hk1⟩ := rise_mem_Icc (a := 5 / 8) (w := 1 / 8) (u := b)
  obtain ⟨hN0, hN1⟩ := neckDepth_mem hb1
  by_contra hc
  rw [not_le, lt_abs] at hc
  fin_cases j <;> simp only [fingerStage] at h
  · set c := (1 - s) * rise (5 / 8) (1 / 8) b
    have hc0 : 0 ≤ c := mul_nonneg (by linarith) hk0
    have hc1 : c ≤ 1 := mul_le_one₀ (by linarith) hk0 hk1
    have hR : 1 < tubeProfile (3 * x + 3 / 2) := isNeckProfile_tubeProfile.one_lt (by
      rcases hc with hx | hx
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith)
    set r := tubeProfile (3 * x + 3 / 2) - 1 with hr
    have hr0 : 0 < r := by linarith
    rcases hc with hx | hx
    · have h1 : 0 < x - 1 := by linarith
      nlinarith [mul_pos (mul_pos h1 (show 0 < x by linarith)) (show 0 < x + 1 by linarith),
        mul_nonneg (mul_nonneg hc0 h1.le) hr0.le, mul_nonneg (show 0 ≤ x + 1 by linarith) hF0,
        mul_nonneg h1.le hN0, mul_pos (mul_pos h1 (show 0 < x by linarith))
          (show 0 < x + 1 by linarith), mul_nonneg (sub_nonneg.2 hc1)
            (mul_pos (mul_pos h1 (show 0 < x by linarith)) (show 0 < x + 1 by linarith)).le,
        mul_pos h1 hr0]
    · have h1 : 0 < 1 - x := by linarith
      nlinarith [mul_pos (mul_pos h1 (show 0 < -x by linarith)) (show 0 < -(x + 1) by linarith),
        mul_nonneg (mul_nonneg hc0 h1.le) hr0.le, mul_nonneg (show 0 ≤ -(x + 1) by linarith) hF0,
        mul_nonneg h1.le hN0, mul_nonneg (sub_nonneg.2 hc1) (mul_pos (mul_pos h1
          (show 0 < -x by linarith)) (show 0 < -(x + 1) by linarith)).le, mul_pos h1 hr0]
  · set A := (1 - s) * fall (5 / 8) (1 / 40) b + s * (1 - b)
    set B := (1 - s) * neckDepth b + s * b
    have hA : 0 ≤ A := add_nonneg (mul_nonneg (by linarith) hF0) (mul_nonneg hs0 (by linarith))
    have hB : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) hN0) (mul_nonneg hs0 hb0)
    rcases hc with hx | hx
    · nlinarith [mul_pos (mul_pos (show 0 < x - 1 by linarith) (show 0 < x by linarith))
        (show 0 < x + 1 by linarith), mul_nonneg (show 0 ≤ x + 1 by linarith) hA,
        mul_nonneg (show 0 ≤ x - 1 by linarith) hB]
    · nlinarith [mul_pos (mul_pos (show 0 < 1 - x by linarith) (show 0 < -x by linarith))
        (show 0 < -(x + 1) by linarith), mul_nonneg (show 0 ≤ -(x + 1) by linarith) hA,
        mul_nonneg (show 0 ≤ 1 - x by linarith) hB]
  · have hu : 0 ≤ (1 - s) * b := mul_nonneg (by linarith) hb0
    have hu1 : (1 - s) * b ≤ 1 := mul_le_one₀ (by linarith) hb0 hb1
    rcases hc with hx | hx
    · nlinarith [mul_nonneg (mul_nonneg hs0 hu) (show 0 ≤ x by linarith), sq_nonneg (x - 1),
        mul_pos (show 0 < x - 1 by linarith) (show 0 < x ^ 2 + x + 1 by nlinarith)]
    · nlinarith [mul_nonneg (mul_nonneg hs0 hu) (show 0 ≤ -x by linarith),
        mul_pos (show 0 < -(x + 1) by linarith) (show 0 < x ^ 2 - x + 1 by nlinarith)]

private theorem fingerStage_regular_zero (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : fingerStage 0 s b x = 0) :
    deriv (fingerStage 0 s b) x ≠ 0 ∨
      b ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun c => fingerStage 0 s c x) b ≠ 0 := by
  have habs := abs_le.1 (abs_le_of_fingerStage_eq_zero 0 hs hb h)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  have hcube : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hid := hasDerivAt_id' x
  have hF : HasDerivAt (fall (5 / 8) (1 / 40)) (deriv (fall (5 / 8) (1 / 40)) b) b :=
    (contDiff_fall.differentiable (by simp) b).hasDerivAt
  have hN : HasDerivAt neckDepth (deriv neckDepth b) b :=
    (contDiff_neckDepth.differentiable (by simp) b).hasDerivAt
  have hF' : deriv (fall (5 / 8) (1 / 40)) b ≤ 0 := deriv_fall_nonpos (by norm_num)
  obtain ⟨hN', hNpos⟩ := deriv_neckDepth b
  refine or_iff_not_imp_left.2 fun hx => ?_
  rw [not_not] at hx
  simp only [fingerStage] at h
  set K := rise (5 / 8) (1 / 8)
  set R := tubeProfile
  set X := 3 * x + 3 / 2
  have hR : HasDerivAt R (deriv R X) X :=
    (isNeckProfile_tubeProfile.contDiff.differentiable (by simp) X).hasDerivAt
  have hdx := (((hcube.sub hid).add ((hid.add_const 1).mul_const (fall (5 / 8) (1 / 40) b))).add
    ((hid.sub_const 1).mul_const (neckDepth b))).add (((hid.sub_const 1).mul
      (((hR.comp x ((hid.const_mul 3).add_const (3 / 2))).sub_const 1).sub
        (hid.mul (hid.add_const 1)))).const_mul ((1 - s) * K b))
  have hdx' : deriv (fingerStage 0 s b) x = _ := hdx.deriv
  rw [hdx'] at hx
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, one_mul, mul_one] at hx
  set c := (1 - s) * K b
  rcases le_or_gt b (5 / 8) with hb5 | hb5
  · -- the fold of the sphere
    have hk : K b = 0 := rise_eq_zero (by norm_num) hb5
    simp only [c, hk, mul_zero, neckDepth_eq_zero (show b ≤ 15 / 16 by linarith), zero_mul,
      add_zero] at h hx
    set f := fall (5 / 8) (1 / 40) b
    have h' : (x + 1) * (x ^ 2 - x + f) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · obtain ⟨f0, f1⟩ := fall_mem_Icc (b := 5 / 8) (w := 1 / 40) (u := b)
      rw [show x = -1 by linarith] at hx
      norm_num at hx
      linarith
    · have h2 : (2 * x - 1) * (x + 1) = 0 := by linear_combination hx - h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [show x = 1 / 2 by linarith] at h1 ⊢
        have hf : f = 1 / 4 := by linarith
        have hlo : 5 / 8 - 1 / 40 < b := by
          by_contra hl
          rw [show f = 1 from fall_eq_one (by norm_num) (not_lt.1 hl)] at hf
          norm_num at hf
        have hhi : b < 5 / 8 := lt_of_le_of_ne hb5 fun e => by
          rw [show f = 0 from fall_eq_zero (by norm_num) e.ge] at hf
          norm_num at hf
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        have hk' : deriv K b = 0 := (show IsLocalMin K b from
          Eventually.of_forall fun v => by rw [hk]; exact rise_mem_Icc.1).deriv_eq_zero
        have hn' : deriv neckDepth b = 0 := by
          refine le_antisymm ?_ hN'
          have hm : IsLocalMin neckDepth b := by
            filter_upwards [Iio_mem_nhds (show b < 15 / 16 by linarith)] with v hv
            rw [neckDepth_eq_zero (show b ≤ 15 / 16 by linarith), neckDepth_eq_zero (le_of_lt hv)]
          exact hm.deriv_eq_zero.le
        have hdb := ((((hF.const_mul ((1 / 2 : ℝ) + 1))).const_add ((1 / 2 : ℝ) ^ 3 - 1 / 2)).add
          (hN.const_mul ((1 / 2 : ℝ) - 1))).add ((((contDiff_rise.differentiable (by simp)
            b).hasDerivAt (f := K)).const_mul (1 - s)).mul_const
              (((1 / 2 : ℝ) - 1) * (R (3 * (1 / 2) + 3 / 2) - 1 - 1 / 2 * (1 / 2 + 1))))
        have hdb' : deriv (fun c => fingerStage 0 s c (1 / 2)) b = _ := hdb.deriv
        rw [hdb', hk', hn']
        have := deriv_fall_neg (b := 5 / 8) (w := 1 / 40) (u := b) (by norm_num) hlo hhi
        norm_num
        exact this.ne
      · obtain ⟨f0, f1⟩ := fall_mem_Icc (b := 5 / 8) (w := 1 / 40) (u := b)
        rw [show x = -1 by linarith] at hx
        norm_num at hx
        linarith
  · -- the neck
    have hf : fall (5 / 8) (1 / 40) b = 0 := fall_eq_zero (by norm_num) hb5.le
    rw [hf] at h hx
    obtain ⟨hk0, hk1⟩ := rise_mem_Icc (a := 5 / 8) (w := 1 / 8) (u := b)
    have hc0 : 0 ≤ c := mul_nonneg (by linarith) hk0
    have hc1 : c ≤ 1 := mul_le_one₀ (by linarith) hk0 hk1
    obtain ⟨hn0, hn1⟩ := neckDepth_mem hb1
    have hfac : (x - 1) * ((1 - c) * (x * (x + 1)) + c * (R X - 1) + neckDepth b) = 0 := by
      linear_combination h
    rcases eq_or_lt_of_le habs.2 with e | hx1
    · exfalso
      subst e
      have : 1 < R X := isNeckProfile_tubeProfile.one_lt (by norm_num [X])
      norm_num [X] at hx this
      rcases eq_or_lt_of_le hc1 with e | e
      · rw [e] at hx; linarith
      · nlinarith [mul_nonneg hc0 (show 0 ≤ R (9 / 2) - 1 by linarith)]
    have hbr := (mul_eq_zero.1 hfac).resolve_left (by linarith)
    rcases le_or_gt b (15 / 16) with hn | hn
    · exfalso
      rw [neckDepth_eq_zero hn] at hfac hx
      refine isNeckProfile_tubeProfile.flat_ne_zero hx1 hc0 hc1 (by linear_combination hfac) ?_
      linear_combination hx
    · have hk : K b = 1 := rise_eq_one (by norm_num) (by linarith)
      have hb1' : b < 1 := lt_of_le_of_ne hb1 fun e => by
        subst e
        rw [neckDepth_one, show c = 1 - s by simp [c, hk]] at hbr
        have hRp := tubeProfile_pos X
        nlinarith [sq_nonneg (x + 1 / 2), mul_nonneg (show 0 ≤ 1 - s by linarith) hRp.le,
          mul_nonneg hs0 (show 0 ≤ x * (x + 1) + 1 by nlinarith [sq_nonneg (x + 1 / 2)])]
      refine ⟨⟨by linarith, hb1'⟩, ?_⟩
      have hk' : deriv K b = 0 := (show IsLocalMax K b from
        Eventually.of_forall fun v => by rw [hk]; exact rise_mem_Icc.2).deriv_eq_zero
      have hf' : deriv (fall (5 / 8) (1 / 40)) b = 0 := (show IsLocalMin (fall (5 / 8) (1 / 40)) b
        from Eventually.of_forall fun v => by rw [hf]; exact fall_mem_Icc.1).deriv_eq_zero
      have hdb := (((hF.const_mul (x + 1)).const_add (x ^ 3 - x)).add
        (hN.const_mul (x - 1))).add ((((contDiff_rise.differentiable (by simp)
          b).hasDerivAt (f := K)).const_mul (1 - s)).mul_const
            ((x - 1) * (R X - 1 - x * (x + 1))))
      have hdb' : deriv (fun c => fingerStage 0 s c x) b = _ := hdb.deriv
      rw [hdb', hk', hf']
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      exact mul_ne_zero (by linarith) (hNpos hn).ne'

private theorem fingerStage_regular_one (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : fingerStage 1 s b x = 0) :
    deriv (fingerStage 1 s b) x ≠ 0 ∨
      b ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun c => fingerStage 1 s c x) b ≠ 0 := by
  have habs := abs_le.1 (abs_le_of_fingerStage_eq_zero 1 hs hb h)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  have hcube : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hid := hasDerivAt_id' x
  have hF : HasDerivAt (fall (5 / 8) (1 / 40)) (deriv (fall (5 / 8) (1 / 40)) b) b :=
    (contDiff_fall.differentiable (by simp) b).hasDerivAt
  have hN : HasDerivAt neckDepth (deriv neckDepth b) b :=
    (contDiff_neckDepth.differentiable (by simp) b).hasDerivAt
  have hF' : deriv (fall (5 / 8) (1 / 40)) b ≤ 0 := deriv_fall_nonpos (by norm_num)
  obtain ⟨hN', hNpos⟩ := deriv_neckDepth b
  refine or_iff_not_imp_left.2 fun hx => ?_
  rw [not_not] at hx
  simp only [fingerStage] at h
  set A := (1 - s) * fall (5 / 8) (1 / 40) b + s * (1 - b)
  set B := (1 - s) * neckDepth b + s * b
  have hdx := ((hcube.sub hid).add ((hid.add_const 1).mul_const A)).add
    ((hid.sub_const 1).mul_const B)
  have hdx' : deriv (fingerStage 1 s b) x = _ := hdx.deriv
  rw [hdx', one_mul, one_mul] at hx
  obtain ⟨hF0, hF1⟩ := fall_mem_Icc (b := 5 / 8) (w := 1 / 40) (u := b)
  obtain ⟨hn0, hn1⟩ := neckDepth_mem hb1
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (by linarith) hF0) (mul_nonneg hs0 (by linarith))
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by linarith) hn0) (mul_nonneg hs0 hb0)
  have hxs : x ^ 2 < 1 := by nlinarith
  have hp : 0 < x + 1 := by nlinarith
  have hm : x - 1 < 0 := by nlinarith
  have hb0' : 0 < b := lt_of_le_of_ne hb0 fun e => by
    subst e
    simp only [A, B, neckDepth_eq_zero (show (0:ℝ) ≤ 15 / 16 by norm_num),
      fall_eq_one (by norm_num : (0:ℝ) < 1 / 40) (show (0:ℝ) ≤ 5 / 8 - 1 / 40 by norm_num)] at hx h
    ring_nf at hx h
    obtain rfl : x = 0 := by nlinarith [sq_nonneg x]
    norm_num at h
  have hb1' : b < 1 := lt_of_le_of_ne hb1 fun e => by
    subst e
    simp only [A, B, neckDepth_one, fall_eq_zero (by norm_num : (0:ℝ) < 1 / 40)
      (show (5 / 8 : ℝ) ≤ 1 by norm_num)] at hx h
    ring_nf at hx h
    nlinarith [sq_nonneg x]
  refine ⟨⟨hb0', hb1'⟩, ?_⟩
  have hdb := ((((hF.const_mul (1 - s)).add (((hasDerivAt_id' b).const_sub 1).const_mul s)
    ).const_mul (x + 1)).const_add (x ^ 3 - x)).add
      (((hN.const_mul (1 - s)).add ((hasDerivAt_id' b).const_mul s)).const_mul (x - 1))
  have hdb' : deriv (fun c => fingerStage 1 s c x) b = _ := hdb.deriv
  rw [hdb']
  intro h0
  rcases eq_or_lt_of_le hs0 with e | hspos
  · subst e
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
    simp only [A, B, sub_zero, one_mul, zero_mul, add_zero] at h hx
    have e1 : (x + 1) * deriv (fall (5 / 8) (1 / 40)) b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le hF'
    have e2 : (x - 1) * deriv neckDepth b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm.le hN'
    have hFz : deriv (fall (5 / 8) (1 / 40)) b = 0 :=
      (mul_eq_zero.1 (show _ = (0:ℝ) by linarith)).resolve_left hp.ne'
    have hn : b ≤ 15 / 16 := by
      by_contra hn
      exact (mul_neg_of_neg_of_pos hm (hNpos (not_le.1 hn))).ne (by linarith)
    rw [neckDepth_eq_zero hn] at hx h
    rcases le_or_gt b (5 / 8 - 1 / 40) with hlo | hlo
    · rw [fall_eq_one (by norm_num) hlo] at hx h
      nlinarith [sq_nonneg x]
    · rcases lt_or_ge b (5 / 8) with hhi | hhi
      · exact (deriv_fall_neg (by norm_num) hlo hhi).ne hFz
      · rw [fall_eq_zero (by norm_num) hhi] at hx h
        have h3 : x * (x ^ 2 - 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h3 with e | e <;> nlinarith
  · nlinarith [mul_pos hspos hp, mul_pos hspos (neg_pos.2 hm),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) hp.le) (neg_nonneg.2 hF'),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hm.le)) hN']

private theorem fingerStage_regular_two (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : fingerStage 2 s b x = 0) :
    deriv (fingerStage 2 s b) x ≠ 0 ∨
      b ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun c => fingerStage 2 s c x) b ≠ 0 := by
  have habs := abs_le.1 (abs_le_of_fingerStage_eq_zero 2 hs hb h)
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  have hcube : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hid := hasDerivAt_id' x
  have hF : HasDerivAt (fall (5 / 8) (1 / 40)) (deriv (fall (5 / 8) (1 / 40)) b) b :=
    (contDiff_fall.differentiable (by simp) b).hasDerivAt
  have hN : HasDerivAt neckDepth (deriv neckDepth b) b :=
    (contDiff_neckDepth.differentiable (by simp) b).hasDerivAt
  have hF' : deriv (fall (5 / 8) (1 / 40)) b ≤ 0 := deriv_fall_nonpos (by norm_num)
  obtain ⟨hN', hNpos⟩ := deriv_neckDepth b
  refine or_iff_not_imp_left.2 fun hx => ?_
  rw [not_not] at hx
  simp only [fingerStage] at h
  have hdx := (((hcube.add_const 1).sub_const (2 * (1 - s) * b))).add
    (hid.const_mul (s * (1 - s) * b))
  have hdx' : deriv (fingerStage 2 s b) x = _ := hdx.deriv
  rw [hdx', mul_one] at hx
  have h0 : 0 ≤ s * (1 - s) * b := mul_nonneg (mul_nonneg hs0 (by linarith)) hb0
  obtain rfl : x = 0 := by nlinarith [sq_nonneg x]
  norm_num at h
  have hne : (1 - s) * b = 1 / 2 := by linarith
  have hs : s = 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hx
    rw [mul_assoc, hne] at hx
    linarith
  subst hs
  norm_num at hne
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hdb := ((((hasDerivAt_id' b).const_mul (2 * (1 - 0 : ℝ))).const_sub ((0 : ℝ) ^ 3 + 1))).add
    ((((hasDerivAt_id' b).const_mul ((0 : ℝ) * (1 - 0))).mul_const (0 : ℝ)))
  have hdb' : deriv (fun c => fingerStage 2 0 c 0) b = _ := hdb.deriv
  rw [hdb']
  norm_num

/-- **The families are regular.** -/
theorem fingerStage_regular (j : Fin 3) (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : fingerStage j s b x = 0) :
    deriv (fingerStage j s b) x ≠ 0 ∨
      b ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun c => fingerStage j s c x) b ≠ 0 := by
  fin_cases j
  exacts [fingerStage_regular_zero hs hb h, fingerStage_regular_one hs hb h,
    fingerStage_regular_two hs hb h]

/-- A regular function of the bump and of `x` gives a regular sheet. -/
theorem fderiv_bumpSheet_ne_zero {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (uncurry g)) {q : Slice}
    (h : deriv (g (bump q.1)) q.2 ≠ 0 ∨
      bump q.1 ∈ Ioo (0 : ℝ) 1 ∧ deriv (fun c => g c q.2) (bump q.1) ≠ 0) :
    fderiv ℝ (fun y : Slice => g (bump y.1) y.2) q ≠ 0 := by
  have hgd := (hg.differentiable (by simp) (bump q.1, q.2)).hasFDerivAt
  have hb : HasDerivAt (fun c => g c q.2) (fderiv ℝ (uncurry g) (bump q.1, q.2) (1, 0))
      (bump q.1) :=
    hgd.comp_hasDerivAt_of_eq _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)) rfl
  have hx : HasDerivAt (g (bump q.1)) (fderiv ℝ (uncurry g) (bump q.1, q.2) (0, 1)) q.2 :=
    hgd.comp_hasDerivAt_of_eq _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)) rfl
  have hF : HasFDerivAt (fun y : Slice => g (bump y.1) y.2)
      ((fderiv ℝ (uncurry g) (bump q.1, q.2)).comp
        (((fderiv ℝ bump q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ))) q :=
    hgd.comp q (f := fun y : Slice => (bump y.1, y.2))
      (((contDiff_bump.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
        hasFDerivAt_snd)
  rw [hF.fderiv]
  intro h0
  rcases h with h | ⟨hb01, h⟩
  · refine h ?_
    rw [hx.deriv]
    simpa using DFunLike.congr_fun h0 ((0 : ℂ), (1 : ℝ))
  · refine h ?_
    rw [hb.deriv]
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ bump q.1 v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact fderiv_bump_ne_zero hb01.1.ne' hb01.2.ne (ContinuousLinearMap.ext hall)
    have h1 := DFunLike.congr_fun h0 (v, (0 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply] at h1
    rw [show ((fderiv ℝ bump q.1 v, (0 : ℝ)) : ℝ × ℝ) = fderiv ℝ bump q.1 v • (1, 0) by simp,
      map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hv

end Lasagna.TwistModel

end
