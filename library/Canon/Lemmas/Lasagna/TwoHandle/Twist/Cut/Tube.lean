/-
The family which carries the tube form to the born band with the tube put in.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Angle
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.FingerStages
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Laws

/-!
# From the tube form to the born band with the tube

In three phases the neck is straightened, its bump is narrowed, and the weight of the neck and
the sheet beside it are moved to those of the born band.  One family of regular sheets, constant
near the two spheres, does all three.

## Main results

* `Lasagna.TwistModel.tubeFamily`, with its two ends and its regularity.
* `Lasagna.TwistModel.isIsotopicRel_bornTube`: the tube form and the born band with the tube are
  isotopic for fields of equal angles at the edges.
* `Lasagna.TwistModel.tubeStep`: the first equation of the cut.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

universe v w

open LevelSheet

variable {a b c s : ℝ} {q : Slice}

/-- The sheet beside the neck with weight `c` of the born band. -/
def tubeBase (c : ℝ) (q : Slice) : ℝ :=
  (1 - c) * tripleFn (cubicSheet ramp tilt tilt) q + c * bornFn q

/-- The bump with weight `b` of the narrowed one. -/
def tubeBump (b : ℝ) (w : ℂ) : ℝ := (1 - b) * bump w + b * neckBump w

/-- The weight of the neck. -/
def tubeWeight (a c : ℝ) (w : ℂ) : ℝ := a * ((1 - c) * band (‖w‖ ^ 2) + c * cutWeight w)

/-- The sheet of the weights `a`, `b`, `c` of the three phases. -/
def tubeLevel (a b c : ℝ) (q : Slice) : ℝ :=
  tubeBase c q + tubeWeight a c q.1 *
    ((q.2 - 1) * (tubeProfile (3 * q.2 + 3 / 2) - 1 + 1 * tubeBump b q.1) - tubeBase c q) -
    (1 - a) * bump q.1

/-- The three phases after one another. -/
def tubeFamily (y : ℝ × Slice) : ℝ :=
  tubeLevel (rise 0 (1 / 3) y.1) (rise (1 / 3) (1 / 3) y.1) (rise (2 / 3) (1 / 3) y.1) y.2

theorem contDiff_cubicSheet_ramp : ContDiff ℝ ∞ (cubicSheet ramp tilt tilt) :=
  (contDiff_cubicSheet (E := ℝ) (p := fun _ => ramp) (qp := fun _ => tilt) (qm := fun _ => tilt)
    (contDiff_ramp.comp contDiff_snd) (contDiff_tilt.comp contDiff_snd)
    (contDiff_tilt.comp contDiff_snd)).comp (contDiff_const.prodMk contDiff_id) (f := fun y =>
      ((0 : ℝ), y))

theorem cubicSheet_ramp_eq (q : Slice) :
    cubicSheet ramp tilt tilt q =
      q.2 ^ 3 - ramp (‖q.1‖ ^ 2) * q.2 + tilt (‖q.1‖ ^ 2) := by
  rw [cubicSheet, sub_self, zero_div, zero_mul, add_zero, add_self_div_two]

theorem tripleFn_ramp_eq (q : Slice) :
    tripleFn (cubicSheet ramp tilt tilt) q = (q.2 + shift (‖q.1‖ ^ 2)) ^ 3 -
      ramp (‖q.1‖ ^ 2) * (q.2 + shift (‖q.1‖ ^ 2)) + tilt (‖q.1‖ ^ 2) :=
  cubicSheet_ramp_eq _

theorem contDiff_tubeFamily : ContDiff ℝ ∞ tubeFamily := by
  have hw : ContDiff ℝ ∞ fun y : ℝ × Slice => y.2.1 := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun y : ℝ × Slice => y.2.2 := contDiff_snd.comp contDiff_snd
  have hr : ∀ t, ContDiff ℝ ∞ fun y : ℝ × Slice => rise t (1 / 3) y.1 := fun t =>
    contDiff_rise.comp contDiff_fst
  have hB : ContDiff ℝ ∞ fun y : ℝ × Slice => tubeBase (rise (2 / 3) (1 / 3) y.1) y.2 :=
    ((contDiff_const.sub (hr _)).mul
      ((contDiff_cubicSheet_ramp.comp contDiff_shiftMap).comp contDiff_snd)).add
        ((hr _).mul (contDiff_bornFn.comp contDiff_snd))
  have hb : ContDiff ℝ ∞ fun y : ℝ × Slice => bump y.2.1 := contDiff_bump.comp hw
  exact (hB.add (((hr 0).mul (((contDiff_const.sub (hr _)).mul
      (contDiff_band.comp ((contDiff_norm_sq ℝ).comp hw))).add
        ((hr _).mul (contDiff_cutWeight.comp hw)))).mul
      (((hx.sub contDiff_const).mul
        (((isNeckProfile_tubeProfile.contDiff.comp
          ((contDiff_const.mul hx).add contDiff_const)).sub contDiff_const).add
          (contDiff_const.mul (((contDiff_const.sub (hr _)).mul hb).add
            ((hr _).mul (contDiff_neckBump.comp hw)))))).sub hB))).sub
    ((contDiff_const.sub (hr 0)).mul hb)

/-- Before the band is moved the level is that of the straightened neck. -/
theorem tubeLevel_eq_neckSheet (a : ℝ) (hu : ‖q.1‖ ^ 2 ≤ 221 / 100) :
    tubeLevel a 0 0 q = neckSheet tubeProfile a 1 q := by
  simp only [tubeLevel, tubeBase, tubeBump, tubeWeight, neckSheet, tripleFn_of_le hu]
  ring

theorem tubeFamily_zero : (fun q => tubeFamily (0, q)) = tripleFn tubeForm := by
  funext q
  have h0 : rise 0 (1 / 3) 0 = 0 := rise_eq_zero (by norm_num) le_rfl
  have h1 : ∀ t, 0 ≤ t → rise t (1 / 3) 0 = 0 := fun t ht => rise_eq_zero (by norm_num) ht
  simp only [tubeFamily, h0, h1 (1 / 3) (by norm_num), h1 (2 / 3) (by norm_num)]
  set y : Slice := (q.1, q.2 + shift (‖q.1‖ ^ 2)) with hy
  show tubeLevel 0 0 0 q = tubeForm y
  have e : tubeLevel 0 0 0 q = neckSheet tubeProfile 0 1 y := by
    simp only [tubeLevel, tubeBase, tubeBump, tubeWeight, neckSheet, tripleFn, ← hy]
    ring
  rw [e]
  rcases le_or_gt (1 / 2) (‖q.1‖ ^ 2) with hu | hu
  · exact neckSheet_zero (q := y) hu 1
  · rw [neckSheet, tubeForm, cubicSheet, cubicSheet, band_eq_zero (Or.inl (by linarith)),
      bump_eq_zero (w := y.1) (Or.inl (show ‖q.1‖ ^ 2 ≤ 111 / 100 by linarith)),
      dip_eq_zero (Or.inl (show ‖q.1‖ ^ 2 ≤ 111 / 100 by linarith)), sub_zero]
    ring

theorem tubeFamily_one : (fun q => tubeFamily (1, q)) = bornTube := by
  funext q
  have h : ∀ t, t ≤ 2 / 3 → rise t (1 / 3) 1 = 1 := fun t ht =>
    rise_eq_one (by norm_num) (by linarith)
  simp only [tubeFamily, h 0 (by norm_num), h (1 / 3) (by norm_num), h (2 / 3) le_rfl, tubeLevel,
    tubeBase, tubeBump, tubeWeight, bornTube, sheetOver]
  ring

/-! ### The sheet beside the neck -/

theorem contDiff_tubeBase (c : ℝ) : ContDiff ℝ ∞ (tubeBase c) :=
  (contDiff_const.mul (contDiff_cubicSheet_ramp.comp contDiff_shiftMap)).add
    (contDiff_const.mul contDiff_bornFn)

theorem tubeBase_of_low (c : ℝ) (hu : ‖q.1‖ ^ 2 ≤ 31 / 20) : tubeBase c q = q.2 ^ 3 - q.2 := by
  rw [tubeBase, tripleFn_of_le (by linarith), cubicSheet_band hu, bornFn_of_low (by linarith)]
  ring

theorem tubeBase_eventuallyEq_low (c : ℝ) (hu : ‖q.1‖ ^ 2 < 31 / 20) :
    tubeBase c =ᶠ[𝓝 q] fun y => y.2 ^ 3 - y.2 :=
  eventually_of_mem ((continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds hu))
    fun _ hy => tubeBase_of_low c (le_of_lt hy)

/-- Below `21/10` it is a cubic sheet of one term. -/
theorem tubeBase_eq_cubicSheet (c : ℝ) (hu : ‖q.1‖ ^ 2 ≤ 21 / 10) :
    tubeBase c q = cubicSheet (fun u => (1 - c) * ramp u + c * (1 - bornTerm u))
      (fun u => (1 - c) * tilt u + c * bornTerm u)
      (fun u => (1 - c) * tilt u + c * bornTerm u) q := by
  rw [tubeBase, tripleFn_of_le (by linarith), cubicSheet_ramp_eq, bornFn_of_le (by linarith),
    cubicSheet, sub_self, zero_div, zero_mul, add_zero, add_self_div_two]
  ring

/-- There it has no tangency. -/
theorem noTangency_tubeBase (hc : c ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    NoTangency (fun u => (1 - c) * ramp u + c * (1 - bornTerm u))
      (fun u => (1 - c) * tilt u + c * bornTerm u) u := by
  obtain ⟨hc0, hc1⟩ := hc
  rcases eq_or_lt_of_le hc0 with rfl | hcp
  · simpa using noTangency_tilt u
  intro x h0 h3
  obtain ⟨hq, hq2⟩ := eq_two_mul_cube h0 h3
  beta_reduce at h3 hq hq2
  rcases le_or_gt u (25 / 16) with hu | hu
  · rw [bornTerm_eq_zero hu, ramp_eq_one (by linarith)] at hq2
    obtain ⟨t0, t1⟩ := tilt_mem_Icc u
    have : (1 - c) * tilt u ≤ 1 / 10 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) t0]
  rcases le_or_gt (41 / 20) u with hu' | hu'
  · have hb := two_le_bornTerm (show 51 / 25 ≤ u by linarith)
    rw [ramp_eq_neg_one (by linarith)] at h3
    nlinarith [sq_nonneg x]
  have hx : 0 ≤ x := by
    by_contra hx
    have := mul_nonneg (sub_nonneg.2 hc1) (tilt_mem_Icc u).1
    have := mul_nonneg hc0 (bornTerm_nonneg u)
    nlinarith [mul_pos (show 0 < -x by linarith) (mul_pos (show 0 < -x by linarith)
      (show 0 < -x by linarith))]
  have hb := deriv_bornTerm_pos hu (by linarith)
  have hdb := (contDiff_bornTerm.differentiable (by simp) u).hasDerivAt
  have hdp : HasDerivAt (fun u => (1 - c) * ramp u + c * (1 - bornTerm u))
      ((1 - c) * deriv ramp u + c * -deriv bornTerm u) u :=
    ((contDiff_ramp.differentiable (by simp) u).hasDerivAt.const_mul _).add
      ((hdb.const_sub 1).const_mul _)
  have hdq : HasDerivAt (fun u => (1 - c) * tilt u + c * bornTerm u)
      ((1 - c) * deriv tilt u + c * deriv bornTerm u) u :=
    ((contDiff_tilt.differentiable (by simp) u).hasDerivAt.const_mul _).add (hdb.const_mul _)
  rw [hdp.deriv, hdq.deriv]
  have h1 := mul_nonneg (sub_nonneg.2 hc1) (deriv_tilt_nonneg (u := u) hu')
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 (deriv_ramp_nonpos u))) hx
  have h4 := mul_nonneg (mul_nonneg hc0 hb.le) hx
  have h5 := mul_pos hcp hb
  intro he
  nlinarith

/-- The sheet beside the neck is regular. -/
theorem fderiv_tubeBase_ne_zero (hc : c ∈ Icc (0 : ℝ) 1) (h0 : tubeBase c q = 0) :
    fderiv ℝ (tubeBase c) q ≠ 0 := by
  obtain ⟨hc0, hc1⟩ := hc
  set u := ‖q.1‖ ^ 2 with hu'
  rcases le_or_gt u (1 / 2) with hu | hu
  · intro hz
    have he := tubeBase_eventuallyEq_low c (q := q) (show ‖q.1‖ ^ 2 < 31 / 20 by linarith)
    have h1 := fderiv_of_eventuallyEq_snd he (f := fun x => x ^ 3 - x)
      (((hasDerivAt_pow 3 q.2).sub (hasDerivAt_id q.2)).congr_deriv (by norm_num :
        _ = 3 * q.2 ^ 2 - 1)) ((0 : ℂ), (1 : ℝ))
    rw [he.self_of_nhds] at h0
    rw [hz] at h1
    simp at h1
    have : q.2 * (q.2 ^ 2 - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at h1; norm_num at h1
    · nlinarith
  rcases lt_or_ge u (21 / 10) with hu2 | hu2
  · have he : tubeBase c =ᶠ[𝓝 q] cubicSheet (fun u => (1 - c) * ramp u + c * (1 - bornTerm u))
        (fun u => (1 - c) * tilt u + c * bornTerm u)
        (fun u => (1 - c) * tilt u + c * bornTerm u) :=
      eventually_of_mem ((continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hu2)) fun y hy => tubeBase_eq_cubicSheet c (le_of_lt hy)
    rw [he.fderiv_eq]
    exact fderiv_cubicSheet_ne_zero
      ((contDiff_const.mul contDiff_ramp).add
        (contDiff_const.mul (contDiff_const.sub contDiff_bornTerm)))
      ((contDiff_const.mul contDiff_tilt).add (contDiff_const.mul contDiff_bornTerm))
      ((contDiff_const.mul contDiff_tilt).add (contDiff_const.mul contDiff_bornTerm))
      hu (fun _ => le_rfl) (he.self_of_nhds ▸ h0) (noTangency_tubeBase ⟨hc0, hc1⟩ _)
      (noTangency_tubeBase ⟨hc0, hc1⟩ _)
  -- further out it increases in `x`
  intro hz
  set e := rise (43 / 20) (7 / 100) u with he
  set r := bornTerm u with hr
  set y := q.2 + shift u with hy
  have hl : HasDerivAt (fun x : ℝ => tubeBase c (q.1, x))
      ((1 - c) * (3 * y ^ 2 + 1) +
        c * ((1 - e) * (3 * q.2 ^ 2 - (1 - r)) + e * (3 * (q.2 + 1) ^ 2 + 1))) q.2 := by
    simp only [tubeBase, tripleFn_ramp_eq, bornFn]
    rw [← hu', ← he, ← hr, ramp_eq_neg_one (show 19 / 10 ≤ u by linarith),
      tilt_eq_zero (Or.inr hu2)]
    have hsh := (hasDerivAt_id q.2).add_const (shift u)
    have h := ((((hsh.pow 3).sub (hsh.const_mul (-1))).add_const (0 : ℝ)).const_mul (1 - c)).add
      (((((((hasDerivAt_pow 3 q.2)).sub ((hasDerivAt_id q.2).const_mul (1 - r))).add_const
      r).const_mul (1 - e)).add (((((hasDerivAt_id q.2).add_const 1).pow 3).add
        ((hasDerivAt_id q.2).add_const 1)).const_mul e)).const_mul c)
    exact h.congr_deriv (by simp [hy])
  have hx : (1 - c) * (3 * y ^ 2 + 1) +
      c * ((1 - e) * (3 * q.2 ^ 2 - (1 - r)) + e * (3 * (q.2 + 1) ^ 2 + 1)) = 0 := by
    refine hl.unique ?_
    have h := ((contDiff_tubeBase c).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
    exact h.congr_deriv (by rw [hz]; rfl)
  obtain ⟨e0, e1⟩ := rise_mem_Icc (a := 43 / 20) (w := 7 / 100) (u := u)
  rw [← he] at e0 e1
  have h2 : 2 ≤ r := two_le_bornTerm (by linarith)
  have ha : 1 ≤ (1 - e) * (3 * q.2 ^ 2 - (1 - r)) + e * (3 * (q.2 + 1) ^ 2 + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 e1) (sq_nonneg q.2), mul_nonneg e0 (sq_nonneg (q.2 + 1)),
      mul_nonneg (sub_nonneg.2 e1) (sub_nonneg.2 h2)]
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg y), mul_le_mul_of_nonneg_left ha hc0]

/-! ### The bump and the weight -/

/-- The narrowed bump moves with the bump. -/
theorem exists_fderiv_neckBump (w : ℂ) :
    ∃ d : ℝ, 0 ≤ d ∧ (neckBump w ≠ 0 → 0 < d) ∧ fderiv ℝ neckBump w = d • fderiv ℝ bump w := by
  obtain ⟨h0, h1⟩ := deriv_neckDepth (bump w)
  refine ⟨_, h0, fun h => h1 (not_le.1 fun h' => h (neckBump_eq_zero h')), ?_⟩
  exact (((contDiff_neckDepth.differentiable (by simp) (bump w)).hasDerivAt).comp_hasFDerivAt w
    (contDiff_bump.differentiable (by simp) w).hasFDerivAt).fderiv

theorem contDiff_tubeBump (b : ℝ) : ContDiff ℝ ∞ (tubeBump b) :=
  (contDiff_const.mul contDiff_bump).add (contDiff_const.mul contDiff_neckBump)

theorem tubeBump_mem_Icc (hb : b ∈ Icc (0 : ℝ) 1) (w : ℂ) : tubeBump b w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p0, p1⟩ := bump_mem_Icc w
  obtain ⟨n0, n1⟩ := neckBump_mem_Icc w
  obtain ⟨hb0, hb1⟩ := hb
  unfold tubeBump
  constructor <;> nlinarith

theorem bump_ne_zero_of_neckBump {w : ℂ} (h : neckBump w ≠ 0) : 15 / 16 < bump w := by
  by_contra hc
  exact h (neckBump_eq_zero (not_lt.1 hc))

theorem fderiv_tubeBump_ne_zero (hb : b ∈ Icc (0 : ℝ) 1) (w : ℂ) (h0 : tubeBump b w ≠ 0)
    (h1 : tubeBump b w ≠ 1) : fderiv ℝ (tubeBump b) w ≠ 0 := by
  obtain ⟨hb0, hb1⟩ := hb
  have hne : bump w ≠ 0 := fun h => h0 (by
    rw [tubeBump, h, neckBump_eq_zero (by rw [h]; norm_num)]; ring)
  have hne1 : bump w ≠ 1 := fun h => h1 (by
    rw [tubeBump, h, neckBump_eq_one_iff.2 h]; ring)
  obtain ⟨d, hd0, hdp, hd⟩ := exists_fderiv_neckBump w
  have hF : HasFDerivAt (tubeBump b) _ w :=
    ((contDiff_bump.differentiable (by simp) w).hasFDerivAt.const_mul (1 - b)).add
      ((contDiff_neckBump.differentiable (by simp) w).hasFDerivAt.const_mul b)
  rw [hF.fderiv, hd, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) (fderiv_bump_ne_zero hne hne1)
  rcases eq_or_lt_of_le hb1 with rfl | hlt
  · have := hdp fun h => h0 (by rw [tubeBump, h]; ring)
    linarith
  · nlinarith [mul_nonneg hb0 hd0]

theorem contDiff_tubeWeight (a c : ℝ) : ContDiff ℝ ∞ (tubeWeight a c) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_band.comp (contDiff_norm_sq ℝ))).add
    (contDiff_const.mul contDiff_cutWeight))

theorem tubeWeight_mem_Icc (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    tubeWeight a c w ∈ Icc (0 : ℝ) a := by
  obtain ⟨p0, p1⟩ := band_mem_Icc (‖w‖ ^ 2)
  obtain ⟨n0, n1⟩ := cutWeight_mem_Icc w
  obtain ⟨hc0, hc1⟩ := hc
  have h : (1 - c) * band (‖w‖ ^ 2) + c * cutWeight w ≤ 1 := by nlinarith
  have h' : 0 ≤ (1 - c) * band (‖w‖ ^ 2) + c * cutWeight w := by nlinarith
  exact ⟨mul_nonneg ha.1 h', (mul_le_mul_of_nonneg_left h ha.1).trans (by rw [mul_one])⟩

/-- Off the band of the neck there is neither weight nor bump. -/
theorem tubeWeight_eq_zero (a c : ℝ) {w : ℂ} (h : ‖w‖ ^ 2 ≤ 21 / 20 ∨ 31 / 20 ≤ ‖w‖ ^ 2) :
    tubeWeight a c w = 0 ∧ bump w = 0 := by
  have hb : bump w = 0 :=
    bump_eq_zero (h.imp (fun h => by linarith) fun h => by linarith)
  rw [tubeWeight, band_eq_zero h, cutWeight_eq_zero (by rw [hb]; norm_num), hb]
  exact ⟨by ring, rfl⟩

/-! ### The family -/

theorem tubeLevel_eq_tubeBase (a b c : ℝ) (h : ‖q.1‖ ^ 2 ≤ 21 / 20 ∨ 31 / 20 ≤ ‖q.1‖ ^ 2) :
    tubeLevel a b c q = tubeBase c q := by
  obtain ⟨h1, h2⟩ := tubeWeight_eq_zero a c h
  rw [tubeLevel, h1, h2]
  ring

/-- **The levels are regular.** -/
theorem fderiv_tubeLevel_ne_zero (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hab : a ≠ 1 → b = 0 ∧ c = 0) (hbc : c ≠ 0 → b = 1)
    (h0 : tubeLevel a b c q = 0) : fderiv ℝ (tubeLevel a b c) q ≠ 0 := by
  have hR := isNeckProfile_tubeProfile
  have hcrit : ∀ X, tubeProfile X = 1 - 1 → deriv tubeProfile X ≠ 0 := hcrit_tube
  have hcont := (continuous_fst (X := ℂ) (Y := ℝ)).norm.pow 2
  by_cases hu : ‖q.1‖ ^ 2 < 21 / 20 ∨ 31 / 20 < ‖q.1‖ ^ 2
  · have he : tubeLevel a b c =ᶠ[𝓝 q] tubeBase c := by
      rcases hu with hu | hu
      · exact eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu))
          fun y hy => tubeLevel_eq_tubeBase a b c (Or.inl (le_of_lt hy))
      · exact eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu))
          fun y hy => tubeLevel_eq_tubeBase a b c (Or.inr (le_of_lt hy))
    rw [he.fderiv_eq]
    exact fderiv_tubeBase_ne_zero hc (he.self_of_nhds ▸ h0)
  rw [not_or, not_lt, not_lt] at hu
  obtain ⟨hu1, hu2⟩ := hu
  by_cases ha1 : a = 1
  · subst ha1
    have e : tubeLevel 1 b c = fun y : Slice => tubeBase c y + tubeWeight 1 c y.1 *
        ((y.2 - 1) * (tubeProfile (3 * y.2 + 3 / 2) - 1 + 1 * tubeBump b y.1) - tubeBase c y) := by
      funext y
      rw [tubeLevel]
      ring
    rw [e] at h0 ⊢
    refine fderiv_weighted_ne_zero (contDiff_tubeBase c) hR ⟨zero_le_one, le_rfl⟩
      (contDiff_tubeWeight 1 c) (contDiff_tubeBump b)
      (fun w => tubeWeight_mem_Icc ⟨zero_le_one, le_rfl⟩ hc w) (tubeBump_mem_Icc hb)
      (fun w hw => ?_) (fderiv_tubeBump_ne_zero hb)
      (fun hk => ?_) hcrit (fderiv_tubeBase_ne_zero hc) h0
    · have hne : bump w ≠ 0 := fun h => hw (by
        rw [tubeBump, h, neckBump_eq_zero (by rw [h]; norm_num)]; ring)
      obtain ⟨u1, u2⟩ := mem_band_of_bump_ne_zero hne
      rw [tubeWeight, band_eq_one (by linarith) (by linarith)]
      by_cases hc0 : c = 0
      · subst hc0; ring
      · obtain rfl := hbc hc0
        have := bump_ne_zero_of_neckBump (w := w) fun h => hw (by rw [tubeBump, h]; ring)
        rw [cutWeight_eq_one (by linarith)]
        ring
    · refine tubeBase_eventuallyEq_low c ?_
      by_contra hc'
      exact hk (tubeWeight_eq_zero 1 c (Or.inr (not_lt.1 hc'))).1
  · obtain ⟨rfl, rfl⟩ := hab ha1
    have e : tubeLevel a 0 0 =ᶠ[𝓝 q] neckSheet tubeProfile a 1 :=
      eventually_of_mem (hcont.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show ‖q.1‖ ^ 2 < 221 / 100 by linarith)))
          fun y hy => tubeLevel_eq_neckSheet a (le_of_lt hy)
    rw [e.fderiv_eq]
    exact fderiv_neckSheet_ne_zero hR ha ⟨zero_le_one, le_rfl⟩
      (fun _ => ⟨rfl, tubeProfile_pos⟩) hcrit (by linarith) (e.self_of_nhds ▸ h0)

theorem tubeBase_bounds (hc : c ∈ Icc (0 : ℝ) 1) (h : 4 < |q.2|) :
    (0 < q.2 → 0 < tubeBase c q ∧ (c = 0 → 1 < tubeBase c q)) ∧
      (q.2 < 0 → tubeBase c q < 0) := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨s0, s1⟩ := rise_mem_Icc (a := 221 / 100) (w := 1 / 50) (u := ‖q.1‖ ^ 2)
  obtain ⟨r0, r1⟩ := rise_mem_Icc (a := 17 / 10) (w := 1 / 5) (u := ‖q.1‖ ^ 2)
  obtain ⟨t0, t1⟩ := tilt_mem_Icc (‖q.1‖ ^ 2)
  set y := q.2 + shift (‖q.1‖ ^ 2) with hy
  have hp : -1 ≤ ramp (‖q.1‖ ^ 2) ∧ ramp (‖q.1‖ ^ 2) ≤ 1 := by
    unfold ramp; constructor <;> linarith
  have hC := tripleFn_ramp_eq q
  rw [← hy] at hC
  simp only [shift] at hy
  constructor <;> intro hs
  · have hy3 : 3 < y := by rw [abs_of_pos hs] at h; linarith
    have h1 : 1 < tripleFn (cubicSheet ramp tilt tilt) q := by
      rw [hC]
      nlinarith [mul_le_mul_of_nonneg_right hp.2 (show 0 ≤ y by linarith),
        mul_pos (show 0 < y - 3 by linarith) (show 0 < y * y by positivity),
        mul_pos (show 0 < y - 3 by linarith) (show 0 < y by linarith)]
    have h2 : 0 < bornFn q := bornFn_sign.1 (by rw [abs_of_pos hs] at h; linarith)
    refine ⟨?_, fun h0 => by subst h0; simp only [tubeBase]; linarith⟩
    rcases eq_or_lt_of_le hc0 with rfl | hcp
    · simp only [tubeBase]; linarith
    · rw [tubeBase]
      nlinarith [mul_pos hcp h2, mul_nonneg (sub_nonneg.2 hc1) (zero_le_one.trans h1.le)]
  · have hy3 : y < -3 := by rw [abs_of_neg hs] at h; linarith
    have h1 : tripleFn (cubicSheet ramp tilt tilt) q < 0 := by
      rw [hC]
      nlinarith [mul_le_mul_of_nonneg_right hp.2 (show 0 ≤ -y by linarith),
        mul_pos (show 0 < -y - 3 by linarith) (show 0 < -y * -y by
          exact mul_pos (by linarith) (by linarith)),
        mul_pos (show 0 < -y - 3 by linarith) (show 0 < -y by linarith)]
    have h2 : bornFn q < 0 := bornFn_sign.2 (by rw [abs_of_neg hs] at h; linarith)
    rcases eq_or_lt_of_le hc0 with rfl | hcp
    · simp only [tubeBase]; linarith
    · rw [tubeBase]
      nlinarith [mul_neg_of_pos_of_neg hcp h2,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc1) h1.le]

theorem abs_le_of_tubeLevel_eq_zero (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hab : a ≠ 1 → c = 0) (h0 : tubeLevel a b c q = 0) :
    |q.2| ≤ 4 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨k0, ka⟩ := tubeWeight_mem_Icc ha hc q.1
  obtain ⟨f0, -⟩ := tubeBump_mem_Icc hb q.1
  obtain ⟨p0, p1⟩ := bump_mem_Icc q.1
  obtain ⟨hpos, hneg⟩ := tubeBase_bounds hc h
  set k := tubeWeight a c q.1 with hk
  have e : (1 - k) * tubeBase c q + k * ((q.2 - 1) *
      (tubeProfile (3 * q.2 + 3 / 2) - 1 + tubeBump b q.1)) = (1 - a) * bump q.1 := by
    rw [tubeLevel, ← hk] at h0; linear_combination h0
  have hR1 : 1 < tubeProfile (3 * q.2 + 3 / 2) := by
    refine isNeckProfile_tubeProfile.one_lt ?_
    rcases abs_cases q.2 with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hS : 0 < tubeProfile (3 * q.2 + 3 / 2) - 1 + tubeBump b q.1 := by linarith
  have hap : 0 ≤ (1 - a) * bump q.1 := mul_nonneg (sub_nonneg.2 ha.2) p0
  rcases abs_cases q.2 with ⟨he, hs⟩ | ⟨he, hs⟩ <;> rw [he] at h
  · obtain ⟨hB, hB'⟩ := hpos (by linarith)
    have hS' := mul_pos (show 0 < q.2 - 1 by linarith) hS
    rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · rcases eq_or_lt_of_le k0 with hk0 | hk0
      · rw [← hk0] at e; linarith
      · nlinarith [mul_pos hk0 hS', mul_nonneg (sub_nonneg.2 ka) hB.le]
    · have hB1 := hB' (hab hlt.ne)
      nlinarith [mul_nonneg k0 hS'.le, mul_lt_mul_of_pos_left hB1 (show 0 < 1 - k by linarith),
        mul_le_mul_of_nonneg_left p1 (show 0 ≤ 1 - a by linarith)]
  · have hB := hneg hs
    have hS' := mul_neg_of_neg_of_pos (show q.2 - 1 < 0 by linarith) hS
    rcases eq_or_lt_of_le k0 with hk0 | hk0
    · rw [← hk0] at e; linarith
    · nlinarith [mul_neg_of_pos_of_neg hk0 hS',
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - k by linarith [ha.2]) hB.le]

/-- The phases follow one another. -/
theorem phases (s : ℝ) : (rise 0 (1 / 3) s ≠ 1 → rise (1 / 3) (1 / 3) s = 0 ∧
      rise (2 / 3) (1 / 3) s = 0) ∧
    (rise (2 / 3) (1 / 3) s ≠ 0 → rise (1 / 3) (1 / 3) s = 1) := by
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : s < 1 / 3 := by
      by_contra hc
      exact h (rise_eq_one h3 (by linarith [not_lt.1 hc]))
    exact ⟨rise_eq_zero h3 this.le, rise_eq_zero h3 (by linarith)⟩
  · refine rise_eq_one h3 ?_
    by_contra hc
    exact h (rise_eq_zero h3 (by linarith [not_le.1 hc]))

theorem fderiv_tubeFamily_ne_zero (s : ℝ) {q : Slice} (h : tubeFamily (s, q) = 0) :
    fderiv ℝ (fun y => tubeFamily (s, y)) q ≠ 0 :=
  fderiv_tubeLevel_ne_zero rise_mem_Icc rise_mem_Icc rise_mem_Icc (phases s).1 (phases s).2 h

/-- Near the two spheres nothing moves. -/
theorem tubeFamily_edge (s : ℝ) {q : Slice}
    (h : ‖q.1‖ ^ 2 < 21 / 20 ∨ 223 / 100 < ‖q.1‖ ^ 2) :
    tubeFamily (s, q) = tripleFn tubeForm q := by
  have e : tubeForm (q.1, q.2 + shift (‖q.1‖ ^ 2)) =
      cubicSheet ramp tilt tilt (q.1, q.2 + shift (‖q.1‖ ^ 2)) := by
    simp only [tubeForm, cubicSheet, dip_eq_zero (h.imp (fun h => (by linarith :
      ‖q.1‖ ^ 2 ≤ 111 / 100)) fun h => by linarith), sub_zero]
  rw [tubeFamily, tubeLevel_eq_tubeBase _ _ _ (h.imp le_of_lt fun h => by linarith), tubeBase]
  rw [show tripleFn tubeForm q = tripleFn (cubicSheet ramp tilt tilt) q from e]
  rcases h with h | h
  · rw [tripleFn_of_le (by linarith), cubicSheet_band (by linarith), bornFn_of_low (by linarith)]
    ring
  · have h1 := (bornFn_eventuallyEq_high (q := q) (by linarith)).self_of_nhds
    rw [tripleFn_ramp_eq, ramp_eq_neg_one (by linarith), tilt_eq_zero (Or.inr (by linarith)),
      shift_eq_one h.le, h1]
    ring

/-! ### The fields -/

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {e : Strand k} {Φ : ℂ → ℂ}

/-- The field of given turns along the family. -/
def tubeFieldAt (Φ : ℂ → ℂ) (p q r t : ℤ) (y : ℝ × Slice) : ℂ × ℂ :=
  sheetField (laneField Φ) (fun x => tubeFamily (y.1, x)) (tripleAngle Φ p q r t) y.2

/-- Along the family it keeps its angle. -/
theorem hasAngle_tubeFieldAt (hΦ : ∀ z, (fderiv ℝ Φ z).det ≠ 0) (p q r t : ℤ) (s : ℝ) :
    HasAngle (fun x => tubeFamily (s, x)) (fun x => tubeFieldAt Φ p q r t (s, x))
      (tripleAngle Φ p q r t) := by
  have hT := isTriple_tubeForm.hasAngle_tripleField hΦ p q r t
  refine ⟨(contDiff_tripleAngle Φ p q r t).continuous.continuousOn, fun x hx => ?_⟩
  have hcont := (continuous_fst (X := ℂ) (Y := ℝ)).norm.pow 2
  by_cases hu : ‖x.1‖ ^ 2 < 101 / 100 ∨ 224 / 100 < ‖x.1‖ ^ 2
  · have he : (fun y => tubeFamily (s, y)) =ᶠ[𝓝 x] tripleFn tubeForm := by
      rcases hu with hu | hu
      · exact eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show ‖x.1‖ ^ 2 < 21 / 20 by linarith))) fun y hy => tubeFamily_edge s (Or.inl hy)
      · exact eventually_of_mem (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show 223 / 100 < ‖x.1‖ ^ 2 by linarith))) fun y hy => tubeFamily_edge s (Or.inr hy)
    have hg : LevelSheet.gradient (fun y => tubeFamily (s, y)) x =
        LevelSheet.gradient (tripleFn tubeForm) x := by
      simp only [LevelSheet.gradient, he.fderiv_eq]
    have hN : tubeFieldAt Φ p q r t (s, x) = tripleField Φ tubeForm p q r t x := by
      simp only [tubeFieldAt, tripleField, sheetField, turnVector, hg, he.fderiv_eq]
    have hc : code (fun y => tubeFamily (s, y)) x = code (tripleFn tubeForm) x := by
      simp only [code, he.fderiv_eq]
    rw [hc, hN]
    exact hT.code_eq x ⟨he.self_of_nhds ▸ hx.1, hx.2⟩
  · rw [not_or, not_lt, not_lt] at hu
    refine ⟨_, fderiv_gradient_pos (fderiv_tubeFamily_ne_zero s hx.1), ?_⟩
    simp only [tubeFieldAt, sheetField, edgeWeight_eq_zero hu.1 hu.2, sub_zero, one_smul, zero_smul,
      add_zero]
    exact code_turnVector _ _ _

theorem abs_le_of_tubeFamily_eq_zero (s : ℝ) {x : Slice} (h : tubeFamily (s, x) = 0) :
    |x.2| ≤ 4 :=
  abs_le_of_tubeLevel_eq_zero rise_mem_Icc rise_mem_Icc rise_mem_Icc
    (fun ha => ((phases s).1 ha).2) h

/-- **The tube form is the born band with the tube**, for fields of equal angles at the edges. -/
theorem isIsotopicRel_bornTube (hΦ : IsPairChart e Φ) (p q r t : ℤ)
    {D D' : Diagram (fun _ : Unit => cable T k) (cable T (addPair k e.1))}
    (hD : IsTurnedTriple T e Φ tubeForm p q r t D) {V : Slice → ℂ × ℂ}
    (hD' : IsPieces T (cutPieces e Φ bornTube V) D') (hV : ContinuousOn V (window bornTube))
    {θ : Slice → ℝ} (hθ : HasAngle bornTube V θ)
    (he : ∀ x ∈ window bornTube, windowFun x = 0 →
      V x = ((0 : ℂ), laneField Φ x.2) ∧ θ x = tripleAngle Φ p q r t x) :
    D.IsIsotopicRel D' := by
  have hcts : Continuous (tubeFieldAt Φ p q r t) :=
    continuousOn_tripleField contDiff_tubeFamily Φ p q r t
  have h1 : (fun x => tubeFamily (1, x)) = bornTube := tubeFamily_one
  have ha1 := hasAngle_tubeFieldAt hΦ.det_ne p q r t 1
  rw [h1] at ha1
  obtain ⟨H, hHc, hHt, hH0, hH1, hHe⟩ := exists_fieldHomotopy isSheet_bornTube
    (hcts.comp (continuous_const.prodMk continuous_id)).continuousOn hV ha1 hθ
    fun x hx hw => ⟨(sheetField_edge hw).trans (he x hx hw).1.symm, (he x hx hw).2.symm⟩
  set σ : ℝ → ℝ := rise 0 (1 / 2) with hσ
  have hσ1 : ∀ s, 1 / 2 ≤ s → σ s = 1 := fun s hs => rise_eq_one (by norm_num) (by linarith)
  set G : ℝ × Slice → ℝ := fun y => tubeFamily (σ y.1, y.2) with hG'
  have hG : ContDiff ℝ ∞ G :=
    contDiff_tubeFamily.comp ((contDiff_rise.comp contDiff_fst).prodMk contDiff_snd)
  have hGw : ∀ s, 1 / 2 ≤ s → (fun x => G (s, x)) = bornTube := fun s hs => by
    simp only [hG', hσ1 s hs]
    exact h1
  let N : ℝ → Slice → ℂ × ℂ := fun s x =>
    if s ≤ 1 / 2 then tubeFieldAt Φ p q r t (σ s, x) else H (2 * s - 1) x
  have hH' : ∀ s, 1 / 2 ≤ s → ∀ x ∈ window bornTube, N s x = H (2 * s - 1) x := fun s hs x hx => by
    rcases eq_or_lt_of_le hs with rfl | h
    · simp only [N, le_refl, if_true]
      rw [hσ1 _ le_rfl, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hH0 x hx]
      rfl
    · simp only [N, if_neg (not_le.2 h)]
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ window (fun x => G (s, x)), windowFun x = 0 →
      N s x = ((0 : ℂ), laneField Φ x.2) := fun s hs x hx hw => by
    rcases le_or_gt s (1 / 2) with h | h
    · simp only [N, if_pos h]
      exact sheetField_edge hw
    · have hx' : x ∈ window bornTube := by rwa [hGw s h.le] at hx
      rw [hH' s h.le x hx', hHe _ x hx' hw]
      exact sheetField_edge hw
  refine isIsotopicRel_of_levelFamily (G := G) (none : Option {c : Strand k // c ≠ e})
    (P := triplePieces e Φ tubeForm (tripleField Φ tubeForm p q r t) 0)
    (P' := cutPieces e Φ bornTube V)
    (isValid_triplePieces hΦ isTriple_tubeForm (isTriple_tubeForm.contDiff_tripleField Φ p q r t)
      (isTriple_tubeForm.hasAngle_tripleField hΦ.det_ne p q r t).isTransverse 0)
    ⟨rfl, rfl, rfl⟩ (fun j hj => ?_) (disjoint_triplePieces hΦ 0) (fun j hj => ?_) hD hD' hG ?_ ?_
    (K := closedBall 0 (3 / 2) ×ˢ Icc (-4) 4)
    ((isCompact_closedBall _ _).prod isCompact_Icc) (fun s _ x hx => ?_)
    (fun s _ x hx => fderiv_tubeFamily_ne_zero (σ s) hx.1) (fun s _ x hx => ?_)
    (N := N) ?_ (fun s hs => ?_) (fun x hx => ?_) (fun x hx => ?_) fun s hs x hx hw => ?_
  · cases j with
    | none => exact absurd rfl hj
    | some c => rfl
  · cases j with
    | none => exact absurd rfl hj
    | some c => exact disjoint_strandPiece hΦ c.2 _
  · simp only [hG', hσ, rise_eq_zero (a := 0) (u := 0) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl]
    exact tubeFamily_zero
  · exact hGw 1 (by norm_num)
  · exact ⟨mem_closedBall_zero_iff.2 (windowFun_nonneg_iff.1 hx.2).2,
      abs_le.1 (abs_le_of_tubeFamily_eq_zero (σ s) hx.1)⟩
  · rcases hx.2.lt_or_eq with h | h
    · exact Or.inl h
    have hcw := (continuous_fst.comp (continuous_snd (X := ℝ) (Y := Slice))).norm.pow 2
    have hz : ∀ᶠ y : ℝ × Slice in 𝓝 (s, x), ∀ s', G (s', y.2) = tripleFn tubeForm y.2 := by
      rcases norm_sq_eq_of_windowFun_eq_zero h.symm with e1 | e1
      · filter_upwards [hcw.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show ‖x.1‖ ^ 2 < 21 / 20 by rw [e1]; norm_num))] with y hy s'
        exact tubeFamily_edge (σ s') (Or.inl hy)
      · filter_upwards [hcw.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (223 / 100 : ℝ) < ‖x.1‖ ^ 2 by rw [e1]; norm_num))] with y hy s'
        exact tubeFamily_edge (σ s') (Or.inr hy)
    refine Or.inr ?_
    filter_upwards [hz] with y hy
    have hd : HasDerivAt (fun u => G (u, y.2)) (fderiv ℝ G y (1, 0)) y.1 :=
      ((hG.differentiable (by simp) y).hasFDerivAt).comp_hasDerivAt_of_eq y.1
        ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)) rfl
    exact hd.unique ((hasDerivAt_const y.1 (tripleFn tubeForm y.2)).congr_of_eventuallyEq
      (Eventually.of_forall hy))
  · set S := {y : ℝ × Slice | y.1 ∈ Icc (0 : ℝ) 1 ∧ y.2 ∈ window (fun x => G (y.1, x))}
    have hS : IsClosed S := (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq hG.continuous continuous_const).inter
        (isClosed_le continuous_const (contDiff_windowFun.continuous.comp continuous_snd)))
    have hsplit : S = S ∩ {y | y.1 ≤ 1 / 2} ∪ S ∩ {y | 1 / 2 ≤ y.1} := by
      rw [← inter_union_distrib_left]
      refine (inter_eq_left.2 fun y _ => ?_).symm
      exact le_total y.1 (1 / 2)
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hS.inter (isClosed_le continuous_fst continuous_const))
      (hS.inter (isClosed_le continuous_const continuous_fst))
    · refine ((hcts.comp ((contDiff_rise (a := 0) (w := 1 / 2)).continuous.comp
        continuous_fst |>.prodMk continuous_snd)).continuousOn).congr fun y hy => ?_
      exact if_pos hy.2
    · have hm : MapsTo (fun y : ℝ × Slice => (2 * y.1 - 1, y.2)) (S ∩ {y | 1 / 2 ≤ y.1})
          (Icc 0 1 ×ˢ window bornTube) := by
        rintro ⟨s, x⟩ ⟨⟨⟨h0, h1'⟩, hx⟩, h2⟩
        change (1 / 2 : ℝ) ≤ s at h2
        refine ⟨⟨?_, ?_⟩, by rwa [hGw s h2] at hx⟩ <;> simp only <;> linarith
      refine (hHc.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_snd).continuousOn hm).congr fun y hy => ?_
      exact hH' y.1 hy.2 y.2 (hm hy).2
  · rw [isTransverse_iff]
    intro x hx
    rcases le_or_gt s (1 / 2) with h | h
    · simp only [N, if_pos h]
      exact isTransverse_iff.1 (hasAngle_tubeFieldAt hΦ.det_ne p q r t (σ s)).isTransverse x hx
    · rw [hGw s h.le] at hx ⊢
      rw [hH' s h.le x hx]
      exact isTransverse_iff.1 (hHt (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩) x hx
  · simp only [N, hσ, rise_eq_zero (a := 0) (u := 0) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl,
      show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, tubeFieldAt, tubeFamily_zero]
    rfl
  · rw [hH' 1 (by norm_num) x hx, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact hH1 x hx
  · have hx0 : x ∈ window (fun x => G (0, x)) := by
      refine ⟨?_, hx.2⟩
      have hu : ‖x.1‖ ^ 2 < 21 / 20 ∨ 223 / 100 < ‖x.1‖ ^ 2 :=
        (norm_sq_eq_of_windowFun_eq_zero hw).imp (fun h => by rw [h]; norm_num)
          fun h => by rw [h]; norm_num
      show tubeFamily (σ 0, x) = 0
      rw [tubeFamily_edge _ hu, ← tubeFamily_edge (σ s) hu]
      exact hx.1
    rw [hedge s hs x hx hw, hedge 0 ⟨le_rfl, zero_le_one⟩ x hx0 hw]

/-- **The tube form with matching turns has the value of the born band with the tube.** -/
theorem tubeStep {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) : TubeStep A T := by
  intro k a Φ hΦ ε hε
  obtain ⟨κ, h⟩ := exists_cutAngle_bornTube hΦ hε
  refine ⟨κ, fun p q r => ?_⟩
  obtain ⟨θ, hθ, ϑ, hϑ, hedge⟩ := h p q r
  refine ⟨θ, hθ, fun D D' hD hD' d v => ?_⟩
  refine (cabledValue_eq_of_isIsotopicRel (isIsotopicRel_bornTube hΦ p q r (r - κ) hD hD'
    (contDiff_cutField hΦ ε θ p q).continuous.continuousOn hϑ
    fun x hx hw => ⟨?_, hedge x hx hw⟩) _ _).symm
  have h0 : tripleFn tubeForm x = 0 := by
    rw [← tubeFamily_edge 1 ((norm_sq_eq_of_windowFun_eq_zero hw).imp
      (fun e => by rw [e]; norm_num) fun e => by rw [e]; norm_num),
      congrFun tubeFamily_one x]
    exact hx.1
  have hlanes : x.2 = -1 ∨ x.2 = 0 ∨ x.2 = 1 := by
    rcases norm_sq_eq_of_windowFun_eq_zero hw with e | e
    · exact (isTriple_tubeForm.low_zero (by rw [e]; norm_num)).1.1 h0
    · exact Or.inl ((isTriple_tubeForm.high_zero (by rw [e]; norm_num)).1.1 h0)
  rw [cutField_eq_laneVec hΦ hw hlanes, laneField_apply Φ hlanes]

end Lasagna.TwistModel

end
