/-
The angle of the field of the cut.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Field
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Retract
import Canon.Lemmas.Lasagna.TwoHandle.Twist.NearAngle
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TurnAngle

/-!
# The angle of the field of the cut

The codes of the field lean to an explicit continuous reference: on the strand the angle of its
vector, along the neck the angle of the model measured from the side of the strand and turned by
`ε`, along the band a continuous angle of the parallel vector.  So the field has an angle, and on
the edges it is the angle of the lanes with the given turns; at the two lanes of the band the
angles differ by a fixed number of turns from one angle.

## Main definitions and results

* `Lasagna.TwistModel.cutRef`, `Lasagna.TwistModel.cutAngle`: the reference and the angle.
* `Lasagna.TwistModel.hasAngle_cutField`: the field has this angle.
* `Lasagna.TwistModel.exists_hasAngle_cutField_fingerTube`: the finger.
* `Lasagna.TwistModel.exists_cutAngle_bornTube`: the born band.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {a : Strand k} {Φ : ℂ → ℂ} {ε : ℝ}
  {θ : Bool → ℝ} {β : ℝ → ℝ} {p q : ℤ}

/-! ### Angles at a lane -/

/-- At a lane the near angle is the angle of the lane. -/
theorem nearAngle_stretch {g : ℝ} (hg : 0 < g) {v : ℂ} (hv : v ≠ 0) :
    nearAngle ⟨g * v.re, v.im⟩ (laneAngle 1 v) = laneAngle g v := by
  obtain ⟨c, hc, hce⟩ := exists_eq_smul_angleDir one_ne_zero hv 0
  rw [one_mul, Int.cast_zero, mul_zero, add_zero] at hce
  have hl : Leans ⟨g * v.re, v.im⟩ (laneAngle 1 v) := leans_stretch (c := v) hg hc hce
  obtain ⟨r, hr, hre⟩ := exists_eq_smul_nearAngle hl
  obtain ⟨c', hc', hce'⟩ := exists_eq_smul_angleDir hg.ne' hv 0
  rw [Int.cast_zero, mul_zero, add_zero] at hce'
  obtain ⟨n, hn⟩ := exists_eq_add_of_smul_angleDir hr hc' (hre.symm.trans hce')
  set z : ℂ := ⟨g * v.re * Real.sin (laneAngle 1 v) + v.im * Real.cos (laneAngle 1 v),
    g * v.re * Real.cos (laneAngle 1 v) - v.im * Real.sin (laneAngle 1 v)⟩
  have hnear : nearAngle ⟨g * v.re, v.im⟩ (laneAngle 1 v) = laneAngle 1 v + z.arg := rfl
  have hz := abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff (z := z)).2 (Or.inl hl))
  have hb : ∀ g' : ℝ, 0 < g' → (0 ≤ v.re → 0 ≤ laneAngle g' v) ∧
      (v.re < 0 → laneAngle g' v < 0) ∧ laneAngle g' v ∈ Ioc (-Real.pi) Real.pi := fun g' hg' =>
    ⟨fun h => Complex.arg_nonneg_iff.2 (mul_nonneg hg'.le h),
      fun h => Complex.arg_neg_iff.2 (mul_neg_of_pos_of_neg hg' h), Complex.arg_mem_Ioc _⟩
  obtain ⟨a1, b1, c1, d1⟩ := hb 1 one_pos
  obtain ⟨a2, b2, c2, d2⟩ := hb g hg
  have hpi := Real.pi_pos
  obtain rfl : n = 0 := by
    by_contra hne
    rcases le_or_gt 0 v.re with h | h <;> rcases lt_or_gt_of_ne hne with hlt | hlt
    all_goals
      first
      | have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      | have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    all_goals
      first
      | (have := a1 h; have := a2 h; nlinarith)
      | (have := b1 h; have := b2 h; nlinarith)
  rw [hn, Int.cast_zero, mul_zero, add_zero]

/-- The vector of a lane in terms of its angle and length. -/
theorem norm_smul_angleDir_laneAngle {v : ℂ} (hv : v ≠ 0) (j : ℤ) :
    ‖v‖ • angleDir (laneAngle 1 v + 2 * Real.pi * j) = v := by
  obtain ⟨c, hc, hce⟩ := exists_eq_smul_angleDir one_ne_zero hv j
  rw [one_mul] at hce
  set φ := laneAngle 1 v + 2 * Real.pi * j
  have hv' : v = c • angleDir φ := hce
  have hd : ‖angleDir φ‖ = 1 := by
    rw [angleDir, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.sin_sq_add_cos_sq,
      Real.sqrt_one]
  rw [show ‖v‖ = c by rw [hv', norm_smul, hd, mul_one, Real.norm_of_nonneg hc.le], ← hv']

/-! ### The reference -/

/-- The code of the band, with the slope `6` at its two lanes. -/
def bandCode (Φ : ℂ → ℂ) (x : ℝ) : ℂ :=
  ⟨6 * (2 * x - 1) * (laneVec Φ x).re, (laneVec Φ x).im⟩

/-- A continuous angle of the code of the band. -/
def IsBandAngle (Φ : ℂ → ℂ) (β : ℝ → ℝ) : Prop :=
  Continuous β ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ bandCode Φ x = r • angleDir (β x)

/-- The nearest number of `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The angle of the vector of the strand. -/
def strandTurn (Φ : ℂ → ℂ) (p q : ℤ) (w : ℂ) : ℝ :=
  (1 - rise (1 / 4) (1 / 4) (bump w)) * (laneAngle 1 (laneVec Φ (-1)) + 2 * Real.pi *
    (fall (3 / 2) (1 / 4) (‖w‖ ^ 2) * q + (1 - fall (3 / 2) (1 / 4) (‖w‖ ^ 2)) * p))

/-- The reference to which the codes of the field lean. -/
def cutRef (Φ : ℂ → ℂ) (ε : ℝ) (θ : Bool → ℝ) (p q : ℤ) (β : ℝ → ℝ) (y : Slice) : ℝ :=
  (1 - rise (-(3 / 4)) (1 / 2) y.2) * strandTurn Φ p q y.1 +
    ε * (θ true - θ false) * clampUnit (1 + y.2) + (β (clampUnit y.2) - β 0)

/-- The angle of the field on the sheet of `G`. -/
def cutAngle (Φ : ℂ → ℂ) (ε : ℝ) (θ : Bool → ℝ) (p q : ℤ) (β : ℝ → ℝ) (G : Slice → ℝ)
    (y : Slice) : ℝ :=
  nearAngle (code G y (cutField Φ ε θ p q y)) (cutRef Φ ε θ p q β y)

theorem exists_isBandAngle (hΦ : IsPairChart a Φ) : ∃ β, IsBandAngle Φ β := by
  have hc : ∀ x, clampUnit x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hI : Continuous (bandCode Φ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).mul
        (Complex.continuous_re.comp (contDiff_laneVec hΦ.contDiff hΦ.det_ne).continuous)).prodMk
          (Complex.continuous_im.comp (contDiff_laneVec hΦ.contDiff hΦ.det_ne).continuous))
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, bandCode Φ x ≠ 0 := fun x _ h => by
    have him : (laneVec Φ x).im = 0 := congrArg Complex.im h
    have hre : 6 * (2 * x - 1) * (laneVec Φ x).re = 0 := congrArg Complex.re h
    rcases mul_eq_zero.1 hre with e | e
    · exact im_laneVec_half_ne_zero hΦ (by rwa [show (1 / 2 : ℝ) = x by linarith])
    · exact laneVec_ne_zero hΦ.det_ne x (Complex.ext e him)
  obtain ⟨g, hg, hge⟩ := ContinuousLog.hasLogOn_of_isCompact_convex isCompact_Icc
    (convex_Icc (0 : ℝ) 1) (f := fun x => bandCode Φ x / Complex.I)
    (hI.div_const _).continuousOn fun x hx => div_ne_zero (hne x hx) Complex.I_ne_zero
  refine ⟨fun x => -(g (clampUnit x)).im, (Complex.continuous_im.comp (hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) hc)).neg, fun x hx => ?_⟩
  have hx' : clampUnit x = x := by rw [clampUnit, min_eq_right hx.2, max_eq_right hx.1]
  refine ⟨Real.exp (g x).re, Real.exp_pos _, ?_⟩
  have h1 : bandCode Φ x / Complex.I = Complex.exp (g x) := hge x hx
  rw [div_eq_iff Complex.I_ne_zero] at h1
  simp only [hx', h1]
  apply Complex.ext <;>
    simp [angleDir, Complex.exp_re, Complex.exp_im]

/-- The side of the strand is vertical. -/
theorem sideAngle_false (hε : ε = 1 ∨ ε = -1) (hv : HasSideAngles θ (cutVec Φ ε)) :
    Real.sin (θ false) = 0 ∧ Real.cos (θ false) = ε := by
  obtain ⟨c, hc, he⟩ := hv false
  have h1 : 0 = c * Real.sin (θ false) := by
    simpa [cutVec, angleDir] using congrArg Complex.re he
  have h2 : ε = c * Real.cos (θ false) := by
    simpa [cutVec, angleDir] using congrArg Complex.im he
  have hs : Real.sin (θ false) = 0 := (mul_eq_zero.1 h1.symm).resolve_left hc.ne'
  have hsq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hc1 : c = 1 := by
    have := Real.sin_sq_add_cos_sq (θ false)
    rw [hs] at this
    rw [h2] at hsq
    have : c ^ 2 = 1 := by linear_combination hsq - c ^ 2 * this
    nlinarith
  exact ⟨hs, by rw [h2, hc1, one_mul]⟩

/-- The direction measured from the side of the strand and turned by `ε`. -/
theorem angleDir_sub_side (hε : ε = 1 ∨ ε = -1) (hv : HasSideAngles θ (cutVec Φ ε)) (μ : ℝ) :
    angleDir (ε * (μ - θ false)) = ⟨Real.sin μ, ε * Real.cos μ⟩ := by
  obtain ⟨hs, hc⟩ := sideAngle_false hε hv
  rcases hε with rfl | rfl <;> apply Complex.ext <;>
    simp [angleDir, Real.sin_sub, Real.cos_sub, hs, hc]

/-- At the lane `0` the turned angle of the side is that of the band. -/
theorem exists_sideAngle_true (hε : ε = 1 ∨ ε = -1) (hv : HasSideAngles θ (cutVec Φ ε))
    (hβ : IsBandAngle Φ β) : ∃ n : ℤ, ε * (θ true - θ false) = β 0 + 2 * Real.pi * n := by
  obtain ⟨c, hc, he⟩ := hv true
  obtain ⟨r, hr, hre⟩ := hβ.2 0 ⟨le_rfl, zero_le_one⟩
  refine exists_eq_add_of_smul_angleDir hc hr ?_
  rw [← hre, angleDir_sub_side hε hv]
  have h1 : -6 * (laneVec Φ 0).re = c * Real.sin (θ true) := by
    have := congrArg Complex.re he
    simp [cutVec, angleDir] at this
    linarith
  have h2 : ε * (laneVec Φ 0).im = c * Real.cos (θ true) := by
    simpa [cutVec, angleDir] using congrArg Complex.im he
  apply Complex.ext
  · simp [bandCode, ← h1]
  · simp only [bandCode, Complex.real_smul, Complex.im_ofReal_mul]
    rcases hε with rfl | rfl <;> linarith

theorem cutRef_neg_one {y : Slice} (h : y.2 = -1) :
    cutRef Φ ε θ p q β y = strandTurn Φ p q y.1 := by
  rw [cutRef, h, rise_eq_zero (by norm_num) (by norm_num), clampUnit, clampUnit]
  norm_num

theorem cutRef_band {y : Slice} (h : y.2 ∈ Icc (0 : ℝ) 1) :
    cutRef Φ ε θ p q β y = ε * (θ true - θ false) + (β y.2 - β 0) := by
  rw [cutRef, rise_eq_one (by norm_num) (by linarith [h.1]),
    show clampUnit (1 + y.2) = 1 by
      rw [clampUnit, min_eq_left (by linarith [h.1]), max_eq_right zero_le_one],
    show clampUnit y.2 = y.2 by rw [clampUnit, min_eq_right h.2, max_eq_right h.1]]
  ring

theorem cutRef_neck {y : Slice} (h : y.2 ∈ Icc (-1 : ℝ) 0) (hb : 1 / 2 ≤ bump y.1) :
    cutRef Φ ε θ p q β y = ε * ((1 + y.2) * θ true - y.2 * θ false - θ false) := by
  rw [cutRef, strandTurn, rise_eq_one (by norm_num : (0 : ℝ) < 1 / 4)
      (show (1 / 4 : ℝ) + 1 / 4 ≤ bump y.1 by linarith),
    show clampUnit (1 + y.2) = 1 + y.2 by
      rw [clampUnit, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])],
    show clampUnit y.2 = 0 by
      rw [clampUnit, min_eq_right (by linarith [h.2]), max_eq_left h.2]]
  ring

theorem continuous_cutRef (hβ : IsBandAngle Φ β) : Continuous (cutRef Φ ε θ p q β) := by
  have hw : Continuous fun y : Slice => bump y.1 :=
    contDiff_bump.continuous.comp continuous_fst
  have hf : Continuous fun y : Slice => fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) :=
    contDiff_fall.continuous.comp (continuous_fst.norm.pow 2)
  have hcl : ∀ {f : Slice → ℝ}, Continuous f → Continuous fun y => clampUnit (f y) := fun hf =>
    continuous_const.max (continuous_const.min hf)
  exact (((continuous_const.sub (contDiff_rise.continuous.comp continuous_snd)).mul
    ((continuous_const.sub (contDiff_rise.continuous.comp hw)).mul (continuous_const.add
      (continuous_const.mul ((hf.mul continuous_const).add
        ((continuous_const.sub hf).mul continuous_const)))))).add
    (continuous_const.mul (hcl (continuous_const.add continuous_snd)))).add
      ((hβ.1.comp (hcl continuous_snd)).sub continuous_const)

/-! ### The field leans to the reference -/

/-- **The field of the cut has an angle.** -/
theorem hasAngle_cutField {B : Slice → ℝ} (hB : IsCutBase B)
    (hG : IsSheet (sheetOver B tubeProfile 1)) (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1)
    (hv : HasSideAngles θ (cutVec Φ ε)) (hβ : IsBandAngle Φ β) (p q : ℤ) :
    HasAngle (sheetOver B tubeProfile 1) (cutField Φ ε θ p q)
      (cutAngle Φ ε θ p q β (sheetOver B tubeProfile 1)) := by
  refine hasAngle_nearAngle hG.contDiff (contDiff_cutField hΦ ε θ p q).continuous.continuousOn
    (continuous_cutRef hβ).continuousOn fun y hy => ?_
  by_cases hout : 3 / 4 < bump y.1 → 7 / 10 < y.2
  · obtain ⟨hcase, -, -⟩ := hB.zero_cases hy.1 hout
    rw [cutField_eq_base hB hε hy.1 hout, cutBaseField]
    rcases hcase with ⟨hx, hd⟩ | ⟨hx, hz, hs⟩
    · rw [cutRef_neg_one hx, hx, rise_eq_zero (by norm_num) (by norm_num), sub_zero, one_smul,
        zero_smul, add_zero, code_vertical]
      obtain ⟨t0, t1⟩ := rise_mem_Icc (a := 1 / 4) (w := 1 / 4) (u := bump y.1)
      have hV := norm_pos_iff.2 (laneVec_ne_zero hΦ.det_ne (-1))
      refine leans_stretch (c := strandVec Φ p q y.1) hd ?_ rfl
      rcases eq_or_lt_of_le t0 with e | e
      · rw [← e, sub_zero, one_mul, add_zero]
        exact hV
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t1) hV.le) e
    · rw [cutRef_band hx, rise_eq_one (by norm_num) (by linarith [hx.1]), sub_self, zero_smul,
        one_smul, zero_add, code_vertical]
      obtain ⟨n, hn⟩ := exists_sideAngle_true hε hv hβ
      obtain ⟨r, hr, hre⟩ := hβ.2 y.2 hx
      rw [hn, show β 0 + 2 * Real.pi * n + (β y.2 - β 0) = β y.2 + n * (2 * Real.pi) by ring]
      set g := fderiv ℝ (sheetOver B tubeProfile 1) y ((0 : ℂ), (1 : ℝ))
      set V := laneVec Φ y.2
      have h1 : 6 * (2 * y.2 - 1) * V.re = r * Real.sin (β y.2) := by
        simpa [bandCode, angleDir] using congrArg Complex.re hre
      have h2 : V.im = r * Real.cos (β y.2) := by
        simpa [bandCode, angleDir] using congrArg Complex.im hre
      have key : 0 < 6 * (g * (2 * y.2 - 1)) * V.re ^ 2 + V.im ^ 2 := by
        rcases eq_or_ne V.im 0 with him | him
        · have hre0 : V.re ≠ 0 := fun e => laneVec_ne_zero hΦ.det_ne y.2 (Complex.ext e him)
          have hne : g * (2 * y.2 - 1) ≠ 0 := fun e => by
            rcases mul_eq_zero.1 e with e | e
            · exact im_laneVec_half_ne_zero hΦ (by rw [← hz e]; exact him)
            · exact im_laneVec_half_ne_zero hΦ
                (by rw [show (1 / 2 : ℝ) = y.2 by linarith]; exact him)
          have := mul_pos (lt_of_le_of_ne hs hne.symm) (pow_two_pos_of_ne_zero hre0)
          rw [him]
          nlinarith
        · nlinarith [mul_nonneg hs (sq_nonneg V.re), pow_two_pos_of_ne_zero him]
      simp only [Leans, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
      refine pos_of_mul_pos_right ?_ hr.le
      calc (0 : ℝ) < 6 * (g * (2 * y.2 - 1)) * V.re ^ 2 + V.im ^ 2 := key
        _ = _ := by linear_combination (g * V.re) * h1 + V.im * h2
  · rw [Classical.not_imp, not_lt] at hout
    obtain ⟨hb, hx7⟩ := hout
    have h0 := hy.1
    rw [sheetOver_of_ge hb.le, one_mul] at h0
    have hR := (mul_eq_zero.1 h0).resolve_left (by linarith)
    have habs : |3 * y.2 + 3 / 2| ≤ 3 / 2 := by
      by_contra hc
      rw [not_le] at hc
      have := isNeckProfile_tubeProfile.one_lt hc
      linarith [(neckBump_mem_Icc y.1).1]
    obtain ⟨x0, x1⟩ := abs_le.1 habs
    have hxI : y.2 ∈ Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, he⟩ := code_cutField_tube (p := p) (n := q) hG hv hy.1 hb hx7
    have hA : modelAngle θ (neckCoord y.1, 3 / 4 * (y.2 + 1 / 2)) =
        (1 + y.2) * θ true - y.2 * θ false := by
      simp only [modelAngle]
      ring
    rw [he, hA, cutRef_neck hxI (by linarith)]
    set μ := (1 + y.2) * θ true - y.2 * θ false
    refine Eq.mp (congrArg (fun z => Leans z _) ?_)
      (leans_stretch (c := c • angleDir (ε * (μ - θ false))) (show 0 < 1 - y.2 by linarith) hc rfl)
    rw [angleDir_sub_side hε hv]
    apply Complex.ext <;> simp
    ring

/-! ### The edges -/

/-- On the edges the turning and parallel field is the lane vector. -/
theorem cutBaseField_eq_laneVec (hΦ : IsPairChart a Φ) {y : Slice} (hw : windowFun y = 0)
    (hx : y.2 = -1 ∨ y.2 = 0 ∨ y.2 = 1) :
    cutBaseField Φ p q y = ((0 : ℂ), laneVec Φ y.2) := by
  have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hw)
  rw [cutBaseField]
  rcases hx with h | h
  · rw [h, rise_eq_zero (by norm_num) (by norm_num), sub_zero, one_smul, zero_smul, add_zero,
      strandVec, hb, rise_eq_zero (by norm_num) (by norm_num)]
    simp only [sub_zero, one_mul, add_zero]
    refine Prod.ext rfl ?_
    rcases norm_sq_eq_of_windowFun_eq_zero hw with e | e
    · rw [e, fall_eq_one (by norm_num) (by norm_num), one_mul, sub_self, zero_mul, add_zero]
      exact norm_smul_angleDir_laneAngle (laneVec_ne_zero hΦ.det_ne _) q
    · rw [e, fall_eq_zero (by norm_num) (by norm_num), zero_mul, sub_zero, one_mul, zero_add]
      exact norm_smul_angleDir_laneAngle (laneVec_ne_zero hΦ.det_ne _) p
  · rw [rise_eq_one (by norm_num) (by rcases h with h | h <;> rw [h] <;> norm_num), sub_self,
      zero_smul, one_smul, zero_add]

/-- On the edges the field is the lane vector. -/
theorem cutField_eq_laneVec (hΦ : IsPairChart a Φ) {y : Slice} (hw : windowFun y = 0)
    (hx : y.2 = -1 ∨ y.2 = 0 ∨ y.2 = 1) :
    cutField Φ ε θ p q y = ((0 : ℂ), laneVec Φ y.2) := by
  have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hw)
  rw [cutField, cutWeight_eq_zero (by rw [hb]; norm_num), zero_mul, sub_zero, one_smul, zero_smul,
    add_zero, cutBaseField_eq_laneVec hΦ hw hx]

/-- The angle at an edge is near the reference of a vector of known slope. -/
theorem cutAngle_edge (hΦ : IsPairChart a Φ) {G : Slice → ℝ} {f : ℝ → ℝ} {g : ℝ} {y : Slice}
    (hw : windowFun y = 0) (hx : y.2 = -1 ∨ y.2 = 0 ∨ y.2 = 1)
    (hG : G =ᶠ[𝓝 y] fun z => f z.2) (hf : HasDerivAt f g y.2) :
    cutAngle Φ ε θ p q β G y =
      nearAngle ⟨g * (laneVec Φ y.2).re, (laneVec Φ y.2).im⟩ (cutRef Φ ε θ p q β y) := by
  rw [cutAngle, cutField_eq_laneVec hΦ hw hx, code_vertical, fderiv_of_eventuallyEq_snd hG hf, mul_one]

/-- The angle of the strand at an edge. -/
theorem cutAngle_edge_neg_one (hΦ : IsPairChart a Φ) {G : Slice → ℝ} {f : ℝ → ℝ} {g : ℝ}
    {y : Slice} (hw : windowFun y = 0) (hx : y.2 = -1) (hG : G =ᶠ[𝓝 y] fun z => f z.2)
    (hf : HasDerivAt f g y.2) (hg : 0 < g) :
    cutAngle Φ ε θ p q β G y = laneAngle g (laneVec Φ (-1)) +
      2 * Real.pi * (fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) * q +
        (1 - fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2)) * p) := by
  have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hw)
  rw [cutAngle_edge hΦ hw (Or.inl hx) hG hf, cutRef_neg_one hx, hx, strandTurn, hb,
    rise_eq_zero (by norm_num) (by norm_num), sub_zero, one_mul,
    ← nearAngle_stretch hg (laneVec_ne_zero hΦ.det_ne _)]
  rcases norm_sq_eq_of_windowFun_eq_zero hw with e | e
  · rw [e, fall_eq_one (by norm_num) (by norm_num), one_mul, sub_self, zero_mul, add_zero]
    exact nearAngle_add_int_mul _ _ q
  · rw [e, fall_eq_zero (by norm_num) (by norm_num), zero_mul, sub_zero, one_mul, zero_add]
    exact nearAngle_add_int_mul _ _ p

/-- **The angle on the finger.** -/
theorem exists_hasAngle_cutField_fingerTube (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1)
    (hv : HasSideAngles θ (cutVec Φ ε)) (p q : ℤ) :
    ∃ ϑ : Slice → ℝ, HasAngle fingerTube (cutField Φ ε θ p q) ϑ ∧
      ∀ y ∈ window fingerTube, windowFun y = 0 → ϑ y = fingerAngle Φ p q y := by
  obtain ⟨β, hβ⟩ := exists_isBandAngle hΦ
  refine ⟨cutAngle Φ ε θ p q β fingerTube, hasAngle_cutField isCutBase_fingerFn isSheet_fingerTube hΦ hε hv hβ p q,
    fun y hy hw => ?_⟩
  have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hw)
  have he : fingerTube =ᶠ[𝓝 y] fun z => (z.2 + 1) * (z.2 * (z.2 - 1) + 1) :=
    (sheetOver_eventuallyEq hb _ _ _).trans
      (fingerFn_eventuallyEq_edge (by rw [hb]; norm_num))
  have hx : y.2 = -1 := by
    have h0 := he.self_of_nhds.symm.trans hy.1
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h0).resolve_right (by nlinarith [sq_nonneg (y.2 - 1 / 2)]))
  refine cutAngle_edge_neg_one hΦ hw hx he ((((hasDerivAt_id y.2).add_const 1).mul
    (((hasDerivAt_id y.2).mul ((hasDerivAt_id y.2).sub_const 1)).add_const 1)).congr_deriv ?_)
    three_pos
  simp [hx]
  norm_num

/-- **The angle on the born band.** -/
theorem exists_cutAngle_bornTube (hΦ : IsPairChart a Φ) (hε : ε = 1 ∨ ε = -1) :
    ∃ κ : ℤ, ∀ p q r : ℤ, ∃ θ : Bool → ℝ, HasSideAngles θ (cutVec Φ ε) ∧
      ∃ ϑ : Slice → ℝ, HasAngle bornTube (cutField Φ ε θ p q) ϑ ∧
        ∀ y ∈ window bornTube, windowFun y = 0 → ϑ y = tripleAngle Φ p q r (r - κ) y := by
  obtain ⟨β, hβ⟩ := exists_isBandAngle hΦ
  have hV := fun x => laneVec_ne_zero hΦ.det_ne x
  -- the angles of the two lanes of the band
  have hlane : ∀ x ∈ Icc (0 : ℝ) 1, ∀ g : ℝ, g ≠ 0 → 0 < g * (2 * x - 1) →
      ∃ j : ℤ, nearAngle ⟨g * (laneVec Φ x).re, (laneVec Φ x).im⟩ (β x) =
        laneAngle g (laneVec Φ x) + 2 * Real.pi * j := fun x hx g hg hpos => by
    obtain ⟨r, hr, hre⟩ := hβ.2 x hx
    have h1 : 6 * (2 * x - 1) * (laneVec Φ x).re = r * Real.sin (β x) := by
      simpa [bandCode, angleDir] using congrArg Complex.re hre
    have h2 : (laneVec Φ x).im = r * Real.cos (β x) := by
      simpa [bandCode, angleDir] using congrArg Complex.im hre
    have hl : Leans ⟨g * (laneVec Φ x).re, (laneVec Φ x).im⟩ (β x) := by
      refine pos_of_mul_pos_right ?_ hr.le
      calc (0 : ℝ) < 6 * (g * (2 * x - 1)) * (laneVec Φ x).re ^ 2 + (laneVec Φ x).im ^ 2 := by
            rcases eq_or_ne (laneVec Φ x).im 0 with him | him
            · have hre0 : (laneVec Φ x).re ≠ 0 := fun e => hV x (Complex.ext e him)
              have := mul_pos hpos (pow_two_pos_of_ne_zero hre0)
              rw [him]
              nlinarith
            · nlinarith [mul_nonneg hpos.le (sq_nonneg (laneVec Φ x).re),
                pow_two_pos_of_ne_zero him]
        _ = _ := by linear_combination (g * (laneVec Φ x).re) * h1 + (laneVec Φ x).im * h2
    obtain ⟨r', hr', hre'⟩ := exists_eq_smul_nearAngle hl
    obtain ⟨c, hc, hce⟩ := exists_eq_smul_angleDir hg (hV x) 0
    rw [Int.cast_zero, mul_zero, add_zero] at hce
    exact exists_eq_add_of_smul_angleDir hr' hc (hre'.symm.trans hce)
  obtain ⟨j₀, hj₀⟩ := hlane 0 ⟨le_rfl, zero_le_one⟩ (-1) (by norm_num) (by norm_num)
  obtain ⟨j₁, hj₁⟩ := hlane 1 ⟨zero_le_one, le_rfl⟩ 2 (by norm_num) (by norm_num)
  refine ⟨j₀ - j₁, fun p q r => ?_⟩
  set τ := β 0 + 2 * Real.pi * (r - j₀ : ℤ) with hτ
  set θ₀ : Bool → ℝ := fun b =>
    if b then (1 - ε) / 2 * Real.pi + ε * τ else (1 - ε) / 2 * Real.pi
  have hv : HasSideAngles θ₀ (cutVec Φ ε) := by
    intro b
    cases b
    · refine ⟨1, one_pos, ?_⟩
      rcases hε with rfl | rfl <;> apply Complex.ext <;> norm_num [cutVec, angleDir, θ₀]
    · obtain ⟨c, hc, hce⟩ := hβ.2 0 ⟨le_rfl, zero_le_one⟩
      have h1 : -(6 * (laneVec Φ 0).re) = c * Real.sin (β 0) := by
        simpa [bandCode, angleDir] using congrArg Complex.re hce
      have h2 : (laneVec Φ 0).im = c * Real.cos (β 0) := by
        simpa [bandCode, angleDir] using congrArg Complex.im hce
      refine ⟨c, hc, ?_⟩
      have hτ' : τ = β 0 + (r - j₀ : ℤ) * (2 * Real.pi) := by rw [hτ]; ring
      rcases hε with rfl | rfl
      · apply Complex.ext <;> norm_num [cutVec, angleDir, θ₀]
        · rw [hτ', Real.sin_add_int_mul_two_pi]; linarith
        · rw [hτ', Real.cos_add_int_mul_two_pi]; exact h2
      · apply Complex.ext <;> norm_num [cutVec, angleDir, θ₀, ← sub_eq_add_neg]
        · rw [hτ', Real.sin_add_int_mul_two_pi]; linarith
        · rw [hτ', Real.cos_add_int_mul_two_pi]; exact h2
  have hside : ε * (θ₀ true - θ₀ false) = τ := by
    rcases hε with rfl | rfl <;> simp [θ₀]
  refine ⟨θ₀, hv, cutAngle Φ ε θ₀ p q β bornTube,
    hasAngle_cutField isCutBase_bornFn isSheet_bornTube hΦ hε hv hβ p q,
    fun y hy hw => ?_⟩
  have hb := bump_eq_zero_of_edge (norm_sq_eq_of_windowFun_eq_zero hw)
  obtain ⟨hm, h0, h1⟩ := threePoint_values (laneAngle 2 (laneVec Φ (-1)) + 2 * Real.pi * q)
    (laneAngle (-1) (laneVec Φ 0) + 2 * Real.pi * r)
    (laneAngle 2 (laneVec Φ 1) + 2 * Real.pi * ((r - (j₀ - j₁) : ℤ) : ℝ))
  rcases norm_sq_eq_of_windowFun_eq_zero hw with hu | hu
  · have he : bornTube =ᶠ[𝓝 y] fun z => z.2 ^ 3 - z.2 :=
      (sheetOver_eventuallyEq hb _ _ _).trans (bornFn_eventuallyEq_low (by rw [hu]; norm_num))
    have hd : HasDerivAt (fun x : ℝ => x ^ 3 - x) (3 * y.2 ^ 2 - 1) y.2 :=
      ((hasDerivAt_pow 3 y.2).sub (hasDerivAt_id y.2)).congr_deriv (by norm_num)
    have hf : fall (3 / 2) (1 / 4) (‖y.1‖ ^ 2) = 1 :=
      fall_eq_one (by norm_num) (by rw [hu]; norm_num)
    have hzero : y.2 = -1 ∨ y.2 = 0 ∨ y.2 = 1 := by
      have h0' : y.2 ^ 3 - y.2 = 0 := he.self_of_nhds.symm.trans hy.1
      rcases mul_eq_zero.1
        (show (y.2 + 1) * (y.2 * (y.2 - 1)) = 0 by linear_combination h0') with e | e
      · exact Or.inl (by linarith)
      · exact Or.inr ((mul_eq_zero.1 e).imp_right fun e => by linarith)
    rw [tripleAngle, hf]
    rcases hzero with e | e | e
    · rw [cutAngle_edge_neg_one hΦ hw e he hd (by rw [e]; norm_num), e, hm, hf,
        show (3 * (-1 : ℝ) ^ 2 - 1) = 2 by norm_num]
      ring
    · rw [cutAngle_edge hΦ hw (Or.inr (Or.inl e)) he hd, cutRef_band (by rw [e]; simp), hside,
        hτ, e, h0, show (3 * (0 : ℝ) ^ 2 - 1) = -1 by norm_num, sub_self, add_zero,
        nearAngle_add_int_mul, hj₀]
      push_cast
      ring
    · rw [cutAngle_edge hΦ hw (Or.inr (Or.inr e)) he hd, cutRef_band (by rw [e]; simp), hside,
        hτ, e, h1, show (3 * (1 : ℝ) ^ 2 - 1) = 2 by norm_num,
        show β 0 + 2 * Real.pi * ((r - j₀ : ℤ) : ℝ) + (β 1 - β 0) =
          β 1 + 2 * Real.pi * ((r - j₀ : ℤ) : ℝ) by ring,
        nearAngle_add_int_mul, hj₁]
      push_cast
      ring
  · have he : bornTube =ᶠ[𝓝 y] fun z => (z.2 + 1) ^ 3 + (z.2 + 1) :=
      (sheetOver_eventuallyEq hb _ _ _).trans (bornFn_eventuallyEq_high (by rw [hu]; norm_num))
    have hx : y.2 = -1 := by
      have h0' : (y.2 + 1) ^ 3 + (y.2 + 1) = 0 := he.self_of_nhds.symm.trans hy.1
      rcases mul_eq_zero.1
        (show (y.2 + 1) * ((y.2 + 1) ^ 2 + 1) = 0 by linear_combination h0') with e | e
      · linarith
      · nlinarith
    have hd : HasDerivAt (fun x : ℝ => (x + 1) ^ 3 + (x + 1)) 1 y.2 :=
      ((((hasDerivAt_id y.2).add_const 1).pow 3).add
        ((hasDerivAt_id y.2).add_const 1)).congr_deriv (by simp [hx])
    rw [cutAngle_edge_neg_one hΦ hw hx he hd one_pos, tripleAngle,
      fall_eq_zero (b := 3 / 2) (w := 1 / 4) (u := ‖y.1‖ ^ 2) (by norm_num)
        (by rw [hu]; norm_num)]
    ring

end Lasagna.TwistModel

end
