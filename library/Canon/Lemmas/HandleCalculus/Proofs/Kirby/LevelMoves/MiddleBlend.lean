/-
The middle loop of an exchange in space, off the circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.ArcLink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes

/-!
# The germ of the middle loop in space

Halfway between the two arcs of an exchange the component passes through the circle, where space
sees the straight line of the coordinates polar in the plane along the circle.  Off the middle the
germ is the tube of the fields of an arc link, turned into those coordinates near the middle.

## Main definitions

* `HandleCalculus.smallArc`: a bend which is as small as wanted.
* `HandleCalculus.middlePos`, `HandleCalculus.middleLine`: the parameter, the coordinates.
* `HandleCalculus.middleWeight`, `HandleCalculus.innerWeight`: where the parts of the germ hold.
* `HandleCalculus.middleTime`, `HandleCalculus.middleLink`, `HandleCalculus.middleTube`: the time,
  the arc link and its tube away from the middle.
* `HandleCalculus.middleBlend`: the germ in space.

## Main results

* `HandleCalculus.contDiffAt_middleBlend`, `HandleCalculus.injective_fderiv_middleBlend`
-/

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology
open Canon (SpatialFramedLink arcBend)
open Canon.Link (frameTube frameMap frameDet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An arc which leaves the axis only over `|y| < κ`. -/
def smallArc (κ y : ℝ) : ℂ := ⟨κ * arcBend (y / κ), y⟩

theorem smallArc_of_le {κ y : ℝ} (hκ : 0 < κ) (h : κ ≤ |y|) : smallArc κ y = y * Complex.I := by
  rw [smallArc, Canon.arcBend_eq_zero]
  · apply Complex.ext <;> simp
  · rwa [abs_div, abs_of_pos hκ, one_le_div hκ]

theorem isArc_smallArc {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) : IsArc (smallArc κ) := by
  have e : smallArc κ = fun y : ℝ => ((κ * arcBend (y / κ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [smallArc]
  have hc : ContDiff ℝ ∞ (smallArc κ) := by
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Canon.contDiff_arcBend.comp (contDiff_id.div_const κ)))).add
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine ⟨hc, fun y hy => smallArc_of_le hκ (by linarith), fun y => ?_, rfl, ?_, fun y hy => ?_⟩
  · have h : HasDerivAt (Complex.imCLM ∘ smallArc κ) (deriv (smallArc κ) y).im y :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hc.differentiable (by simp) y).hasDerivAt
    rw [h.unique (hasDerivAt_id y)]
    exact one_pos
  · simp [smallArc, Canon.arcBend_zero, hκ.ne']
  · rcases le_or_gt κ |y| with h | h
    · rw [smallArc_of_le hκ h]
      simpa using hy
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [smallArc, abs_mul, abs_of_pos hκ, abs_of_nonneg (Canon.arcBend_nonneg _)]
      nlinarith [Canon.arcBend_le_one (y / κ)]

/-- The parameter of the middle loop, cut off periodically. -/
def middlePos (s : ℝ) : ℝ := Cerf.periodize (fun q => q.1 * Cerf.bump q.1) (s, 0)

/-- Where the germ is read in the coordinates polar along the circle. -/
def middleWeight (s : ℝ) : ℝ := Cerf.periodize (fun q => Cerf.bump (q.1 * (10 / 3))) (s, 0)

/-- Where the germ is taken in the new tube. -/
def innerWeight (s : ℝ) : ℝ := Cerf.periodize (fun q => Cerf.bump (q.1 * 6)) (s, 0)

private theorem contDiff_periodize_fst {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ t, 3 / 2 ≤ |t| → f t = 0) :
    ContDiff ℝ ∞ fun s => Cerf.periodize (fun q : ℝ × ℂ => f q.1) (s, 0) :=
  (Cerf.contDiff_periodize (hf.comp contDiff_fst) (show (3 / 2 : ℝ) < π by linarith [pi_gt_three])
    fun t _ ht => h t ht).comp (contDiff_id.prodMk contDiff_const)

theorem contDiff_middlePos : ContDiff ℝ ∞ middlePos :=
  contDiff_periodize_fst (contDiff_id.mul Cerf.contDiff_bump) fun t ht => by
    rw [Cerf.bump_eq_zero ht, mul_zero]

theorem contDiff_middleWeight : ContDiff ℝ ∞ middleWeight :=
  contDiff_periodize_fst (Cerf.contDiff_bump.comp (contDiff_id.mul contDiff_const)) fun t ht =>
    Cerf.bump_eq_zero (by rw [abs_mul]; norm_num; linarith)

theorem middlePos_add (s : ℝ) : middlePos (s + 2 * π) = middlePos s := Cerf.periodize_add _ _ _

theorem middleWeight_add (s : ℝ) : middleWeight (s + 2 * π) = middleWeight s :=
  Cerf.periodize_add _ _ _

theorem innerWeight_add (s : ℝ) : innerWeight (s + 2 * π) = innerWeight s :=
  Cerf.periodize_add _ _ _

variable {t : ℝ} (n : ℤ) (ht : t ∈ Ioc (-π) π)
include ht

theorem middlePos_eq (h : |t| ≤ 1) : middlePos (t + n * (2 * π)) = t := by
  rw [middlePos, Cerf.periodize_eq _ n ht, Cerf.bump_eq_one h, mul_one]

theorem middleWeight_eq_one (h : |t| ≤ 3 / 10) : middleWeight (t + n * (2 * π)) = 1 := by
  rw [middleWeight, Cerf.periodize_eq _ n ht, Cerf.bump_eq_one]
  rw [abs_mul]; norm_num; linarith

theorem middleWeight_eq_zero (h : 9 / 20 ≤ |t|) : middleWeight (t + n * (2 * π)) = 0 := by
  rw [middleWeight, Cerf.periodize_eq _ n ht, Cerf.bump_eq_zero]
  rw [abs_mul]; norm_num; linarith

theorem abs_lt_of_middleWeight (h : middleWeight (t + n * (2 * π)) ≠ 0) : |t| < 9 / 20 :=
  not_le.1 fun h' => h (middleWeight_eq_zero n ht h')

theorem innerWeight_eq_one (h : |t| ≤ 1 / 6) : innerWeight (t + n * (2 * π)) = 1 := by
  rw [innerWeight, Cerf.periodize_eq _ n ht, Cerf.bump_eq_one]
  rw [abs_mul]; norm_num; linarith

theorem abs_lt_of_innerWeight (h : innerWeight (t + n * (2 * π)) ≠ 0) : |t| < 1 / 4 :=
  not_le.1 fun h' => h (by
    rw [innerWeight, Cerf.periodize_eq _ n ht, Cerf.bump_eq_zero]
    rw [abs_mul]; norm_num; linarith)

omit ht

/-- The coordinates of the middle line at the parameter `s` and normal coordinates `v`. -/
def middleLine (e : ℝ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (e * q.2.im / (2 * π), (4 / π : ℝ) • (⟨-q.2.re, middlePos q.1⟩ : ℂ))

theorem contDiff_middleLine (e : ℝ) : ContDiff ℝ ∞ (middleLine e) := by
  have h : middleLine e = fun q : ℝ × ℂ => (e * q.2.im / (2 * π),
      (4 / π : ℝ) • (((-q.2.re : ℝ) : ℂ) + (middlePos q.1 : ℂ) * Complex.I)) := by
    funext q
    refine Prod.ext rfl (congrArg ((4 / π : ℝ) • ·) ?_)
    apply Complex.ext <;> simp
  rw [h]
  exact ((contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)).div_const _).prodMk
    (((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd).neg).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_middlePos.comp contDiff_fst)).mul
        contDiff_const)).const_smul _)

/-- The time on the component which moves at the parameter `s` of its tube. -/
def middleTime (s : ℝ) : ℝ := s / (2 * π) + 1 / 4

theorem middleTime_window (h : |t| ≤ 1) :
    Int.fract (middleTime (t + n * (2 * π))) ∈ Ioo (0 : ℝ) (1 / 2) ∧
      windowParam (middleTime (t + n * (2 * π))) = 4 / π * t := by
  have h2 := abs_le.1 h
  have hf : Int.fract (middleTime (t + n * (2 * π))) = t / (2 * π) + 1 / 4 := by
    rw [Int.fract_eq_iff]
    have h3 : -(1 / 4) < t / (2 * π) ∧ t / (2 * π) < 1 / 4 := by
      constructor
      · rw [lt_div_iff₀ two_pi_pos]; linarith [pi_gt_three]
      · rw [div_lt_iff₀ two_pi_pos]; linarith [pi_gt_three]
    refine ⟨by linarith, by linarith, n, ?_⟩
    simp only [middleTime]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    constructor
    · have : -(1 / 4) < t / (2 * π) := by rw [lt_div_iff₀ two_pi_pos]; linarith [pi_gt_three]
      linarith
    · have : t / (2 * π) < 1 / 4 := by rw [div_lt_iff₀ two_pi_pos]; linarith [pi_gt_three]
      linarith
  · rw [windowParam, hf]
    field_simp
    ring

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {i a : Fin W.numComponents} {σ : ℝ}
  (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E i a σ)

/-- The arc link which is the middle loop away from the middle. -/
def middleLink : SpatialFramedLink :=
  arcLink hex (isArc_smallArc (κ := 1 / 8) (by norm_num) le_rfl) 1

/-- The tube of the fields of the arc link along the component which moves. -/
def middleTube (q : ℝ × ℂ) : E3 :=
  frameTube ((middleLink hex).curve i) ((middleLink hex).framing i)
    (fun u =>
      Canon.normalVector (deriv ((middleLink hex).curve i) u) ((middleLink hex).framing i u))
    (middleTime q.1, q.2)

/-- The germ of the middle loop in space. -/
def middleBlend (e : ℝ) (q : ℝ × ℂ) : E3 :=
  middleTube hex q + middleWeight q.1 • (polarTube G (middleLine e q) - middleTube hex q)

theorem contDiff_middleTube : ContDiff ℝ ∞ (middleTube hex) := by
  have hc := (middleLink hex).smooth i
  have hv := ((middleLink hex).isFraming i).smooth
  have hd : ContDiff ℝ ∞ (deriv ((middleLink hex).curve i)) :=
    hc.iterate_deriv 1 |>.of_le le_rfl
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => middleTime q.1 :=
    (contDiff_fst.div_const _).add contDiff_const
  exact ((hc.comp h).add ((Complex.reCLM.contDiff.comp contDiff_snd).smul (hv.comp h))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul
      ((Canon.contDiff_normalVector hc hv).comp h))

/-- The germ is smooth where the parameter is off the middle. -/
theorem contDiffAt_middleBlend (e : ℝ) {v : ℂ} (h : t ≠ 0) (ht : t ∈ Ioc (-π) π) :
    ContDiffAt ℝ ∞ (middleBlend hex e) (t + n * (2 * π), v) := by
  have hm := (contDiff_middleTube hex).contDiffAt (x := (t + n * (2 * π), v))
  rcases le_or_gt (1 / 2) |t| with h2 | h2
  · refine hm.congr_of_eventuallyEq ?_
    have hπ : |t| ≤ π := abs_le.2 ⟨ht.1.le, ht.2⟩
    have hz : middleWeight =ᶠ[𝓝 (t + n * (2 * π))] fun _ => 0 := by
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt
        (x := t + n * (2 * π))).preimage_mem_nhds (isOpen_Ioo.mem_nhds
          (show |t + n * (2 * π) - n * (2 * π)| ∈ Ioo (9 / 20) (2 * π - 9 / 20) by
            rw [add_sub_cancel_right]; exact ⟨by linarith, by linarith [pi_gt_three]⟩))] with x hx
      obtain ⟨h₁, h₂⟩ : 9 / 20 < |x - n * (2 * π)| ∧ |x - n * (2 * π)| < 2 * π - 9 / 20 := hx
      obtain ⟨s, k, hs, rfl⟩ := Cerf.exists_eq_add_int x
      refine middleWeight_eq_zero k hs (not_lt.1 fun hlt => ?_)
      have hkn : (k : ℝ) - n = 0 ∨ 1 ≤ |(k : ℝ) - n| := by
        rcases eq_or_ne k n with rfl | hk
        · left; simp
        · right; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
      rw [show s + k * (2 * π) - n * (2 * π) = s + ((k : ℝ) - n) * (2 * π) by ring] at h₁ h₂
      rcases hkn with e | e
      · rw [e, zero_mul, add_zero] at h₁
        linarith
      · have h3 : 2 * π ≤ |((k : ℝ) - n) * (2 * π)| := by
          rw [abs_mul, abs_of_pos two_pi_pos]
          nlinarith [two_pi_pos]
        have h4 := abs_sub_abs_le_abs_sub (((k : ℝ) - n) * (2 * π)) (-s)
        rw [sub_neg_eq_add, add_comm _ s, abs_neg] at h4
        linarith
    filter_upwards [(continuous_fst.tendsto _).eventually hz] with q hq
    simp only [middleBlend, hq, zero_smul, add_zero]
  · have hp : (middleLine e (t + n * (2 * π), v)).2 ≠ 0 := by
      simp only [middleLine, middlePos_eq n ht (by linarith)]
      refine smul_ne_zero (div_pos four_pos pi_pos).ne' fun e' => h (congrArg Complex.im e' :)
    exact hm.add ((contDiff_middleWeight.comp contDiff_fst).contDiffAt.smul
      (((contDiffAt_polarTube hex.isFrameMap.contDiff hex.isFrameMap.periodic hp).comp _
        (contDiff_middleLine e).contDiffAt).sub hm))

/-- Near the middle the germ is the line in the coordinates polar along the circle. -/
theorem middleBlend_eq (e : ℝ) (v : ℂ) (h : |t| ≤ 3 / 10) (ht : t ∈ Ioc (-π) π) :
    middleBlend hex e (t + n * (2 * π), v) = polarTube G (middleLine e (t + n * (2 * π), v)) := by
  simp only [middleBlend, middleWeight_eq_one n ht h, one_smul, add_sub_cancel]

variable {e : ℝ}

/-- The line at the parameter `t` of the axis. -/
theorem middleLine_zero (ht : t ∈ Ioc (-π) π) (h : |t| ≤ 1) :
    middleLine e (t + n * (2 * π), 0) = (0, ((4 / π * t : ℝ) : ℂ) * Complex.I) := by
  simp only [middleLine, middlePos_eq n ht h]
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp

/-- Where the bend has ended the arc link is the middle line and is framed in the plane. -/
theorem middleLink_window (h1 : 1 / 10 ≤ |t|) (h2 : |t| ≤ 9 / 20) :
    (middleLink hex).curve i (middleTime (t + n * (2 * π))) =
        polarTube G (0, ((4 / π * t : ℝ) : ℂ) * Complex.I) ∧
      deriv ((middleLink hex).curve i) (middleTime (t + n * (2 * π))) =
        (8 : ℝ) • fderiv ℝ (polarTube G) (0, ((4 / π * t : ℝ) : ℂ) * Complex.I) (0, Complex.I) ∧
      (middleLink hex).framing i (middleTime (t + n * (2 * π))) =
        (-(4 / π) : ℝ) • fderiv ℝ (polarTube G) (0, ((4 / π * t : ℝ) : ℂ) * Complex.I) (0, 1) := by
  obtain ⟨hf, hw⟩ := middleTime_window n (h2.trans (by norm_num)) (t := t)
  have hy : 1 / 8 < |4 / π * t| := by
    rw [abs_mul, abs_of_pos (div_pos four_pos pi_pos), div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
    nlinarith [pi_lt_d2]
  have hy2 : |4 / π * t| ≤ 3 / 5 := by
    rw [abs_mul, abs_of_pos (div_pos four_pos pi_pos), div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  have hp : smallArc (1 / 8) (windowParam (middleTime (t + n * (2 * π)))) =
      ((4 / π * t : ℝ) : ℂ) * Complex.I := by
    rw [hw, smallArc_of_le (by norm_num) hy.le]
  refine ⟨?_, ?_, ?_⟩
  · show arcCurve G W i _ i _ = _
    simp only [arcCurve, Function.update_self, arcSplice, if_pos hf.2.le, hp]
  · show deriv (arcCurve G W i _ i) _ = _
    rw [deriv_arcCurve hex (isArc_smallArc (by norm_num) le_rfl) hf, hp]
    have e : smallArc (1 / 8) =ᶠ[𝓝 (4 / π * t)] fun y : ℝ => (y : ℂ) * Complex.I := by
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hy)] with y hy'
      exact smallArc_of_le (by norm_num) (le_of_lt hy')
    have hI : HasDerivAt (fun y : ℝ => (y : ℂ) * Complex.I) Complex.I (4 / π * t) := by
      simpa using ((hasDerivAt_id (4 / π * t)).ofReal_comp).mul_const Complex.I
    rw [hw, e.deriv_eq, hI.deriv]
  · show arcFraming G W i σ 1 _ i _ = _
    simp only [arcFraming, Function.update_self, arcSplice, if_pos hf.2.le, hp]
    rw [crossField_middle (by simpa using hy2), ← map_smul]
    congr 1
    simp [Complex.real_smul]

/-- Off the middle the germ has the arc link as core. -/
theorem middleBlend_zero (ht : t ∈ Ioc (-π) π) (h : 1 / 10 ≤ |t|) :
    middleBlend hex e (t + n * (2 * π), 0) =
      (middleLink hex).curve i (middleTime (t + n * (2 * π))) := by
  have hm : middleTube hex (t + n * (2 * π), 0) =
      (middleLink hex).curve i (middleTime (t + n * (2 * π))) := by simp [middleTube, frameTube]
  simp only [middleBlend, hm]
  by_cases hw : middleWeight (t + n * (2 * π)) = 0
  · simp [hw]
  · have h2 := abs_lt_of_middleWeight n ht hw
    rw [middleLine_zero n ht (h2.le.trans (by norm_num)), (middleLink_window n hex h h2.le).1,
      sub_self, smul_zero, add_zero]

/-- **Off the middle the germ is immersed along its core and framed as the arc link**, the
coordinates being oriented by `e`. -/
theorem injective_fderiv_middleBlend
    (he : ∀ q ∈ polarDomain, e * frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
      (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) < 0)
    (ht : t ∈ Ioc (-π) π) (h : 1 / 8 ≤ |t|) :
    Injective (fderiv ℝ (middleBlend hex e) (t + n * (2 * π), 0)) ∧
      fderiv ℝ (middleBlend hex e) (t + n * (2 * π), 0) (0, 1) =
        (middleLink hex).framing i (middleTime (t + n * (2 * π))) := by
  set s := t + n * (2 * π)
  set c := (middleLink hex).curve i
  set V := (middleLink hex).framing i
  set N : ℝ → E3 := fun u => Canon.normalVector (deriv c u) (V u)
  set w := middleWeight s
  have hc : ContDiff ℝ ∞ c := (middleLink hex).smooth i
  have hV : ContDiff ℝ ∞ V := ((middleLink hex).isFraming i).smooth
  have ht0 : t ≠ 0 := fun e0 => by norm_num [e0] at h
  have hd := ((contDiffAt_middleBlend n hex e (v := 0) ht0 ht).differentiableAt (by simp))
    |>.hasFDerivAt
  -- the velocity
  have hs : fderiv ℝ (middleBlend hex e) (s, 0) (1, 0) = (2 * π)⁻¹ • deriv c (middleTime s) := by
    have h1 : HasDerivAt (middleBlend hex e ∘ fun x : ℝ => (x, (0 : ℂ)))
        (fderiv ℝ (middleBlend hex e) (s, 0) (1, 0)) s :=
      hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
    have h2 : HasDerivAt (c ∘ middleTime) ((2 * π)⁻¹ • deriv c (middleTime s)) s :=
      (hc.differentiable (by simp) _).hasDerivAt.scomp s
        ((((hasDerivAt_id s).div_const (2 * π)).add_const (1 / 4)).congr_deriv (by simp))
    refine (h1.congr_of_eventuallyEq ?_).unique h2
    filter_upwards [Metric.ball_mem_nhds s (show (0 : ℝ) < 1 / 64 by norm_num)] with x hx
    obtain ⟨r, k, hr, rfl⟩ := Cerf.exists_eq_add_int x
    refine (middleBlend_zero k hex hr (not_lt.1 fun hlt => ?_)).symm
    have hd' : |r + k * (2 * π) - (t + n * (2 * π))| < 1 / 64 := hx
    rcases eq_or_ne k n with rfl | hk
    · rw [add_sub_add_right_eq_sub] at hd'
      linarith [abs_sub_abs_le_abs_sub t r, abs_sub_comm t r]
    · have h3 : 2 * π ≤ |((k : ℝ) - n) * (2 * π)| := by
        have : (1 : ℝ) ≤ |(k : ℝ) - n| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
        rw [abs_mul, abs_of_pos two_pi_pos]
        nlinarith [two_pi_pos]
      have h4 := abs_sub_abs_le_abs_sub (((k : ℝ) - n) * (2 * π)) (t - r)
      rw [show ((k : ℝ) - n) * (2 * π) - (t - r) = r + k * (2 * π) - (t + n * (2 * π)) by ring]
        at h4
      linarith [abs_sub t r, abs_le.2 ⟨ht.1.le, ht.2⟩, pi_gt_three]
  -- along the two axes of the normal plane
  have hline : ∀ (v : ℂ) (L : E3), HasDerivAt (fun r : ℝ => polarTube G (middleLine e (s, r • v)))
      L 0 ∨ w = 0 → fderiv ℝ (middleBlend hex e) (s, 0) (0, v) =
        (1 - w) • (v.re • V (middleTime s) + v.im • N (middleTime s)) + w • L := fun v L hL => by
    have h1 : HasDerivAt (middleBlend hex e ∘ fun r : ℝ => (s, r • v))
        (fderiv ℝ (middleBlend hex e) (s, 0) (0, v)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
        ((hasDerivAt_const (0 : ℝ) s).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const v).congr_deriv
          (one_smul ℝ v)))
      simpa using hd
    have hT : HasDerivAt (fun r : ℝ => middleTube hex (s, r • v))
        (v.re • V (middleTime s) + v.im • N (middleTime s)) 0 := by
      have e' : (fun r : ℝ => middleTube hex (s, r • v)) = fun r : ℝ => c (middleTime s) +
          r • (v.re • V (middleTime s) + v.im • N (middleTime s)) := by
        funext r
        simp [middleTube, frameTube, c, V, N, smul_add, smul_smul, add_assoc]
      rw [e']
      exact ((((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
    rcases hL with hL | hw
    · refine h1.unique ((hT.add ((hL.sub hT).const_smul w)).congr_deriv ?_)
      rw [smul_sub, sub_smul, one_smul]
      abel
    · refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).unique
        (hT.congr_deriv (by simp [hw]))
      simp [middleBlend, w, hw]
  have hlin : |t| ≤ 1 → ∀ v : ℂ, HasDerivAt (fun r : ℝ => polarTube G (middleLine e (s, r • v)))
      (fderiv ℝ (polarTube G) (0, ((4 / π * t : ℝ) : ℂ) * Complex.I)
        (e * v.im / (2 * π), ((-(4 / π) * v.re : ℝ) : ℂ))) 0 := fun h1 v => by
    have hl : HasDerivAt (fun r : ℝ => middleLine e (s, r • v))
        ((e * v.im / (2 * π), ((-(4 / π) * v.re : ℝ) : ℂ)) : ℝ × ℂ) 0 := by
      have e' : (fun r : ℝ => middleLine e (s, r • v)) = fun r : ℝ =>
          middleLine e (s, 0) +
            r • ((e * v.im / (2 * π), ((-(4 / π) * v.re : ℝ) : ℂ)) : ℝ × ℂ) := by
        funext r
        simp only [s, middleLine, middlePos_eq n ht h1]
        refine Prod.ext (by simp; ring) ?_
        apply Complex.ext
        · simp
          ring
        · simp
      rw [e']
      exact ((((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
    have h2 := middleLine_zero n ht h1 (e := e)
    refine HasFDerivAt.comp_hasDerivAt (l := polarTube G) (0 : ℝ) ?_ hl
    rw [zero_smul, show middleLine e (s, 0) = _ from h2]
    exact ((contDiffAt_polarTube hex.isFrameMap.contDiff hex.isFrameMap.periodic (by
      simp [pi_ne_zero, ht0])).differentiableAt (by simp)).hasFDerivAt
  have hN : 0 < frameDet (deriv c (middleTime s)) (V (middleTime s)) (N (middleTime s)) :=
    Canon.Link.frameDet_normalVector_pos ((middleLink hex).deriv_ne_zero i _)
      (((middleLink hex).isFraming i).ne_smul_deriv _)
  have hsc : ∀ x y z : E3, frameDet ((2 * π)⁻¹ • x) y z = (2 * π)⁻¹ * frameDet x y z :=
    fun x y z => by simp [frameDet, Matrix.det_fin_three]; ring
  have hp : 0 < (2 * π)⁻¹ := by positivity
  rcases eq_or_ne w 0 with hw | hw
  · have hre := hline 1 0 (.inr hw)
    have him := hline Complex.I 0 (.inr hw)
    simp [hw] at hre him
    refine ⟨?_, hre⟩
    rw [Canon.Link.eq_frameMap (fderiv ℝ (middleBlend hex e) (s, 0)), hs, hre, him,
      Canon.Link.injective_frameMap_iff, hsc]
    exact (mul_pos hp hN).ne'
  · have h9 := abs_lt_of_middleWeight n ht hw
    obtain ⟨-, hcd, hVd⟩ := middleLink_window n hex (by linarith) h9.le
    set z : ℝ × ℂ := (0, ((4 / π * t : ℝ) : ℂ) * Complex.I)
    have hre := hline 1 _ (.inl (hlin (by linarith) 1))
    have him := hline Complex.I _ (.inl (hlin (by linarith) Complex.I))
    have e1 : fderiv ℝ (polarTube G) z
        ((e * (1 : ℂ).im / (2 * π), ((-(4 / π) * (1 : ℂ).re : ℝ) : ℂ))) =
        V (middleTime s) := by
      rw [show V (middleTime s) = _ from hVd, ← map_smul]
      congr 1
      simp [Complex.real_smul]
    have e2 : fderiv ℝ (polarTube G) z ((e * Complex.I.im / (2 * π),
        ((-(4 / π) * Complex.I.re : ℝ) : ℂ))) =
          (e / (2 * π)) • fderiv ℝ (polarTube G) z (1, 0) := by
      rw [← map_smul]
      congr 1
      simp
    rw [e1] at hre
    rw [e2] at him
    simp only [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero] at hre
    simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add] at him
    have hre' : fderiv ℝ (middleBlend hex e) (s, 0) (0, 1) = V (middleTime s) := by
      rw [hre, ← add_smul, sub_add_cancel, one_smul]
    refine ⟨?_, hre'⟩
    rw [Canon.Link.eq_frameMap (fderiv ℝ (middleBlend hex e) (s, 0)), hs, hre', him,
      Canon.Link.injective_frameMap_iff, Canon.Link.frameDet_add_smul]
    have hL : 0 < frameDet (deriv c (middleTime s)) (V (middleTime s))
        ((e / (2 * π)) • fderiv ℝ (polarTube G) z (1, 0)) := by
      have hz : z ∈ polarDomain := by
        refine ⟨by simp [z, pi_ne_zero, ht0], ?_⟩
        simp only [z, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        rw [abs_div, abs_of_pos pi_pos, div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
        norm_num
        nlinarith [pi_gt_three]
      rw [show deriv c (middleTime s) = _ from hcd, show V (middleTime s) = _ from hVd]
      have := he z hz
      have h8 : frameDet ((8 : ℝ) • fderiv ℝ (polarTube G) z (0, Complex.I))
          ((-(4 / π) : ℝ) • fderiv ℝ (polarTube G) z (0, 1))
          ((e / (2 * π)) • fderiv ℝ (polarTube G) z (1, 0)) =
          -(16 / π ^ 2) * (e * frameDet (fderiv ℝ (polarTube G) z (0, Complex.I))
            (fderiv ℝ (polarTube G) z (0, 1)) (fderiv ℝ (polarTube G) z (1, 0))) := by
        simp [frameDet, Matrix.det_fin_three]
        field_simp
        ring
      rw [h8]
      exact mul_pos_of_neg_of_neg (by simp; positivity) this
    have hw01 : 0 ≤ w ∧ w ≤ 1 := by
      simp only [w, middleWeight]
      exact Cerf.bump_mem_Icc _
    simp only [hsc]
    rcases eq_or_lt_of_le hw01.2 with h1 | h1
    · rw [h1, sub_self, zero_mul, zero_add, one_mul]
      exact (mul_pos hp hL).ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (mul_pos hp hN))
        (mul_nonneg hw01.1 (mul_pos hp hL).le)).ne'

end HandleCalculus

end
