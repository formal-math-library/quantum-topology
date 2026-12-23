/-
The pit near the oval of a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Plane
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OvalTube

/-!
# The pit near the oval

The lower side of a birth is parametrised near the oval by the angle and the normal coordinate
`v`; there the height of the lower side is `-v.re²` and the height in the plane is `-‖v‖²`.  In
the window `v = -1/5 + w/80` about the minimum of the pit the height with the pit grows along the
rays of `w` for `1 ≤ ‖w‖ ≤ 2`.

## Main definitions and results

* `HandleCalculus.BirthSide.ovalTube`, `HandleCalculus.BirthSide.ovalWindow`;
* `HandleCalculus.BirthSide.exists_rayDeriv_pos`: the growth;
* `HandleCalculus.BirthSide.exists_ovalTube_eq_of_near`: the points near the oval are in the window.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthSide

open BirthModel Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the lower side over the angle and the normal coordinate. -/
def ovalTube (p : ℝ × ℂ) : E3 :=
  !₂[ovalModel (ovalPoint p) 0, ovalModel (ovalPoint p) 1, p.2.im]

/-- The window about the normal coordinate of the minimum of the pit. -/
def ovalWindow (w : ℂ) : ℂ := (((-1 / 5 : ℝ)) : ℂ) + (1 / 80 : ℝ) • w

theorem ovalWindow_apply (w : ℂ) :
    (ovalWindow w).re = -1 / 5 + w.re / 80 ∧ (ovalWindow w).im = w.im / 80 := by
  simp [ovalWindow, Complex.smul_re, Complex.smul_im, -Complex.real_smul]
  constructor <;> ring

/-- The window lies in the ball of the radius `1 / 4`. -/
theorem norm_ovalWindow_le {w : ℂ} (hw : ‖w‖ ≤ 4) : ‖ovalWindow w‖ ≤ 1 / 4 := by
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_smul]
  norm_num
  linarith

/-- The coordinates of the points over the oval. -/
theorem ovalTube_apply (p : ℝ × ℂ) :
    ovalTube p 0 = -1 * (1 + (ovalPoint p).1.re) / (1 - (ovalPoint p).1.re) ∧
      ovalTube p 1 = (ovalPoint p).1.im ∧ ovalTube p 2 = p.2.im :=
  ⟨by simp [ovalTube, (ovalModel_apply _).1], by simp [ovalTube, (ovalModel_apply _).2.1],
    by simp [ovalTube]⟩

/-- The map has the period `2π`. -/
theorem ovalTube_add_int (n : ℤ) (s : ℝ) {v : ℂ} (hv : ‖v‖ < 1 / 2) :
    ovalTube (s + n * (2 * π), v) = ovalTube (s, v) :=
  (Function.Periodic.int_mul (f := fun s => ovalTube (s, v))
    (fun t => by simp only [ovalTube, ovalPoint_add_two_pi t hv]) n) s

/-- The oval stays where the linearising coordinate is less than one. -/
theorem re_ovalPoint_lt {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) : (ovalPoint p).1.re < 1 := by
  obtain ⟨⟨-, -, h⟩, -⟩ := ovalRadius_spec p.1 (norm_sq_mem_Ioo hp)
  simpa [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.smul_re,
    -Complex.real_smul] using h

/-- The map is smooth. -/
theorem contDiffAt_ovalTube {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) : ContDiffAt ℝ ∞ ovalTube p := by
  have ho := (contDiffAt_ovalPoint hp).fst
  have hre := Complex.reCLM.contDiff.contDiffAt.comp p ho
  have him := Complex.imCLM.contDiff.contDiffAt.comp p ho
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · have h := (contDiffAt_const (c := (-1 : ℝ))).mul ((contDiffAt_const (c := (1 : ℝ))).add hre)
      |>.div ((contDiffAt_const (c := (1 : ℝ))).sub hre) (sub_ne_zero.2 (re_ovalPoint_lt hp).ne')
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun q => (ovalTube_apply q).1)
  · exact him.congr_of_eventuallyEq (Eventually.of_forall fun q => (ovalTube_apply q).2.1)
  · exact (Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (ovalTube_apply q).2.2)

/-- The heights over the oval. -/
theorem planeHeight_ovalTube {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1 / 4) :
    planeHeight (ovalTube p) = -‖p.2‖ ^ 2 ∧ coreHeight (ovalTube p) = -p.2.re ^ 2 ∧
      ovalTube p 0 < 1 / 2 := by
  obtain ⟨-, hr⟩ := ovalRadius_spec p.1 (norm_sq_mem_Ioo (y := p.2) (by linarith))
  obtain ⟨h0, h1, h2⟩ := ovalTube_apply p
  have hre : (ovalPoint p).1.re = ovalRadius p.1 (‖p.2‖ ^ 2) * cos p.1 := by
    simp [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.smul_re,
      -Complex.real_smul]
  have him : (ovalPoint p).1.im = ovalRadius p.1 (‖p.2‖ ^ 2) * sin p.1 := by
    simp [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.smul_im,
      -Complex.real_smul]
  have hp' : planeHeight (ovalTube p) = -‖p.2‖ ^ 2 := by
    rw [planeHeight, h0, h1, hre, him]
    simp only [ovalHeight, ovalCubic] at hr
    linarith
  refine ⟨hp', ?_, ?_⟩
  · rw [coreHeight, hp', h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  · have h := (ovalModel_bounds hp).2.2.1
    rwa [(ovalModel_apply _).1, ← h0] at h

/-- The points on the side of the oval where the plane height is small are over the oval. -/
theorem exists_ovalTube_eq {y : E3} (hu : y 0 < 1 / 2) (hh : -(1 / 16) ≤ planeHeight y)
    (hc : coreHeight y ≤ 0) :
    ∃ s, ovalTube (s, ⟨-√(-coreHeight y), y 2⟩) = y := by
  set v : ℂ := ⟨-√(-coreHeight y), y 2⟩
  have hv : ‖v‖ ^ 2 = -planeHeight y := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show -√(-coreHeight y) * -√(-coreHeight y) + y 2 * y 2 = _
    rw [neg_mul_neg, mul_self_sqrt (by linarith), coreHeight]
    ring
  have hQ : ‖v‖ ^ 2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4) :=
    ⟨by linarith [sq_nonneg ‖v‖], by linarith⟩
  set z : ℂ := ⟨(y 0 + 1) / (y 0 - 1), y 1⟩
  have hy1 : y 0 - 1 < 0 := by linarith
  have hzre : z.re < 1 := by rw [div_lt_one_of_neg hy1]; linarith
  have hq : -1 * (1 + z.re) / (1 - z.re) = y 0 := by
    show -1 * (1 + (y 0 + 1) / (y 0 - 1)) / (1 - (y 0 + 1) / (y 0 - 1)) = y 0
    rw [one_add_div hy1.ne, one_sub_div hy1.ne, neg_one_mul, neg_div', div_div_div_cancel_right₀ hy1.ne]
    field_simp
    ring
  refine ⟨z.arg, ?_⟩
  have hr : ‖z‖ = ovalRadius z.arg (‖v‖ ^ 2) := by
    refine eq_ovalRadius hQ (norm_nonneg _) (by rw [Complex.norm_mul_cos_arg]; exact hzre) ?_
    rw [ovalHeight, ovalCubic, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hq, hv,
      planeHeight]
    ring
  have hz : (ovalPoint (z.arg, v)).1 = z := by
    show ovalRadius z.arg (‖v‖ ^ 2) • (Circle.exp z.arg : ℂ) = z
    rw [← hr, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨h0, h1, h2⟩ := ovalTube_apply (z.arg, v)
  ext i
  fin_cases i
  · exact h0.trans (by rw [hz, hq]; rfl)
  · exact h1.trans (by rw [hz]; rfl)
  · exact h2

/-- A point of the plane near the minimum of the pit is in the unit disc of the window. -/
theorem exists_ovalTube_eq_of_near {y : E3} (hu : y 0 < 1 / 2) (ht : y 2 = 0)
    (hh : |planeHeight y + 1 / 25| < 1 / 500) :
    ∃ s w, ‖w‖ < 1 ∧ ovalTube (s, ovalWindow w) = y := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  have hc : coreHeight y = planeHeight y := by simp [coreHeight, ht]
  obtain ⟨s, hs⟩ := exists_ovalTube_eq hu (by linarith) (by linarith)
  set q := √(-coreHeight y)
  have hq : 0 ≤ q := sqrt_nonneg _
  have hq2 : q ^ 2 = -planeHeight y := by rw [sq_sqrt (by linarith), hc]
  refine ⟨s, ((80 * (1 / 5 - q) : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, norm_eq_abs, abs_lt]
    constructor <;> nlinarith
  · convert hs using 3
    refine Complex.ext ?_ ?_
    · rw [(ovalWindow_apply _).1, Complex.ofReal_re]
      ring
    · rw [(ovalWindow_apply _).2, Complex.ofReal_im, ht]
      simp

/-- The height with the pit over the oval. -/
theorem pitHeight_ovalTube (κ : ℝ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1 / 4) (hi : p.2.im ^ 2 ≤ 1 / 1024) :
    pitHeight κ (ovalTube p) =
      -p.2.re ^ 2 + birthPit (-‖p.2‖ ^ 2) + κ * ((2 - ovalTube p 0) * birthPit (-‖p.2‖ ^ 2)) := by
  obtain ⟨h, hc, hu⟩ := planeHeight_ovalTube hp
  rw [pitHeight, pitChange, hc, h, (ovalTube_apply p).2.2, pitCut_eq_one hi, pitAmp,
    smoothTransition.one_of_one_le (x := 3 / 2 - ovalTube p 0) (by linarith)]
  ring

/-- In the annulus of the window the bound on the second coordinate holds. -/
theorem im_ovalWindow_sq_le {w : ℂ} (hw : ‖w‖ ≤ 5 / 2) : (ovalWindow w).im ^ 2 ≤ 1 / 1024 := by
  rw [(ovalWindow_apply w).2]
  have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  nlinarith

/-- Without the small change the height grows along the rays in the annulus of the window. -/
theorem ray_pos_aux {a b : ℝ} (hn : a ^ 2 + b ^ 2 ∈ Icc (1 / 6400 : ℝ) (1 / 1600)) :
    0 < 2 * (1 / 5 - a) * a - deriv birthPit (-((-1 / 5 + a) ^ 2 + b ^ 2)) *
      (2 * ((-1 / 5 + a) * a + b ^ 2)) := by
  obtain ⟨h1, h2⟩ := hn
  have ha : |a| ≤ 1 / 40 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by norm_num)
  rw [abs_le] at ha
  set n := a ^ 2 + b ^ 2 with hn
  have hh : -((-1 / 5 + a) ^ 2 + b ^ 2) = -1 / 25 + (2 / 5 * a - n) := by rw [hn]; ring
  have hm : -1 / 25 + (2 / 5 * a - n) ∈ Ioo (-13 / 8 : ℝ) (-2 / 75) :=
    ⟨by linarith, by linarith⟩
  rw [hh, (deriv_birthPit hm).1, pitSlope]
  set m := 100 / 171 * (-1 / 25 + (2 / 5 * a - n) + 3 / 4) with hmdef
  have hμ : m ∈ Icc (1 / 3 : ℝ) (1 / 2) := by rw [hmdef]; constructor <;> linarith
  have key : 0 < 2 * b ^ 2 + m * ((2 / 5 * a - n) * (2 / 5 * a - 2 * n)) := by
    rcases le_or_gt 0 ((2 / 5 * a - n) * (2 / 5 * a - 2 * n)) with hp | hp
    · rcases eq_or_ne b 0 with rfl | hb
      · refine add_pos_of_nonneg_of_pos (by norm_num) (mul_pos (by linarith [hμ.1]) ?_)
        have hna : n = a ^ 2 := by rw [hn]; ring
        have ha0 : a ≠ 0 := fun h => by rw [hna, h] at h1; norm_num at h1
        have e : (2 / 5 * a - n) * (2 / 5 * a - 2 * n) = a ^ 2 * ((2 / 5 - a) * (2 / 5 - 2 * a)) := by
          rw [hna]; ring
        rw [e]
        exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
      · have hb2 : 0 < b ^ 2 := by positivity
        nlinarith [mul_nonneg (show 0 ≤ m by linarith [hμ.1]) hp]
    · obtain ⟨h3, h4⟩ : n < 2 / 5 * a ∧ 2 / 5 * a < 2 * n := by
        rcases mul_neg_iff.1 hp with ⟨x, y⟩ | ⟨x, y⟩
        · exact ⟨by linarith, by linarith⟩
        · linarith
      have h5 : a ^ 2 ≤ 25 * n ^ 2 := by nlinarith
      have h6 : -(n ^ 2 / 4) ≤ (2 / 5 * a - n) * (2 / 5 * a - 2 * n) := by
        nlinarith [sq_nonneg (2 / 5 * a - 3 / 2 * n)]
      nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ m by linarith [hμ.1])]
  have e : 2 * (1 / 5 - a) * a - (100 / 171 * ((-1 / 25 + (2 / 5 * a - n) + 3 / 4) *
      (-1 / 25 + (2 / 5 * a - n) + 1 / 25)) - 1) * (2 * ((-1 / 5 + a) * a + b ^ 2)) =
      2 * b ^ 2 + m * ((2 / 5 * a - n) * (2 / 5 * a - 2 * n)) := by
    rw [hmdef, hn]; ring
  linarith

/-- **The height with the pit grows along the rays of the window** for `1 ≤ ‖w‖ ≤ 2`. -/
theorem exists_rayDeriv_pos :
    ∃ κ₁ > 0, ∀ κ ∈ Ioo 0 κ₁, ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
      0 < fderiv ℝ (fun z => pitHeight κ (ovalTube (s, ovalWindow z))) w w := by
  set A : ℂ → ℝ := fun z => -(ovalWindow z).re ^ 2 + birthPit (-‖ovalWindow z‖ ^ 2)
  set E : ℝ × ℂ → ℝ := fun p =>
    (2 - ovalTube (p.1, ovalWindow p.2) 0) * birthPit (-‖ovalWindow p.2‖ ^ 2)
  set O : Set (ℝ × ℂ) := {p | ‖p.2‖ < 5 / 2}
  have hO : IsOpen O := isOpen_lt continuous_snd.norm continuous_const
  have hV : ContDiff ℝ ∞ ovalWindow := contDiff_const.add (contDiff_id.const_smul _)
  have hA : ContDiff ℝ ∞ A :=
    ((Complex.reCLM.contDiff.comp hV).pow 2).neg.add
      (contDiff_birthPit.comp ((contDiff_norm_sq ℝ).comp hV).neg)
  have hE : ContDiffOn ℝ ∞ E O := fun p hp => by
    have hp' : ‖ovalWindow p.2‖ < 1 / 2 :=
      (norm_ovalWindow_le (le_trans hp.le (by norm_num))).trans_lt (by norm_num)
    have h := (contDiffAt_euclidean.1 ((contDiffAt_ovalTube (p := (p.1, ovalWindow p.2)) hp').comp p
      (contDiff_fst.prodMk (hV.comp contDiff_snd)).contDiffAt) 0)
    exact (((contDiffAt_const (c := (2 : ℝ))).sub h).mul
      ((contDiff_birthPit.comp ((contDiff_norm_sq ℝ).comp hV).neg).contDiffAt.comp p
        contDiffAt_snd)).contDiffWithinAt
  set K : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (Metric.isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.2 hw.2)
  have hKne : K.Nonempty := ⟨1, by show 1 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 2; simp⟩
  -- the main part
  have hpos : ∀ w ∈ K, 0 < fderiv ℝ A w w := fun w hw => by
    set a := w.re / 80 with ha
    set b := w.im / 80 with hb
    have hl : HasDerivAt (fun t : ℝ => w + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w
    have hd := (hA.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    have hv : ∀ t : ℝ, (ovalWindow (w + t • w)).re = -1 / 5 + (1 + t) * a ∧
        ‖ovalWindow (w + t • w)‖ ^ 2 = (-1 / 5 + (1 + t) * a) ^ 2 + ((1 + t) * b) ^ 2 := fun t => by
      obtain ⟨e1, e2⟩ := ovalWindow_apply (w + t • w)
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] at e1 e2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, e1, e2, ha, hb]
      constructor <;> ring
    have e : A ∘ (fun t : ℝ => w + t • w) = fun t => -(-1 / 5 + (1 + t) * a) ^ 2 +
        birthPit (-((-1 / 5 + (1 + t) * a) ^ 2 + ((1 + t) * b) ^ 2)) := funext fun t => by
      simp only [A, Function.comp_apply, (hv t).1, (hv t).2]
    have h1 : ∀ c : ℝ, HasDerivAt (fun t : ℝ => (1 + t) * c) c 0 := fun c => by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const c
    have h2 := ((h1 a).const_add (-1 / 5)).pow 2
    have h3 := h2.neg.add ((contDiff_birthPit.differentiable (by simp)
      _).hasDerivAt.comp (0 : ℝ) (h2.add ((h1 b).pow 2)).neg)
    rw [e] at hd
    rw [hd.unique h3]
    have hn : a ^ 2 + b ^ 2 ∈ Icc (1 / 6400 : ℝ) (1 / 1600) := by
      have e : a ^ 2 + b ^ 2 = ‖w‖ ^ 2 / 6400 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ha, hb]; ring
      rw [e]
      constructor <;> nlinarith [hw.1, hw.2]
    refine (ray_pos_aux hn).trans_eq ?_
    simp
    ring
  obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hKne
    ((hA.continuous_fderiv (by simp)).clm_apply continuous_id).continuousOn
  -- the small part
  have hEc : ContinuousOn (fun p => fderiv ℝ E p ((0 : ℝ), p.2)) (Icc 0 (2 * π) ×ˢ K) :=
    ((hE.continuousOn_fderiv_of_isOpen hO (by simp)).mono fun p hp =>
      show ‖p.2‖ < 5 / 2 by linarith [hp.2.2]).clm_apply
      (continuous_const.prodMk continuous_snd).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hEc
  refine ⟨fderiv ℝ A w₀ w₀ / (|B| + 1), div_pos (hpos w₀ hw₀) (by positivity),
    fun κ hκ s w hw1 hw2 => ?_⟩
  set t := toIcoMod two_pi_pos 0 s
  have ht : t + (toIcoDiv two_pi_pos 0 s : ℝ) * (2 * π) = s := by
    rw [← toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 s, zsmul_eq_mul]; simp [t]
  have hev : (fun z => pitHeight κ (ovalTube (s, ovalWindow z))) =ᶠ[𝓝 w]
      fun z => A z + κ * E (t, z) := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (eventually_lt_nhds (show ‖w‖ < 5 / 2 by linarith))] with z hz
    have h4 := norm_ovalWindow_le (w := z) (by linarith)
    rw [← ht, ovalTube_add_int _ _ (by linarith), pitHeight_ovalTube κ h4
      (im_ovalWindow_sq_le hz.le)]
  have hdE : HasFDerivAt (fun z => E (t, z))
      ((fderiv ℝ E (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
    ((hE.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (show ‖w‖ < 5 / 2 by linarith))).hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right t w)
  rw [hev.fderiv_eq, ((hA.differentiable (by simp) w).hasFDerivAt.fun_add
    (hdE.const_mul κ)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul]
  have hBw := (abs_le.1 (show |fderiv ℝ E (t, w) (0, w)| ≤ |B| from
    (hB (t, w) ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico two_pi_pos 0 s),
      hw1, hw2⟩).trans (le_abs_self B))).1
  have h5 : κ * (|B| + 1) < fderiv ℝ A w₀ w₀ := (lt_div_iff₀ (by positivity)).1 hκ.2
  have h6 : fderiv ℝ A w₀ w₀ ≤ fderiv ℝ A w w := hmin ⟨hw1, hw2⟩
  nlinarith [mul_le_mul_of_nonneg_left hBw hκ.1.le, hκ.1]

end HandleCalculus.BirthSide

end
