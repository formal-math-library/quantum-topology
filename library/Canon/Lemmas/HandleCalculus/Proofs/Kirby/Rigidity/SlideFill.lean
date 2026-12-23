/-
Filling the hole of the domain of a slide.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The filled domain of a slide

The thickened square less its axis is sent into the thickened square less the unit disc, radially,
the identity for radius at least two.  About the axis the normal coordinate of the tube on the
unit circle is then linear in the radius, so the orbit through the image passes through a point of
the box which depends smoothly on the point of the square, also on the axis: there it is a point of
the second axis of the box.

## Main definitions

* `HandleCalculus.fillMap`: the radial map.
* `HandleCalculus.fillBox`: the point of the box.

## Main results

* `HandleCalculus.injOn_fillMap`, `injective_fderiv_fillMap`.
* `HandleCalculus.exists_fillBox_leftInverse`: the square is a section of the box flow.
* `HandleCalculus.fillBox_eq_boxFlow`, `fillMap_eq_planarTube`: the two maps about the axis.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped ContDiff Topology

namespace HandleCalculus

/-- The radius of the image less one, as a function of the radius. -/
def fillRadius (r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * r - 3)) * (r / 8) + Real.smoothTransition (2 * r - 3) * (r - 1)

/-- The factor of the height, as a function of the radius. -/
def fillHeight (r : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * r - 3)) * (r / 8) + Real.smoothTransition (2 * r - 3)

/-- The square less its axis sent radially into the square less the unit disc. -/
def fillMap (p : ℂ × ℝ) : ℂ × ℝ :=
  (((1 + fillRadius ‖p.1‖) / ‖p.1‖) • p.1, fillHeight ‖p.1‖ * p.2)

/-- The point of the box on the orbit of the image of a point near the axis. -/
def fillBox (p : ℂ × ℝ) : ℂ × ℂ :=
  (squash (Real.sqrt (1 + p.2 ^ 2) • p.1),
    (Real.sqrt (1 + p.2 ^ 2))⁻¹ • (1 + (p.2 : ℂ) * Complex.I))

/-- The radius of the image is positive off the centre. -/
theorem fillRadius_pos {r : ℝ} (hr : 0 < r) : 0 < fillRadius r := by
  have h0 := Real.smoothTransition.nonneg (2 * r - 3)
  have h1 := Real.smoothTransition.le_one (2 * r - 3)
  rcases le_or_gt r (3 / 2) with h | h
  · rw [fillRadius, Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · rw [fillRadius]
    nlinarith

/-- The factor of the height is positive off the centre. -/
theorem fillHeight_pos {r : ℝ} (hr : 0 < r) : 0 < fillHeight r := by
  have h0 := Real.smoothTransition.nonneg (2 * r - 3)
  have h1 := Real.smoothTransition.le_one (2 * r - 3)
  rw [fillHeight]
  rcases h0.eq_or_lt with e | h
  · rw [← e]
    linarith
  · nlinarith

/-- The radial profile has a positive derivative. -/
theorem hasDerivAt_fillRadius (r : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt fillRadius d r := by
  set σ := Real.smoothTransition
  have hσd : DifferentiableAt ℝ σ (2 * r - 3) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
  have hσ : HasDerivAt (fun s => σ (2 * s - 3)) (deriv σ (2 * r - 3) * 2) r :=
    hσd.hasDerivAt.comp (h := fun s => 2 * s - 3) r
      (by simpa using ((hasDerivAt_id r).const_mul 2).sub_const 3)
  refine ⟨_, ?_, ((hσ.const_sub 1).mul ((hasDerivAt_id r).div_const 8)).add
    (hσ.mul ((hasDerivAt_id r).sub_const 1))⟩
  have h0 := Real.smoothTransition.nonneg (2 * r - 3)
  have h1 := Real.smoothTransition.le_one (2 * r - 3)
  have hd : 0 ≤ deriv σ (2 * r - 3) := Real.smoothTransition.monotone.deriv_nonneg
  simp only [id]
  rcases lt_or_ge r (3 / 2) with h | h
  · have hz : deriv σ (2 * r - 3) = 0 := by
      have : σ =ᶠ[𝓝 (2 * r - 3)] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (show 2 * r - 3 < 0 by linarith)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    simp only [σ] at hz ⊢
    rw [hz]
    linarith
  · have := mul_nonneg hd (show (0 : ℝ) ≤ 7 * r / 8 - 1 by linarith)
    simp only [σ] at this ⊢
    nlinarith

/-- The factor of the height is smooth. -/
theorem contDiffAt_fillHeight (r : ℝ) : ContDiffAt ℝ ∞ fillHeight r := by
  have h : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 * s - 3)) r :=
    Real.smoothTransition.contDiffAt.comp r ((contDiffAt_const.mul contDiffAt_id).sub
      contDiffAt_const)
  exact ((contDiffAt_const.sub h).mul (contDiffAt_id.div_const 8)).add h

/-- The radius of the image is smooth. -/
theorem contDiffAt_fillRadius (r : ℝ) : ContDiffAt ℝ ∞ fillRadius r := by
  have h : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 * s - 3)) r :=
    Real.smoothTransition.contDiffAt.comp r ((contDiffAt_const.mul contDiffAt_id).sub
      contDiffAt_const)
  exact ((contDiffAt_const.sub h).mul (contDiffAt_id.div_const 8)).add
    (h.mul (contDiffAt_id.sub contDiffAt_const))

/-- Off the axis the radial map is smooth. -/
theorem contDiffAt_fillMap {p : ℂ × ℝ} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ fillMap p := by
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) p := contDiffAt_fst.norm ℝ hp
  exact (((contDiffAt_const.add ((contDiffAt_fillRadius _).comp p hn)).div hn
    (norm_ne_zero_iff.2 hp)).smul contDiffAt_fst).prodMk
      (((contDiffAt_fillHeight _).comp p hn).mul contDiffAt_snd)

/-- The radius of the image. -/
theorem norm_fillMap_fst {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    ‖(fillMap p).1‖ = 1 + fillRadius ‖p.1‖ := by
  have h := fillRadius_pos (norm_pos_iff.2 hp)
  rw [fillMap, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hp)]

/-- The radial map is injective off the axis. -/
theorem injOn_fillMap : InjOn fillMap {p : ℂ × ℝ | p.1 ≠ 0} := by
  intro p hp p' hp' e
  have hmono : StrictMono fillRadius := strictMono_of_deriv_pos fun r => by
    obtain ⟨d, hd, h⟩ := hasDerivAt_fillRadius r
    rwa [h.deriv]
  have hr : (0 : ℝ) < ‖p.1‖ := norm_pos_iff.2 hp
  have hn : ‖p.1‖ = ‖p'.1‖ := hmono.injective (by
    have h1 := norm_fillMap_fst hp
    rw [e, norm_fillMap_fst hp'] at h1
    linarith)
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [fillMap, ← hn] at h1 h2
  have := fillRadius_pos hr
  exact Prod.ext (smul_right_injective ℂ (show (1 + fillRadius ‖p.1‖) / ‖p.1‖ ≠ 0 by positivity) h1)
    (mul_left_cancel₀ (fillHeight_pos hr).ne' h2)

/-- The radial map is immersed off the axis. -/
theorem injective_fderiv_fillMap {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    Injective (fderiv ℝ fillMap p) := by
  have hr : (0 : ℝ) < ‖p.1‖ := norm_pos_iff.2 hp
  have hn : HasFDerivAt (fun p : ℂ × ℝ => ‖p.1‖) (fderiv ℝ (fun p : ℂ × ℝ => ‖p.1‖) p) p :=
    ((contDiffAt_fst.norm ℝ hp : ContDiffAt ℝ ∞ _ p).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_fillRadius ‖p.1‖
  have hg : ∃ g', HasDerivAt (fun r => (1 + fillRadius r) / r) g' ‖p.1‖ :=
    ⟨_, (hd'.const_add 1).div (hasDerivAt_id _) hr.ne'⟩
  obtain ⟨g', hg'⟩ := hg
  have hk : ∃ k', HasDerivAt fillHeight k' ‖p.1‖ :=
    ⟨_, ((contDiffAt_fillHeight _).differentiableAt (by simp)).hasDerivAt⟩
  obtain ⟨k', hk'⟩ := hk
  have hF := ((hg'.comp_hasFDerivAt p hn).smul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
    ((hk'.comp_hasFDerivAt p hn).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have hN : HasFDerivAt (fun q => ‖(fillMap q).1‖) (d • fderiv ℝ (fun p : ℂ × ℝ => ‖p.1‖) p) p :=
    ((hd'.comp_hasFDerivAt p hn).const_add 1).congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually_ne hp).mono fun q hq => by
        simpa using norm_fillMap_fst hq)
  have hm : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (fillMap p).1 :=
    (contDiffAt_norm ℝ (n := 1) (fun h => by
      have := norm_fillMap_fst hp
      rw [h, norm_zero] at this
      linarith [fillRadius_pos hr])).differentiableAt one_ne_zero
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e := (hm.hasFDerivAt.comp p ((contDiffAt_fillMap hp).differentiableAt
    (by simp)).hasFDerivAt.fst).unique hN
  have hdn : fderiv ℝ (fun p : ℂ × ℝ => ‖p.1‖) p v = 0 := by
    have := DFunLike.congr_fun e v
    simp [hv, hd.ne'] at this
    exact this
  have hF' : HasFDerivAt fillMap _ p := hF
  rw [hF'.fderiv] at hv
  simp [hdn] at hv
  have hne : (1 : ℂ) + (fillRadius ‖p.1‖ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith [fillRadius_pos hr]
  exact Prod.ext (hv.1.resolve_left (by simp [hne, hp]))
    (hv.2.resolve_left (fillHeight_pos hr).ne')

/-- The radial map is the identity outside radius two. -/
theorem fillMap_of_two_le {p : ℂ × ℝ} (hp : 2 ≤ ‖p.1‖) : fillMap p = p := by
  have h : Real.smoothTransition (2 * ‖p.1‖ - 3) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [fillMap, fillRadius, fillHeight, h, sub_self, zero_mul, zero_add, one_mul]
  rw [add_sub_cancel, div_self (by linarith), one_smul]

/-- The radial map goes into the domain of a slide, outside the unit disc. -/
theorem fillMap_mem_slideDomain {p : ℂ × ℝ} (hp : p ∈ crossingDomain) (h0 : p.1 ≠ 0) :
    fillMap p ∈ slideDomain ∧ 1 < ‖(fillMap p).1‖ := by
  have hr : (0 : ℝ) < ‖p.1‖ := norm_pos_iff.2 h0
  have h1 : 1 < ‖(fillMap p).1‖ := by
    rw [norm_fillMap_fst h0]
    linarith [fillRadius_pos hr]
  rcases le_or_gt 2 ‖p.1‖ with h2 | h2
  · rw [fillMap_of_two_le h2]
    exact ⟨⟨by linarith, hp.1, hp.2.1, hp.2.2⟩, by linarith⟩
  · have a0 := Real.smoothTransition.nonneg (2 * ‖p.1‖ - 3)
    have a1 := Real.smoothTransition.le_one (2 * ‖p.1‖ - 3)
    have hb : ‖(fillMap p).1‖ < 8 := by
      rw [norm_fillMap_fst h0, fillRadius]
      nlinarith
    have hk : fillHeight ‖p.1‖ ≤ 1 := by
      rw [fillHeight]
      nlinarith
    refine ⟨⟨by linarith, (Complex.abs_re_le_norm _).trans_lt hb,
      (Complex.abs_im_le_norm _).trans_lt hb, ?_⟩, h1⟩
    show |fillHeight ‖p.1‖ * p.2| < 1
    rw [abs_mul, abs_of_pos (fillHeight_pos hr)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans_lt hp.2.2

/-- The length of `1 + q i`. -/
theorem norm_one_add_mul_I (q : ℝ) : ‖(1 : ℂ) + (q : ℂ) * Complex.I‖ = Real.sqrt (1 + q ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- The first coordinate lies in the unit disc and the second on the circle. -/
theorem norm_fillBox (p : ℂ × ℝ) : ‖(fillBox p).1‖ < 1 ∧ ‖(fillBox p).2‖ = 1 := by
  have h : 0 < Real.sqrt (1 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨norm_squash_lt_one _, ?_⟩
  rw [fillBox, norm_smul, norm_one_add_mul_I, norm_inv, Real.norm_of_nonneg h.le,
    inv_mul_cancel₀ h.ne']

/-- The values lie in the domain of the box. -/
theorem fillBox_mem (p : ℂ × ℝ) : fillBox p ∈ boxDomain :=
  ⟨(norm_fillBox p).1.trans one_lt_two, (norm_fillBox p).2.trans_lt one_lt_two⟩

/-- The map into the box is smooth. -/
theorem contDiff_fillBox : ContDiff ℝ ∞ fillBox := by
  have hpos : ∀ p : ℂ × ℝ, 0 < 1 + p.2 ^ 2 := fun p => by positivity
  have hk : ContDiff ℝ ∞ fun p : ℂ × ℝ => Real.sqrt (1 + p.2 ^ 2) :=
    (contDiff_const.add (contDiff_snd.pow 2)).sqrt fun p => (hpos p).ne'
  exact (contDiff_squash.comp (hk.smul contDiff_fst)).prodMk
    ((hk.inv fun p => (Real.sqrt_pos.2 (hpos p)).ne').smul (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))

/-- About every point the square is a section of the flow of the box. -/
theorem exists_fillBox_leftInverse (p : ℂ × ℝ) :
    ∃ K : ℂ × ℂ → ℂ × ℝ, DifferentiableAt ℝ K (fillBox p) ∧
      ∀ q t, K (boxFlow t (fillBox q)) = q := by
  refine ⟨fun z => ((Real.sqrt (1 + (z.2.im / z.2.re) ^ 2))⁻¹ • unsquash (‖z.2‖ • z.1),
    z.2.im / z.2.re), ?_, fun q t => ?_⟩
  · have hre : (fillBox p).2.re ≠ 0 := by
      simp [fillBox]
      positivity
    have hq : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.2.im / z.2.re) (fillBox p) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).div
        (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd) hre
    have hu : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ‖z.2‖ • z.1) (fillBox p) :=
      (contDiffAt_snd.norm ℝ (norm_ne_zero_iff.1 (by rw [(norm_fillBox p).2]; norm_num))).smul
        contDiffAt_fst
    have hlt : ‖‖(fillBox p).2‖ • (fillBox p).1‖ < 1 := by
      rw [(norm_fillBox p).2, one_smul]
      exact (norm_fillBox p).1
    exact (((((contDiffAt_const.add (hq.pow 2)).sqrt (by positivity)).inv
      (Real.sqrt_pos.2 (by positivity)).ne').smul
        ((contDiffAt_unsquash hlt).comp (f := fun z : ℂ × ℂ => ‖z.2‖ • z.1)
        (fillBox p) hu)).prodMk hq).differentiableAt (by simp)
  · have hk : Real.sqrt (1 + q.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have him : (boxFlow t (fillBox q)).2.im / (boxFlow t (fillBox q)).2.re = q.2 := by
      simp [fillBox, -Complex.real_smul, Complex.smul_re, Complex.smul_im]
      field_simp
    have hu : ‖(boxFlow t (fillBox q)).2‖ • (boxFlow t (fillBox q)).1 = (fillBox q).1 := by
      simp only [boxFlow_apply, norm_smul, (norm_fillBox q).2, Real.norm_eq_abs, Real.abs_exp,
        mul_one, smul_smul]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    simp only [him, hu]
    rw [fillBox, unsquash_squash, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- The normal coordinate in the tube on the unit circle of the image of a point near the axis. -/
def fillNormal (p : ℂ × ℝ) : ℂ := ‖p.1‖ • (1 + (p.2 : ℂ) * Complex.I)

/-- Near the axis the image is on the tube about the unit circle. -/
theorem fillMap_eq_planarTube {p : ℂ × ℝ} (hr : ‖p.1‖ ≤ 3 / 2) (h0 : p.1 ≠ 0) :
    fillMap p = planarTube (Complex.arg p.1) (fillNormal p) := by
  have hσ : Real.smoothTransition (2 * ‖p.1‖ - 3) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hn := norm_ne_zero_iff.2 h0
  simp only [fillMap, fillRadius, fillHeight, hσ, planarTube, fillNormal]
  refine Prod.ext ?_ ?_
  · simp only [sub_zero, one_mul, zero_mul, add_zero, Circle.coe_exp,
      Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, Complex.real_smul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.1]
    have hn' : (‖p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
    simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
    push_cast
    field_simp
  · simp [-Complex.real_smul, Complex.smul_im]
    ring

/-- Near the core the normal coordinate lies in the closed unit disc. -/
theorem norm_fillNormal_le {p : ℂ × ℝ} (hr : ‖p.1‖ ≤ 1 / 2) (hq : |p.2| < 1) :
    ‖fillNormal p‖ ≤ 1 := by
  rw [fillNormal, norm_smul, norm_one_add_mul_I, norm_norm]
  have : Real.sqrt (1 + p.2 ^ 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by
    nlinarith [abs_lt.1 hq]⟩
  nlinarith [norm_nonneg p.1]

/-- Off the axis the point of the box is on the orbit of the side. -/
theorem fillBox_eq_boxFlow {p : ℂ × ℝ} (h0 : p.1 ≠ 0) :
    fillBox p = boxFlow (-Real.log ‖squash (fillNormal p)‖)
      ((Circle.exp (Complex.arg p.1) : ℂ), squash (fillNormal p)) := by
  set r := ‖p.1‖ with hr
  set k := Real.sqrt (1 + p.2 ^ 2) with hkd
  have hr0 : 0 < r := norm_pos_iff.2 h0
  have hk : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hN : ‖fillNormal p‖ = r * k := by
    rw [fillNormal, norm_smul, norm_one_add_mul_I, norm_norm]
  have hK : ‖k • p.1‖ = r * k := by rw [norm_smul, Real.norm_of_nonneg hk.le, mul_comm]
  have hD : 0 < Real.sqrt (1 + (r * k) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : ‖squash (fillNormal p)‖ = (Real.sqrt (1 + (r * k) ^ 2))⁻¹ * (r * k) := by
    rw [squash, hN, norm_smul, hN, Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < ‖squash (fillNormal p)‖ := by rw [hs]; positivity
  simp only [boxFlow_apply, neg_neg, Real.exp_log hpos]
  rw [Real.exp_neg, Real.exp_log hpos, hs]
  refine Prod.ext ?_ ?_
  · simp only [fillBox, squash, ← hkd, hK, Circle.coe_exp, smul_smul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.1, ← hr]
    simp only [Complex.real_smul]
    push_cast
    ring
  · simp only [fillBox, squash, hN, smul_smul]
    rw [fillNormal, smul_smul, ← hr, ← hkd]
    congr 1
    field_simp

end HandleCalculus

end
