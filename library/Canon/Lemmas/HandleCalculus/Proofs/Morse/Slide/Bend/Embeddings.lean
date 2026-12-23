/-
Embeddings of a disc which lead from a linear map to a bend.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.InnerTube
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Embeddings of a disc near a bend

Scaled stretches of the imaginary coordinate, narrowings of a small disc and the linear
interpolations from a stretch to the bend near `(1, 0)` embed the disc of radius two.

## Main definitions

* `HandleCalculus.Cerf.stretchIm`, `HandleCalculus.Cerf.collarBend`.

## Main results

* `HandleCalculus.Cerf.isNormalEmbedding_stretch`, `isNormalEmbedding_collarBend`,
  `isNormalEmbedding_shrinkDisc`.
-/

noncomputable section

open Set Filter Metric Function
open scoped ContDiff Topology

namespace HandleCalculus.Cerf

/-- The real coordinate kept and the imaginary one multiplied by `d`. -/
def stretchIm (d : ℝ) (z : ℂ) : ℂ := (z.re : ℂ) + (d * z.im : ℝ) * Complex.I

/-- The stretch is smooth in the factor and the point. -/
theorem contDiff_stretchIm : ContDiff ℝ ∞ fun q : ℝ × ℂ => stretchIm q.1 q.2 :=
  (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (Complex.imCLM.contDiff.comp contDiff_snd))).mul contDiff_const)

/-- A stretch by at most one shrinks. -/
theorem norm_stretchIm_le {d : ℝ} (hd : |d| ≤ 1) (z : ℂ) : ‖stretchIm d z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [stretchIm]
  nlinarith [sq_abs d, mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) (abs_nonneg d) hd)
    (sq_nonneg z.im)]

/-- A stretch by a nonzero factor is injective. -/
theorem injective_stretchIm {d : ℝ} (hd : d ≠ 0) : Injective (stretchIm d) := fun z z' h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [stretchIm] at hre him
  exact Complex.ext hre (him.resolve_right hd)

/-- The stretch is its own derivative. -/
theorem hasFDerivAt_stretchIm (d : ℝ) (z : ℂ) : HasFDerivAt (stretchIm d)
    (Complex.ofRealCLM.comp Complex.reCLM +
      (d * Complex.I) • (Complex.ofRealCLM.comp Complex.imCLM))
    z := by
  refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  simp [stretchIm]
  ring

/-- A stretch by a nonzero factor is immersed. -/
theorem injective_fderiv_stretchIm {d : ℝ} (hd : d ≠ 0) (z : ℂ) :
    Injective (fderiv ℝ (stretchIm d) z) := by
  rw [(hasFDerivAt_stretchIm d z).fderiv]
  intro u v h
  refine injective_stretchIm hd ?_
  simp at h
  simp [stretchIm]
  linear_combination h

/-- The scaled stretch embeds the disc. -/
theorem isNormalEmbedding_stretch {δ d : ℝ} (hd : d ≠ 0) (hd1 : |d| ≤ 1) {γ : ℂ} (hγ : γ ≠ 0)
    (hγδ : 2 * ‖γ‖ < δ) : IsNormalEmbedding δ fun z => γ * stretchIm d z := by
  have hs : ContDiff ℝ ∞ (stretchIm d) :=
    contDiff_stretchIm.comp ((contDiff_const (c := d)).prodMk contDiff_id)
  refine ⟨contDiff_const.mul hs, fun z _ z' _ h =>
    injective_stretchIm hd (mul_left_cancel₀ hγ h), fun z _ => ?_, fun z hz => ?_⟩
  · rw [((hs.differentiable (by simp) z).hasFDerivAt.const_mul γ).fderiv]
    exact fun u v h => injective_fderiv_stretchIm hd z (mul_left_cancel₀ hγ h)
  · rw [norm_mul]
    nlinarith [norm_stretchIm_le hd1 z, mem_ball_zero_iff.1 hz, norm_pos_iff.2 hγ]

/-- The bend near `(1, 0)`, scaled by the size, in the coordinates of its linear part. -/
def collarBend (v : ℂ) : ℂ := (1 + v.re : ℝ) * Complex.exp ((v.im : ℝ) * Complex.I) - 1

/-- The scaled bend is smooth. -/
theorem contDiff_collarBend : ContDiff ℝ ∞ collarBend :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add Complex.reCLM.contDiff)).mul
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).cexp).sub
    contDiff_const

/-- The scaled bend is close to the identity. -/
theorem norm_collarBend_sub_sub_le {v w : ℂ} (hv : v ∈ ball (0 : ℂ) (1 / 4))
    (hw : w ∈ ball (0 : ℂ) (1 / 4)) :
    ‖(collarBend v - v) - (collarBend w - w)‖ ≤ 3 / 4 * ‖v - w‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ =>
    ((contDiff_collarBend.sub contDiff_id).differentiable (by simp)) x) (fun x hx => ?_)
    (convex_ball (0 : ℂ) (1 / 4)) hw hv
  have hd : HasFDerivAt (fun v => collarBend v - v)
      (Complex.exp ((x.im : ℝ) * Complex.I) • Complex.ofRealCLM.comp Complex.reCLM +
        (((1 + x.re : ℝ) : ℂ) * Complex.exp ((x.im : ℝ) * Complex.I) * Complex.I) •
          Complex.ofRealCLM.comp Complex.imCLM - ContinuousLinearMap.id ℝ ℂ) x := by
    have h1 : HasFDerivAt (fun v : ℂ => ((1 + v.re : ℝ) : ℂ))
        (Complex.ofRealCLM.comp Complex.reCLM) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (Complex.reCLM.hasFDerivAt.const_add 1)
    have h2 := (((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := x)).mul_const
      Complex.I).cexp
    refine ((((h1.mul h2).sub_const 1).sub (hasFDerivAt_id x))).congr_fderiv ?_
    ext u
    simp
    ring
  change ‖fderiv ℝ (fun v => collarBend v - v) x‖ ≤ 3 / 4
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
  set E := Complex.exp ((x.im : ℝ) * Complex.I)
  have hE : ‖E - 1‖ ≤ |x.im| := by
    simpa [E, mul_comm] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x.im)
  have hx' := mem_ball_zero_iff.1 hx
  have hre := Complex.abs_re_le_norm x
  have him := Complex.abs_im_le_norm x
  have e : (E • Complex.ofRealCLM.comp Complex.reCLM +
      (((1 + x.re : ℝ) : ℂ) * E * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM -
        ContinuousLinearMap.id ℝ ℂ) u =
      (u.re : ℂ) * (E - 1) + (u.im : ℂ) * (((x.re : ℂ) * E + (E - 1)) * Complex.I) := by
    simp
    linear_combination Complex.re_add_im u
  rw [e]
  have hEn : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc _ ≤ |u.re| * ‖E - 1‖ + |u.im| * (|x.re| + ‖E - 1‖) := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
          rw [norm_mul, hEn, Complex.norm_real, Real.norm_eq_abs, mul_one]
    _ ≤ _ := by
      nlinarith [mul_le_mul (Complex.abs_re_le_norm u) (hE.trans (him.trans hx'.le))
          (norm_nonneg _) (norm_nonneg u),
        mul_le_mul (Complex.abs_im_le_norm u)
          (add_le_add (hre.trans hx'.le) (hE.trans (him.trans hx'.le)))
          (by positivity) (norm_nonneg u)]

/-- The steps from the linear part to the bend embed the disc. -/
theorem isNormalEmbedding_collarBend {δ d u : ℝ} (hd : d ≠ 0) (hd1 : |d| ≤ 1) {γ : ℂ}
    (hγ : γ ≠ 0) (hγδ : ‖γ‖ ≤ δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsNormalEmbedding δ fun z => γ * (stretchIm d z / 8 +
      u • (collarBend (stretchIm d z / 8) - stretchIm d z / 8)) := by
  set P : ℂ → ℂ := fun v => v + u • (collarBend v - v)
  have hsmall : ∀ z ∈ ball (0 : ℂ) 2, stretchIm d z / 8 ∈ ball (0 : ℂ) (1 / 4) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_stretchIm_le hd1 z]
  have hs : ContDiff ℝ ∞ fun z => stretchIm d z / 8 :=
    (contDiff_stretchIm.comp ((contDiff_const (c := d)).prodMk contDiff_id)).div_const 8
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.add ((contDiff_collarBend.sub contDiff_id).const_smul u)
  have hlip : ∀ v ∈ ball (0 : ℂ) (1 / 4), ∀ w ∈ ball (0 : ℂ) (1 / 4),
      ‖(P v - P w) - (v - w)‖ ≤ 3 / 4 * ‖v - w‖ := fun v hv w hw => by
    have h := norm_collarBend_sub_sub_le hv hw
    calc _ = ‖u • ((collarBend v - v) - (collarBend w - w))‖ := by
          congr 1; simp only [P, smul_sub]; ring
      _ ≤ _ := by
          rw [norm_smul, Real.norm_of_nonneg hu.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans h
  refine ⟨contDiff_const.mul (hP.comp hs), fun z hz z' hz' e => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · have e' : P (stretchIm d z / 8) = P (stretchIm d z' / 8) := mul_left_cancel₀ hγ e
    have h := hlip _ (hsmall z hz) _ (hsmall z' hz')
    rw [e', sub_self, zero_sub, norm_neg] at h
    refine injective_stretchIm hd
      ((div_left_inj' (show (8 : ℂ) ≠ 0 by norm_num)).1 (sub_eq_zero.1 ?_))
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg (stretchIm d z / 8 - stretchIm d z' / 8)])
  · set v := stretchIm d z / 8
    have hPd : Injective (fderiv ℝ P v) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have hD : ‖fderiv ℝ P v - ContinuousLinearMap.id ℝ ℂ‖ ≤ 3 / 4 := by
        refine ((hP.differentiable (by simp) v).hasFDerivAt.sub
          (hasFDerivAt_id v)).le_of_lip' (by norm_num) ?_
        filter_upwards [isOpen_ball.mem_nhds (hsmall z hz)] with y hy
        simpa [sub_sub_sub_comm] using hlip y hy v (hsmall z hz)
      have h2 := (fderiv ℝ P v - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hD w
      simp [hw] at h2
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg w])
    have hv : fderiv ℝ (fun z => stretchIm d z / 8) z = fun w => stretchIm d w / 8 := by
      have h : HasFDerivAt (fun z => stretchIm d z * (8 : ℂ)⁻¹) _ z :=
        (hasFDerivAt_stretchIm d z).mul_const ((8 : ℂ)⁻¹)
      simp only [div_eq_mul_inv]
      rw [h.fderiv]
      funext w
      simp [stretchIm]
      ring
    have hF := ((hP.differentiable (by simp) v).hasFDerivAt.comp z
      (hs.differentiable (by simp) z).hasFDerivAt).const_mul γ
    refine Eq.mpr (congrArg (fun L : ℂ →L[ℝ] ℂ => Injective L) hF.fderiv) ?_
    intro w w' e
    have := hPd (mul_left_cancel₀ hγ e)
    simp only [ContinuousLinearMap.coe_coe, hv] at this
    exact injective_stretchIm hd ((div_left_inj' (show (8 : ℂ) ≠ 0 by norm_num)).1 this)
  · have h0 : P 0 = 0 := by simp [P, collarBend]
    have h := hlip _ (hsmall z hz) 0 (mem_ball_self (by norm_num))
    rw [h0, sub_zero, sub_zero] at h
    have hv := mem_ball_zero_iff.1 (hsmall z hz)
    have h2 := norm_le_norm_add_norm_sub' (P (stretchIm d z / 8)) (stretchIm d z / 8)
    rw [norm_mul]
    show ‖γ‖ * ‖P (stretchIm d z / 8)‖ < δ
    nlinarith [norm_pos_iff.2 hγ, norm_nonneg (P (stretchIm d z / 8))]

/-- The narrowings of a small linear disc, opened up. -/
theorem isNormalEmbedding_shrinkDisc {δ l l₀ k : ℝ} (hl : 0 < l) (hlk : l ≤ k) (hk : k ≤ 1)
    (hl₀ : 0 < l₀) (hδ : 2 * l₀ < δ) :
    IsNormalEmbedding δ fun z => (l / k) • shrinkDisc k (l₀ • z) := by
  have hk0 : 0 < k := hl.trans_le hlk
  have hc : 0 < l / k := div_pos hl hk0
  have hlin : ContDiff ℝ ∞ fun z : ℂ => l₀ • z := contDiff_id.const_smul l₀
  refine ⟨((contDiff_shrinkDisc hk0.le hk).comp hlin).const_smul _, fun z _ z' _ e =>
    smul_right_injective ℂ hl₀.ne'
      (shrinkDisc_injective hk0 hk (smul_right_injective ℂ hc.ne' e)), fun z _ => ?_,
    fun z hz => ?_⟩
  · have hF := (((contDiff_shrinkDisc hk0.le hk).differentiable (by simp) (l₀ • z)).hasFDerivAt
      |>.comp z ((hasFDerivAt_id z).const_smul l₀)).const_smul (l / k)
    refine Eq.mpr (congrArg (fun L : ℂ →L[ℝ] ℂ => Injective L) hF.fderiv) ?_
    exact fun v w e => smul_right_injective ℂ hl₀.ne'
      (fderiv_shrinkDisc_injective hk0 hk _ (smul_right_injective ℂ hc.ne' e))
  · rw [mem_ball_zero_iff] at hz
    have hden : 1 ≤ Real.sqrt (1 + (1 - k ^ 2) * ‖l₀ • z‖ ^ 2) := Real.one_le_sqrt.2
      (le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _)))
    rw [shrinkDisc, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ l / k * (k * ‖l₀ • z‖) := by gcongr; exact div_le_self hk0.le hden
      _ = l * (l₀ * ‖z‖) := by
          rw [norm_smul, Real.norm_of_nonneg hl₀.le]; field_simp
      _ ≤ l₀ * ‖z‖ := mul_le_of_le_one_left (by positivity) (hlk.trans hk)
      _ < δ := by nlinarith

end HandleCalculus.Cerf

end
