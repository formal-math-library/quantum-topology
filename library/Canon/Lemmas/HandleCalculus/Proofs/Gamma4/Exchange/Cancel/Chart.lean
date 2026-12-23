/-
One chart of the plane in which the disc of a loop and the box at its saddle are those of the
model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.Loop
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cancel.PointGerm
import Mathlib.Analysis.Complex.Isometry

/-!
# The chart of a cancellation

The disc of a loop and the disc of the model agree in the chart of the saddle. Shearing the left
branch straight and squeezing the box towards the point where it meets the axis, a diffeomorphism
of one disc onto the other which is the identity near that point gives one which is the identity
on the box.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_planeChart`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology ComplexConjugate

namespace HandleCalculus.Gamma4

/-- The plane sheared along the real axis by a function of the imaginary part. -/
def shearPlane (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ℂ ≃ₘ[ℝ] ℂ where
  toFun w := w + g w.im
  invFun w := w - g w.im
  left_inv w := by simp
  right_inv w := by simp
  contMDiff_toFun := (contDiff_id.add
    (Complex.ofRealCLM.contDiff.comp (hg.comp Complex.imCLM.contDiff))).contMDiff
  contMDiff_invFun := (contDiff_id.sub
    (Complex.ofRealCLM.contDiff.comp (hg.comp Complex.imCLM.contDiff))).contMDiff

/-- The shear at a point. -/
theorem shearPlane_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (w : ℂ) :
    shearPlane g hg w = w + g w.im := rfl

/-- The inverse shear at a point. -/
theorem shearPlane_symm_apply (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (w : ℂ) :
    (shearPlane g hg).symm w = w - g w.im := rfl

/-- Scaling in the sheared coordinates moves points by little more than scaling. -/
theorem norm_shearPlane_symm_smul_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ y, |y| ≤ g y ∧ g y ≤ |y| + 1 / 10) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖(shearPlane g hg).symm (r • shearPlane g hg w)‖ ≤ r * ‖w‖ + 1 / 10 := by
  have e : (shearPlane g hg).symm (r • shearPlane g hg w) =
      r • w + ((r * g w.im - g (r * w.im) : ℝ) : ℂ) := by
    simp [shearPlane_apply, shearPlane_symm_apply, Complex.real_smul]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hr.1]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨a1, a2⟩ := hb w.im
    obtain ⟨b1, b2⟩ := hb (r * w.im)
    rw [abs_mul, abs_of_nonneg hr.1] at b1 b2
    constructor <;> nlinarith [hr.1, hr.2]

/-- A motion in coordinates, resting off a set in which a set is the left half plane and keeping
the halves, keeps that set. -/
theorem mem_conj_iff (T Q : ℂ ≃ₘ[ℝ] ℂ) {S U : Set ℂ}
    (hS : ∀ w ∈ U, w ∈ S ↔ (T w).re ≤ 0) (hQ : ∀ v ∉ T '' U, Q v = v)
    (hre : ∀ v, (Q v).re ≤ 0 ↔ v.re ≤ 0) (w : ℂ) :
    T.symm (Q (T w)) ∈ S ↔ w ∈ S := by
  by_cases hw : w ∈ U
  · have hm : T.symm (Q (T w)) ∈ U := by
      by_contra h
      have h1 : Q (T w) ∉ T '' U := by
        rintro ⟨y, hy, hy'⟩
        rw [← hy', T.symm_apply_apply] at h
        exact h hy
      have h2 : Q (T w) = T w := Q.injective (hQ _ h1)
      rw [h2, T.symm_apply_apply] at h
      exact h hw
    rw [hS _ hm, hS _ hw, T.apply_symm_apply, hre]
  · rw [hQ _ fun ⟨y, hy, hy'⟩ => hw (T.injective hy' ▸ hy), T.symm_apply_apply]

/-- A diffeomorphism keeping the imaginary axis and resting off a bounded set keeps the two
sides. -/
theorem re_nonpos_iff_of_ker (H : ℂ ≃ₘ[ℝ] ℂ) {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hH : ∀ v ∉ U, H v = v) (hker : ∀ v, (H v).re = 0 ↔ v.re = 0) (v : ℂ) :
    (H v).re ≤ 0 ↔ v.re ≤ 0 := by
  obtain ⟨C, hC⟩ := hU.exists_norm_le
  have key : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ v : ℂ, 0 < σ * v.re → 0 < σ * (H v).re := by
    intro σ hσ v hv
    set t₁ := |C| + |v.re| + 1 with ht₁
    have hpos : ∀ t ∈ Icc (0 : ℝ) t₁, σ * (H (v + ((σ * t : ℝ) : ℂ))).re ≠ 0 := by
      intro t ht h
      rw [mul_eq_zero, or_iff_right (fun h : σ = 0 => by simp [h] at hσ), hker] at h
      simp only [Complex.add_re, Complex.ofReal_re] at h
      have e : σ * v.re + t = 0 := by linear_combination σ * h - t * hσ
      linarith [ht.1]
    have hcont : ContinuousOn (fun t : ℝ => σ * (H (v + ((σ * t : ℝ) : ℂ))).re) (Icc 0 t₁) :=
      (continuous_const.mul (Complex.continuous_re.comp (H.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))))).continuousOn
    have hfar : 0 < σ * (H (v + ((σ * t₁ : ℝ) : ℂ))).re := by
      have hout : v + ((σ * t₁ : ℝ) : ℂ) ∉ U := fun h => by
        have h1 := (Complex.abs_re_le_norm _).trans (hC _ h)
        simp only [Complex.add_re, Complex.ofReal_re] at h1
        have h2 : σ * (v.re + σ * t₁) ≤ |v.re + σ * t₁| := by
          refine (le_abs_self _).trans_eq ?_
          rw [abs_mul, show |σ| = 1 by rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one], one_mul]
        have e : σ * (v.re + σ * t₁) = σ * v.re + t₁ := by linear_combination t₁ * hσ
        linarith [le_abs_self C, abs_nonneg v.re]
      rw [hH _ hout]
      simp only [Complex.add_re, Complex.ofReal_re]
      have e : σ * (v.re + σ * t₁) = σ * v.re + t₁ := by linear_combination t₁ * hσ
      linarith [abs_nonneg C, abs_nonneg v.re]
    by_contra! hle
    have h0 : σ * (H (v + ((σ * 0 : ℝ) : ℂ))).re ≤ 0 := by simpa using hle
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by positivity) hcont ⟨h0, hfar.le⟩
    exact hpos t ht ht0
  refine ⟨fun h => not_lt.1 fun h' => ?_, fun h => not_lt.1 fun h' => ?_⟩
  · have := key 1 (by norm_num) v (by linarith)
    linarith
  · rcases h.lt_or_eq with h | h
    · have := key (-1) (by norm_num) v (by linarith)
      linarith
    · exact h'.ne' ((hker v).2 h)

/-- Squeezing towards the origin inside a set, by scaling on a smaller one which is sheared
star-shaped. -/
theorem exists_squeeze_shear {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hb : ∀ y, |y| ≤ g y ∧ g y ≤ |y| + 1 / 10) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℂ ≃ₘ[ℝ] ℂ, (∀ v ∉ shearPlane g hg '' ball 0 2, Q v = v) ∧
      (∀ v, (Q v).re ≤ 0 ↔ v.re ≤ 0) ∧
      ∀ w ∈ closedBall (0 : ℂ) (3 / 2), ‖Q (shearPlane g hg w)‖ < δ := by
  set T := shearPlane g hg with hT
  obtain ⟨χ₀, hχ₀, hχ1, hχc, hχs⟩ := Canon.exists_contDiff_bump
    ((isCompact_closedBall (0 : ℂ) (17 / 10)).image T.continuous)
    (T.toHomeomorph.isOpenMap _ isOpen_ball)
    (image_mono (closedBall_subset_ball (by norm_num : (17 / 10 : ℝ) < 2)))
  set χ : ℂ → ℝ := fun v => Real.smoothTransition (χ₀ v) with hχdef
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hχ₀
  have hχout : ∀ v ∉ T '' ball 0 2, χ v = 0 := fun v hv => by
    simp [hχdef, image_eq_zero_of_notMem_tsupport fun h => hv (hχs h)]
  have hY : ContDiff ℝ ∞ fun v : ℂ => χ v • v := hχ.smul contDiff_id
  have hYc : HasCompactSupport fun v : ℂ => χ v • v := HasCompactSupport.intro hχc fun v hv => by
    simp [hχdef, image_eq_zero_of_notMem_tsupport hv]
  obtain ⟨C, hC⟩ := (hYc.fderiv ℝ).exists_bound_of_continuous (hY.continuous_fderiv (by simp))
  set κ : ℝ := 1 / (2 * |C| + 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]
    linarith [abs_nonneg C]
  obtain ⟨F, U, hF, hU, hUF, hFU, -, hF1, -⟩ := Canon.exists_isotopy_of_small
    (X := fun v : ℂ => (-κ) • (χ v • v)) (hY.const_smul (-κ)) fun v => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_fun_const_smul (hY.differentiable (by simp) v),
        norm_smul, norm_neg, Real.norm_of_nonneg hκ0.le, hκ, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity)]
      push_cast
      linarith [hC v, le_abs_self C]
  let q : ℂ ≃ₘ[ℝ] ℂ := ⟨⟨F 1, U 1, hUF 1, hFU 1⟩,
    (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  have hq : ∀ v, q v = (1 - κ * χ v) • v := fun v => by
    show F 1 v = _
    rw [hF1, sub_smul, one_smul, neg_smul, smul_smul, sub_eq_add_neg]
  have hqre : ∀ v, (q v).re ≤ 0 ↔ v.re ≤ 0 := fun v => by
    have h : 0 < 1 - κ * χ v := by
      nlinarith [Real.smoothTransition.le_one (χ₀ v), Real.smoothTransition.nonneg (χ₀ v)]
    rw [hq, Complex.smul_re, smul_eq_mul]
    constructor <;> intro h' <;> nlinarith
  have hqn : ∀ n : ℕ, ∃ Q : ℂ ≃ₘ[ℝ] ℂ, (∀ v ∉ T '' ball 0 2, Q v = v) ∧
      (∀ v, (Q v).re ≤ 0 ↔ v.re ≤ 0) ∧
      ∀ w ∈ closedBall (0 : ℂ) (3 / 2), Q (T w) = (1 - κ) ^ n • T w := by
    intro n
    induction n with
    | zero => exact ⟨Diffeomorph.refl _ _ _, fun v _ => rfl, fun v => Iff.rfl,
        fun w _ => by simp⟩
    | succ n ih =>
      obtain ⟨Q, h1, h2, h3⟩ := ih
      refine ⟨Q.trans q, fun v hv => ?_, fun v => (hqre (Q v)).trans (h2 v), fun w hw => ?_⟩
      · show q (Q v) = v
        rw [h1 v hv, hq, hχout v hv, mul_zero, sub_zero, one_smul]
      · show q (Q (T w)) = _
        have hmem : (1 - κ) ^ n • T w ∈ T '' closedBall 0 (17 / 10) := by
          refine ⟨T.symm ((1 - κ) ^ n • T w), mem_closedBall_zero_iff.2 ?_, T.apply_symm_apply _⟩
          have hr : (1 - κ) ^ n ∈ Icc (0 : ℝ) 1 :=
            ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) (by linarith)⟩
          refine (norm_shearPlane_symm_smul_le hg hb hr w).trans ?_
          nlinarith [hr.1, hr.2, mem_closedBall_zero_iff.1 hw, norm_nonneg w]
        rw [h3 w hw, hq]
        simp only [hχdef, hχ1.self_of_nhdsSet _ hmem, Real.smoothTransition.one, mul_one,
          smul_smul]
        rw [pow_succ']
  obtain ⟨B, hB⟩ :=
    ((isCompact_closedBall (0 : ℂ) (3 / 2)).image T.continuous).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : 0 < |B| + 1))
    (by linarith : 1 - κ < 1)
  obtain ⟨Q, h1, h2, h3⟩ := hqn n
  refine ⟨Q, h1, h2, fun w hw => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [h3 w hw, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) n)]
  nlinarith [hB _ (mem_image_of_mem T hw), le_abs_self B, norm_nonneg (T w),
    pow_nonneg (show (0 : ℝ) ≤ 1 - κ by linarith) n]

/-- **A germ keeping the imaginary axis and both sides, and turning it forwards, is that of a
diffeomorphism resting off a neighbourhood.** -/
theorem exists_halfPlane_germ (G : ℂ ≃ₘ[ℝ] ℂ) {N : Set ℂ} (hN : IsOpen N) (hN0 : (0 : ℂ) ∈ N)
    (h0 : G 0 = 0)
    (hsign : ∀ᶠ v in 𝓝 (0 : ℂ), ((G v).re ≤ 0 ↔ v.re ≤ 0) ∧ ((G v).re = 0 ↔ v.re = 0))
    (hor : 0 ≤ (fderiv ℝ G 0 Complex.I).im) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∀ᶠ v in 𝓝 (0 : ℂ), H v = G v) ∧ (∀ v, (H v).re = 0 ↔ v.re = 0) ∧
      ∀ v ∉ N, H v = v := by
  set A := fderiv ℝ G 0 with hA
  have hinj : Injective A := fun u v huv => by
    have h := ((G.symm.contDiff.differentiable (by simp) (G 0)).hasFDerivAt.comp (0 : ℂ)
      (G.contDiff.differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [show (G.symm : ℂ → ℂ) ∘ G = id from funext G.symm_apply_apply, fderiv_id] at h
    have hu := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h
    have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hu hv
    rw [hu, hv]
    exact congrArg _ huv
  have hline : ∀ u : ℂ, HasDerivAt (fun s : ℝ => (G (s • u)).re) (A u).re 0 := fun u => by
    have h := (G.contDiff.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun s : ℝ => s • u) (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const u) (zero_smul ℝ u).symm
    simpa [comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have htend : ∀ u : ℂ, Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) := fun u =>
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ u)
  have hI : (A Complex.I).re = 0 := by
    refine (hline Complex.I).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(htend Complex.I).eventually hsign] with s hs
    exact hs.2.2 (by simp)
  have h1 : 0 ≤ (A 1).re := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hline 1)).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun s hs => (mem_Ioi.1 hs).ne')) ?_
    filter_upwards [((htend 1).eventually hsign).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    rw [slope_def_field, zero_smul, h0, Complex.zero_re, sub_zero, sub_zero]
    refine div_nonneg (le_of_lt (not_le.1 fun h => ?_)) hs0.le
    simpa [hs0.not_ge] using hs.1.1 h
  have hIim : 0 < (A Complex.I).im := lt_of_le_of_ne hor fun h => Complex.I_ne_zero
    (hinj (by rw [map_zero]; exact Complex.ext hI h.symm))
  have hA1 : 0 < (A 1).re := lt_of_le_of_ne h1 fun h => by
    have hz : A ((A Complex.I).im • (1 : ℂ) - (A 1).im • Complex.I) = A 0 := by
      rw [map_sub, map_smul, map_smul, map_zero]
      refine Complex.ext ?_ ?_ <;> simp [hI, ← h]
      ring
    have := congrArg Complex.re (hinj hz)
    simp at this
    exact hIim.ne' this
  obtain ⟨V, hVsub, hV, hV0⟩ := _root_.eventually_nhds_iff.1 hsign
  let φ : ℝ × ℂ → ℂ := fun q => (1 - q.1) • q.2 + q.1 • G q.2
  have hφ : ContDiff ℝ ∞ φ := ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (G.contDiff.comp contDiff_snd))
  obtain ⟨H, hH, hker, hout⟩ := exists_pointGerm hφ hV hV0 hN hN0
    (fun t _ => by simp [φ, h0]) (fun t ht => by
      have hd : HasFDerivAt (fun z => φ (t, z))
          ((1 - t) • ContinuousLinearMap.id ℝ ℂ + t • A) 0 :=
        ((hasFDerivAt_id (0 : ℂ)).const_smul (1 - t)).add
          ((G.contDiff.differentiable (by simp) 0).hasFDerivAt.const_smul t)
      rw [hd.fderiv]
      suffices hi : Injective ((1 - t) • ContinuousLinearMap.id ℝ ℂ + t • A) from
        ⟨hi, LinearMap.surjective_of_injective
          (f := (((1 - t) • ContinuousLinearMap.id ℝ ℂ + t • A : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) hi⟩
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have e : A v = v.re • A 1 + v.im • A Complex.I := by
        conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
          simp [Complex.real_smul, Complex.re_add_im]]
        rw [map_add, map_smul, map_smul]
      have hre := congrArg Complex.re hv
      have him := congrArg Complex.im hv
      simp [e, hI] at hre him
      have hpos : ∀ a : ℝ, 0 < a → 0 < (1 - t) + t * a := fun a ha => by
        rcases ht.1.lt_or_eq with h | h
        · nlinarith [mul_pos h ha, ht.2]
        · rw [← h]; norm_num
      have hre' : v.re * ((1 - t) + t * (A 1).re) = 0 := by linarith
      have hv0 : v.re = 0 := (mul_eq_zero.1 hre').resolve_right (hpos _ hA1).ne'
      have him' : v.im * ((1 - t) + t * (A Complex.I).im) = 0 := by
        rw [hv0] at him; linarith
      exact Complex.ext hv0 ((mul_eq_zero.1 him').resolve_right (hpos _ hIim).ne'))
    (fun y => by simp [φ]) Complex.reCLM (fun t ht y hy => by
      obtain ⟨e1, e2⟩ := hVsub y hy
      simp only [φ, Complex.reCLM_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
      refine ⟨fun h => by_contra fun hne => ?_, fun h => by simp [h, e2.2 h]⟩
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : (G y).re < 0 := lt_of_le_of_ne (e1.2 h'.le) fun e => hne (e2.1 e)
        rcases ht.1.lt_or_eq with ht' | ht'
        · nlinarith [mul_neg_of_pos_of_neg ht' this, ht.2]
        · rw [← ht'] at h; linarith
      · have : 0 < (G y).re := not_le.1 fun e => h'.not_ge (e1.1 e)
        rcases ht.1.lt_or_eq with ht' | ht'
        · nlinarith [mul_pos ht' this, ht.2]
        · rw [← ht'] at h; linarith)
  exact ⟨H, hH.mono fun y hy => hy.trans (by simp [φ]), hker, hout⟩

/-- The linear isometries carrying one point of the unit circle to another turn the tangent there
in opposite senses. -/
theorem exists_circle_turns {a b : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1) :
    ∃ L₁ L₂ : ℂ ≃ₗᵢ[ℝ] ℂ, L₁ a = b ∧ L₂ a = b ∧
      ∀ v : ℂ, inner ℝ a v = 0 → L₂ v = -L₁ v := by
  rw [mem_sphere_zero_iff_norm] at ha hb
  have h1 : b * conj a ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, ha, hb]
  have h2 : b * a ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, ha, hb]
  have hn : a.re * a.re + a.im * a.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ha, one_pow]
  let r₁ : Circle := ⟨_, h1⟩
  let r₂ : Circle := ⟨_, h2⟩
  refine ⟨rotation r₁, Complex.conjLIE.trans (rotation r₂), ?_, ?_, fun v hv => ?_⟩
  · rw [rotation_apply]
    show b * conj a * a = b
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    · linear_combination b.re * hn
    · linear_combination b.im * hn
  · rw [LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply]
    show b * a * conj a = b
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    · linear_combination b.re * hn
    · linear_combination b.im * hn
  · rw [LinearIsometryEquiv.trans_apply, rotation_apply, rotation_apply, Complex.conjLIE_apply]
    show b * a * conj v = -(b * conj a * v)
    have hv' : a.re * v.re + a.im * v.im = 0 := by
      simp [Complex.inner] at hv
      linarith
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im]
    · linear_combination (2 * b.re) * hv'
    · linear_combination (2 * b.im) * hv'

namespace SaddlePair

variable {X : SaddlePair} {c : Cut} (hL : X.IsLoop c.chart)
  (hempty : ∀ v ∈ c.chart '' ball 0 1, X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0)
include hL hempty

/-- **The chart of a cancellation.** -/
theorem exists_planeChart : ∃ Ω : ℂ ≃ₘ[ℝ] ℂ, (∀ w : ℂ, ‖w‖ ≤ 3 / 2 → Ω w = X.chart 0 w) ∧
    ∀ w, Ω w ∈ c.chart '' closedBall 0 1 ↔ w ∈ modelDisc := by
  obtain ⟨Λ, -, hfac, hpos⟩ := exists_loop_quotient hL hempty
  obtain ⟨g, hg, hg0, hgb, -, hsign⟩ := exists_branch
  have hgb' : ∀ y, |y| ≤ g y ∧ g y ≤ |y| + 1 / 10 := fun y => ⟨(hgb y).1, (hgb y).2.2⟩
  set T := shearPlane g hg with hT
  obtain ⟨R, hR, hRs⟩ := exists_modelDisc_chart
  set ψ : ℂ ≃ₘ[ℝ] ℂ := c.chart.trans (X.chart 0).symm with hψdef
  have hψ : ∀ (S : Set ℂ) w, w ∈ ψ '' S ↔ X.chart 0 w ∈ c.chart '' S := fun S w =>
    ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, by rw [← e]; exact ((X.chart 0).apply_symm_apply _).symm⟩,
      fun ⟨u, hu, e⟩ => ⟨u, hu, (congrArg (X.chart 0).symm e).trans
        ((X.chart 0).symm_apply_apply w)⟩⟩
  -- both discs are the left half plane in the sheared box
  have hTre : ∀ w, (T w).re = w.re + g w.im := fun w => by simp [hT, shearPlane_apply]
  have hbox : ∀ w : ℂ, ‖w‖ ≤ 2 → (w ∈ modelDisc ↔ (T w).re ≤ 0) ∧
      ((modelSection (1 / 100) w = 0 ∧ w.re ≤ 0) ↔ (T w).re = 0) := fun w hw => by
    obtain ⟨e0, e1⟩ := hsign w (by linarith [(abs_le.1 (Complex.abs_re_le_norm w)).1])
    have hg' : 0 < g w.im := by linarith [(hgb w.im).2.1]
    rw [hTre]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h2 := abs_of_nonpos h.2
      rcases h.1.lt_or_eq with h1 | h1
      · linarith [e1.1 h1]
      · linarith [e0.1 h1]
    · have hr : w.re ≤ 0 := by linarith
      refine ⟨?_, hr⟩
      rcases h.lt_or_eq with h1 | h1
      · exact (e1.2 (by rw [abs_of_nonpos hr]; linarith)).le
      · exact (e0.2 (by rw [abs_of_nonpos hr]; linarith)).le
    · have := e0.1 h.1
      rw [abs_of_nonpos h.2] at this
      linarith
    · have hr : w.re ≤ 0 := by linarith
      exact ⟨e0.2 (by rw [abs_of_nonpos hr]; linarith), hr⟩
  have hboxL : ∀ w : ℂ, ‖w‖ ≤ 2 → (w ∈ ψ '' closedBall 0 1 ↔ (T w).re ≤ 0) ∧
      (w ∈ ψ '' sphere 0 1 ↔ (T w).re = 0) := fun w hw => by
    refine ⟨by rw [hψ, X.chart_mem_loop_iff hL hempty hw, (hbox w hw).1], ?_⟩
    rw [hψ, ← (hbox w hw).2]
    have hv := X.sectionFun_chart_zero hw (1 / 100) (-(1 / 100))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hL.sectionFun_eq_zero _ h, eq_comm, mul_eq_zero, or_iff_right (X.factor_pos 0).ne'] at hv
      exact ⟨hv, ((X.chart_mem_loop_iff hL hempty hw).1 (image_mono sphere_subset_closedBall h)).2⟩
    · obtain ⟨u, hu, hu'⟩ := (X.chart_mem_loop_iff hL hempty hw).2 ⟨h.1.le, h.2⟩
      refine ⟨u, mem_sphere_zero_iff_norm.2 ?_, hu'⟩
      have h2 := hfac (X.chart 0 w)
      rw [hv, h.1, mul_zero, ← hu', c.chart.symm_apply_apply, eq_comm, mul_eq_zero,
        or_iff_left (hpos _ (mem_image_of_mem c.chart hu)).ne', sub_eq_zero] at h2
      exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).1 (by rw [h2]; norm_num)
  set p : ℂ := ((-(1 / 10) : ℝ) : ℂ) with hp
  have hTp : T p = 0 := by simp [hT, hp, shearPlane_apply, hg0]
  have hp2 : ‖p‖ ≤ 2 := by rw [hp, Complex.norm_real]; norm_num
  obtain ⟨a, ha, hap⟩ := (hboxL p hp2).2.2 (by rw [hTp]; rfl)
  have hpm : p ∈ R '' sphere 0 1 := by rw [hRs]; exact (hbox p hp2).2.2 (by rw [hTp]; rfl)
  obtain ⟨b, hb, hbp⟩ := hpm
  obtain ⟨L₁, L₂, hL₁, hL₂, hflip⟩ := exists_circle_turns ha hb
  let k' : (ℂ ≃ₗᵢ[ℝ] ℂ) → ℂ ≃ₘ[ℝ] ℂ := fun L =>
    ψ.symm.trans ((L.toContinuousLinearEquiv.toDiffeomorph).trans R)
  let G : (ℂ ≃ₗᵢ[ℝ] ℂ) → ℂ ≃ₘ[ℝ] ℂ := fun L => T.symm.trans ((k' L).trans T)
  have hk' : ∀ (L : ℂ ≃ₗᵢ[ℝ] ℂ) w,
      (k' L w ∈ modelDisc ↔ w ∈ ψ '' closedBall 0 1) ∧
      ((modelSection (1 / 100) (k' L w) = 0 ∧ (k' L w).re ≤ 0) ↔ w ∈ ψ '' sphere 0 1) := by
    intro L w
    have e : k' L w = R (L (ψ.symm w)) := rfl
    obtain ⟨u, rfl⟩ : ∃ u, ψ u = w := ⟨_, ψ.apply_symm_apply w⟩
    rw [e, ψ.symm_apply_apply, Function.Injective.mem_set_image (f := (ψ : ℂ → ℂ)) ψ.injective,
      Function.Injective.mem_set_image (f := (ψ : ℂ → ℂ)) ψ.injective, ← hR]
    refine ⟨by rw [Function.Injective.mem_set_image (f := (R : ℂ → ℂ)) R.injective]; simp, ?_⟩
    have e2 : ∀ y, (modelSection (1 / 100) y = 0 ∧ y.re ≤ 0) ↔ y ∈ R '' sphere 0 1 := fun y => by
      rw [hRs]; rfl
    rw [e2, Function.Injective.mem_set_image (f := (R : ℂ → ℂ)) R.injective]
    simp
  have hTs0 : T.symm 0 = p := by rw [← hTp, T.symm_apply_apply]
  have hG0 : ∀ L : ℂ ≃ₗᵢ[ℝ] ℂ, L a = b → G L 0 = 0 := fun L hLa => by
    show T (R (L (ψ.symm (T.symm 0)))) = 0
    rw [hTs0, ← hap, ψ.symm_apply_apply, hLa, hbp, hTp]
  have hU : ∀ᶠ v in 𝓝 (0 : ℂ), ‖T.symm v‖ ≤ 2 := by
    have h : ‖T.symm 0‖ < 2 := by rw [hTs0, hp, Complex.norm_real]; norm_num
    exact ((T.symm.continuous.norm.continuousAt).eventually_lt continuousAt_const h).mono
      fun _ h => h.le
  have hGsign : ∀ L : ℂ ≃ₗᵢ[ℝ] ℂ, L a = b →
      ∀ᶠ v in 𝓝 (0 : ℂ), ((G L v).re ≤ 0 ↔ v.re ≤ 0) ∧ ((G L v).re = 0 ↔ v.re = 0) := by
    intro L hLa
    have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖k' L (T.symm v)‖ ≤ 2 := by
      have h : ‖k' L (T.symm 0)‖ < 2 := by
        rw [hTs0, show k' L p = R (L (ψ.symm p)) from rfl, ← hap, ψ.symm_apply_apply, hLa, hbp,
          hp, Complex.norm_real]
        norm_num
      exact (((k' L).continuous.comp T.symm.continuous).norm.continuousAt.eventually_lt
        continuousAt_const h).mono fun _ h => h.le
    filter_upwards [hU, h2] with v hv hv'
    obtain ⟨a1, a2⟩ := hboxL _ hv
    rw [T.apply_symm_apply] at a1 a2
    obtain ⟨b1, b2⟩ := hbox _ hv'
    exact ⟨b1.symm.trans ((hk' L _).1.trans a1), b2.symm.trans ((hk' L _).2.trans a2)⟩
  -- one of the two turns goes forwards
  obtain ⟨L, hLa, hor⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, L a = b ∧
      0 ≤ (fderiv ℝ (G L) 0 Complex.I).im := by
    set B : ℂ → ℂ := fun v => ψ.symm (T.symm v)
    have hB : ContDiff ℝ ∞ B := ψ.symm.contDiff.comp T.symm.contDiff
    have hB0 : B 0 = a := by simp [B, hTs0, ← hap]
    set v₀ := fderiv ℝ B 0 Complex.I
    have hv₀ : inner ℝ a v₀ = 0 := by
      have hlineB : HasDerivAt (fun s : ℝ => B (s • Complex.I)) v₀ 0 :=
        (hB.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq
          (f := fun s : ℝ => s • Complex.I) (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I) (zero_smul ℝ _).symm
      have hsq := hlineB.norm_sq
      have hconst : (fun s : ℝ => ‖B (s • Complex.I)‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
        filter_upwards [((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : ℂ)
          (zero_smul ℝ Complex.I)).eventually hU] with s hs
        obtain ⟨u, hu, hu'⟩ := (hboxL _ hs).2.2 (by rw [T.apply_symm_apply]; simp)
        show ‖ψ.symm (T.symm (s • Complex.I))‖ ^ 2 = 1
        rw [show T.symm (s • Complex.I) = ψ u from hu'.symm, ψ.symm_apply_apply,
          mem_sphere_zero_iff_norm.1 hu, one_pow]
      have h0 := hsq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
      rw [zero_smul, hB0] at h0
      linarith
    set W : ℂ → ℂ := fun u => T (R u)
    have hW : ContDiff ℝ ∞ W := T.contDiff.comp R.contDiff
    have hdG : ∀ L : ℂ ≃ₗᵢ[ℝ] ℂ, L a = b →
        fderiv ℝ (G L) 0 Complex.I = fderiv ℝ W b (L v₀) := fun L hLa => by
      have h : HasFDerivAt (fun v => W (L (B v)))
          ((fderiv ℝ W b).comp
            ((L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).comp (fderiv ℝ B 0))) 0 := by
        have h1 := (L.toContinuousLinearEquiv.hasFDerivAt (x := B 0)).comp (0 : ℂ)
          (hB.differentiable (by simp) 0).hasFDerivAt
        refine HasFDerivAt.comp (0 : ℂ) (g := W) ?_ h1
        rw [show L (B 0) = b by rw [hB0, hLa]]
        exact (hW.differentiable (by simp) b).hasFDerivAt
      rw [show (G L : ℂ → ℂ) = fun v => W (L (B v)) from rfl, h.fderiv]
      rfl
    rcases le_total 0 (fderiv ℝ W b (L₁ v₀)).im with h | h
    · exact ⟨L₁, hL₁, (hdG L₁ hL₁).symm ▸ h⟩
    · refine ⟨L₂, hL₂, ?_⟩
      rw [hdG L₂ hL₂, hflip v₀ hv₀, map_neg, Complex.neg_im]
      linarith
  have hNo : IsOpen (T '' ball 0 2) := T.toHomeomorph.isOpenMap _ isOpen_ball
  have hN0 : (0 : ℂ) ∈ T '' ball 0 2 :=
    ⟨p, mem_ball_zero_iff.2 (by rw [hp, Complex.norm_real]; norm_num), hTp⟩
  obtain ⟨H, hH, hHker, hHout⟩ :=
    exists_halfPlane_germ (G L) hNo hN0 (hG0 L hLa) (hGsign L hLa) hor
  have hbd : Bornology.IsBounded (T '' ball 0 2) :=
    ((isCompact_closedBall (0 : ℂ) 2).image T.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  set k : ℂ ≃ₘ[ℝ] ℂ := (k' L).symm.trans (T.trans (H.trans T.symm)) with hkdef
  have hk : ∀ w, k w ∈ ψ '' closedBall 0 1 ↔ w ∈ modelDisc := fun w => by
    show T.symm (H (T ((k' L).symm w))) ∈ _ ↔ _
    rw [mem_conj_iff T H (U := ball 0 2)
      (fun y hy => (hboxL y (mem_ball_zero_iff.1 hy).le).1) hHout
      (re_nonpos_iff_of_ker H hbd hHout hHker), ← (hk' L _).1, (k' L).apply_symm_apply]
  have hknear : ∀ᶠ v in 𝓝 (0 : ℂ), k (T.symm v) = T.symm v := by
    have ht : Tendsto (fun v => T ((k' L).symm (T.symm v))) (𝓝 0) (𝓝 0) := by
      refine (T.continuous.comp ((k' L).symm.continuous.comp T.symm.continuous)).tendsto' _ _ ?_
      have h := congrArg (G L).symm (hG0 L hLa)
      rw [(G L).symm_apply_apply] at h
      exact h.symm
    filter_upwards [ht.eventually hH] with v hv
    show T.symm (H (T ((k' L).symm (T.symm v)))) = _
    rw [hv]
    show T.symm (T (k' L (T.symm (T ((k' L).symm (T.symm v)))))) = _
    simp
  obtain ⟨δ, hδ, hδk⟩ := Metric.eventually_nhds_iff.1 hknear
  obtain ⟨Q, hQout, hQre, hQsmall⟩ := exists_squeeze_shear hg hgb' hδ
  set σ : ℂ ≃ₘ[ℝ] ℂ := T.trans (Q.trans T.symm) with hσdef
  have hσ1 : ∀ w, σ w ∈ modelDisc ↔ w ∈ modelDisc := mem_conj_iff T Q (U := ball 0 2)
    (fun y hy => (hbox y (mem_ball_zero_iff.1 hy).le).1) hQout hQre
  have hσ2 : ∀ w, σ w ∈ ψ '' closedBall 0 1 ↔ w ∈ ψ '' closedBall 0 1 :=
    mem_conj_iff T Q (U := ball 0 2)
      (fun y hy => (hboxL y (mem_ball_zero_iff.1 hy).le).1) hQout hQre
  refine ⟨(σ.trans (k.trans σ.symm)).trans (X.chart 0), fun w hw => ?_, fun w => ?_⟩
  · show X.chart 0 (σ.symm (k (σ w))) = _
    have e : k (σ w) = σ w := hδk (by
      rw [dist_zero_right]
      exact hQsmall w (mem_closedBall_zero_iff.2 hw))
    rw [e, σ.symm_apply_apply]
  · show X.chart 0 (σ.symm (k (σ w))) ∈ _ ↔ _
    rw [← hψ, ← hσ2, σ.apply_symm_apply, hk, hσ1]

end SaddlePair

end HandleCalculus.Gamma4

end
