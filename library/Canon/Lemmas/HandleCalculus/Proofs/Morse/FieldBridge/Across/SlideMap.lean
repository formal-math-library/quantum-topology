/-
The region of a slide in the tube which is slid over.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Models
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide

/-!
# A slide map with a prescribed planar tube

A bend of the meridian region into a collar, composed with a change of radius and height next to
the unit circle, is an embedding of the square less a disc which carries the planar tube exactly
to a linearly squeezed tube of the circle.  It keeps the meridian region far from the hole.

## Main definitions

* `HandleCalculus.Cerf.radialMap κ`: the change of radius and height;
* `HandleCalculus.Cerf.slideMap T c η μ κ`: the slide map.

## Main results

* `HandleCalculus.Cerf.exists_slideMap_planarTube`: the planar tube can be prescribed;
* `HandleCalculus.Cerf.slideMap_near_or_meridian`: its values;
* `HandleCalculus.Cerf.exists_slideMap_eq_meridianMap`: what it covers of the middle plane.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The scaling of the normal plane of a squeezed collar. -/
def collarScale (μ : ℝ) (z : ℂ) : ℂ := ⟨z.re, μ / 2 * z.im⟩

theorem norm_collarScale_le {μ : ℝ} (hμ : |μ| ≤ 1) (z : ℂ) : ‖collarScale μ z‖ ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  obtain ⟨h1, h2⟩ := abs_le.1 hμ
  simp only [collarScale]
  nlinarith [mul_self_nonneg z.im, mul_nonneg (mul_self_nonneg z.im) (by nlinarith : 0 ≤ 4 - μ * μ)]

/-- The plane map which puts the squeezed normal disc into the bend. -/
def collarCoord (c η μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (Complex.log (1 + ((c * η)⁻¹ : ℝ) •
      unsquash ((c * η) • collarScale μ ⟨z.1, z.2⟩))).re,
    2 / μ * (Complex.log (1 + ((c * η)⁻¹ : ℝ) •
      unsquash ((c * η) • collarScale μ ⟨z.1, z.2⟩))).im)

/-- Near zero the coordinate is smooth, its source is off the origin and its derivative there is
the identity. -/
theorem collarCoord_spec {c η μ : ℝ} (hc : c * η ≠ 0) (hμ : μ ≠ 0) :
    (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ ∞ (collarCoord c η μ) z ∧
      (1 : ℂ) + ((c * η)⁻¹ : ℝ) • unsquash ((c * η) • collarScale μ ⟨z.1, z.2⟩) ≠ 0) ∧
    collarCoord c η μ 0 = (1, 0) ∧
      fderiv ℝ (collarCoord c η μ) 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (((μ / 2 : ℝ) : ℂ) * Complex.I) with hLdef
  have hL : ∀ z : ℝ × ℝ, collarScale μ ⟨z.1, z.2⟩ = L z := fun z => by
    refine Complex.ext ?_ ?_ <;> simp [collarScale, L, mul_comm]
  set w : ℝ × ℝ → ℂ := fun z => 1 + ((c * η)⁻¹ : ℝ) • unsquash ((c * η) • L z)
  have e : collarCoord c η μ = fun z =>
      (Real.exp (Complex.log (w z)).re, 2 / μ * (Complex.log (w z)).im) := funext fun z => by
    simp only [collarCoord, hL, w]
  have hw0 : w 0 = 1 := by simp [w, unsquash]
  have hin : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ‖(c * η) • L z‖ < 1 :=
    (L.continuous.const_smul (c * η)).norm.continuousAt.eventually
      (eventually_lt_nhds (by simp))
  have hws : ∀ z, ‖(c * η) • L z‖ < 1 → ContDiffAt ℝ ∞ w z := fun z hz =>
    contDiffAt_const.add (((contDiffAt_unsquash hz).comp z
      (L.contDiff.const_smul (c * η)).contDiffAt).const_smul _)
  have hslit : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), w z ∈ Complex.slitPlane := by
    refine (hws 0 (by simp)).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [hw0]
    exact Complex.one_mem_slitPlane
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hin, hslit] with z hz hs
    have hlog : ContDiffAt ℝ ∞ (fun z => Complex.log (w z)) z :=
      ContDiffAt.comp (g := Complex.log) z ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
        (hws z hz)
    refine ⟨?_, by rw [hL]; exact Complex.slitPlane_ne_zero hs⟩
    rw [e]
    exact (Real.contDiff_exp.contDiffAt.comp z
      (Complex.reCLM.contDiff.contDiffAt.comp z hlog)).prodMk
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp z hlog))
  · rw [e]
    simp [hw0]
  · have hu : HasFDerivAt unsquash (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
      have hs : HasFDerivAt (fun w : ℂ => (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹)
          (fderiv ℝ (fun w : ℂ => (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) 0) 0 :=
        ((((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by simp)).inv
          (by simp) : ContDiffAt ℝ ∞ _ (0 : ℂ)).differentiableAt (by simp)).hasFDerivAt
      refine (hs.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
      ext w
      simp
    have hwd : HasFDerivAt w L 0 := by
      have h1 := HasFDerivAt.comp (g := unsquash) (f := fun z => (c * η) • L z) (0 : ℝ × ℝ)
        (by simpa using hu) ((L.hasFDerivAt).const_smul (c * η))
      refine ((h1.const_smul (((c * η)⁻¹ : ℝ))).const_add 1).congr_fderiv ?_
      rw [ContinuousLinearMap.id_comp, inv_smul_smul₀ hc]
    have hl : HasFDerivAt (fun z => Complex.log (w z)) L 0 := by
      refine ((((Complex.hasStrictDerivAt_log
        (show w 0 ∈ Complex.slitPlane by rw [hw0]; exact Complex.one_mem_slitPlane)
        ).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (0 : ℝ × ℝ) hwd)).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun z => by simp [hw0]
    rw [e]
    refine ((((Complex.reCLM.hasFDerivAt.comp 0 hl).exp).prodMk
      ((Complex.imCLM.hasFDerivAt.comp 0 hl).const_mul (2 / μ))).congr_fderiv ?_).fderiv
    simp only [comp_apply, hw0, Complex.log_one, map_zero, Real.exp_zero, one_smul]
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_
    · simp [L]
    · simp [L]
      field_simp

/-- A diffeomorphism of the half plane of the radius and the height, about the axis. -/
def radialMap (κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (((κ (‖p.1‖, p.2)).1 / ‖p.1‖) • p.1, (κ (‖p.1‖, p.2)).2)

/-- The diffeomorphism moves only the ball of the radius one quarter about `(1, 0)`. -/
def IsPlanarMove (κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ) : Prop :=
  ∀ p, p ∉ ball ((1 : ℝ), (0 : ℝ)) (1 / 4) → κ p = p

/-- A map which moves only a set keeps it. -/
theorem IsPlanarMove.mem_ball {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ} (hκ : IsPlanarMove κ) {p : ℝ × ℝ}
    (hp : p ∈ ball ((1 : ℝ), (0 : ℝ)) (1 / 4)) : κ p ∈ ball ((1 : ℝ), (0 : ℝ)) (1 / 4) := by
  by_contra h
  have e : κ p = p := κ.injective (hκ _ h)
  exact h (by rw [e]; exact hp)

theorem IsPlanarMove.symm {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ} (hκ : IsPlanarMove κ) :
    IsPlanarMove κ.symm := fun p hp => by
  conv_lhs => rw [← hκ p hp]
  exact κ.symm_apply_apply p

/-- It keeps the half plane and the strip. -/
theorem IsPlanarMove.mem_strip {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ} (hκ : IsPlanarMove κ) {p : ℝ × ℝ}
    (h1 : 0 < p.1) (h2 : |p.2| < 1) :
    0 < (κ p).1 ∧ |(κ p).2| < 1 ∧ ((κ p).1 = p.1 ∨ (κ p).1 < 5 / 4) := by
  by_cases hp : p ∈ ball ((1 : ℝ), (0 : ℝ)) (1 / 4)
  · have h := hκ.mem_ball hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_lt] at h
    exact ⟨by linarith [h.1.1], by linarith [h.2], .inr (by linarith [h.1.2])⟩
  · rw [hκ p hp]
    exact ⟨h1, h2, .inl rfl⟩

variable {κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ}

theorem norm_radialMap (hκ : IsPlanarMove κ) {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    ‖(radialMap κ p).1‖ = (κ (‖p.1‖, p.2)).1 ∧ radialMap κ p ∈ bendRegion ∧
      (radialMap κ p).1.arg = p.1.arg := by
  have hr : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
  obtain ⟨h1, h2, -⟩ := hκ.mem_strip (p := (‖p.1‖, p.2)) hr hp.2
  have hq : 0 < (κ (‖p.1‖, p.2)).1 / ‖p.1‖ := div_pos h1 hr
  refine ⟨?_, ⟨smul_ne_zero hq.ne' hp.1, h2⟩, ?_⟩
  · rw [radialMap, norm_smul, Real.norm_of_nonneg hq.le, div_mul_cancel₀ _ hr.ne']
  · rw [radialMap, Complex.real_smul, Complex.arg_real_mul _ hq]

theorem radialMap_symm_apply (hκ : IsPlanarMove κ) {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    radialMap κ.symm (radialMap κ p) = p := by
  have hr : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
  obtain ⟨h1, -, -⟩ := hκ.mem_strip (p := (‖p.1‖, p.2)) hr hp.2
  obtain ⟨hn, -, -⟩ := norm_radialMap hκ hp
  have e : κ.symm (‖(radialMap κ p).1‖, (radialMap κ p).2) = (‖p.1‖, p.2) := by
    rw [hn]
    exact κ.symm_apply_apply _
  refine Prod.ext ?_ ?_
  swap
  · exact congrArg (fun x : ℝ × ℝ => x.2) e
  show (_ / ‖(radialMap κ p).1‖) • (radialMap κ p).1 = p.1
  rw [show (κ.symm _).1 = ‖p.1‖ from congrArg (fun x : ℝ × ℝ => x.1) e, hn, radialMap, smul_smul,
    div_mul_div_comm, mul_comm ‖p.1‖, div_self (by positivity), one_smul]

theorem contDiffAt_radialMap (κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ) {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    ContDiffAt ℝ ∞ (radialMap κ) p := by
  have hr : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) p := contDiffAt_fst.norm ℝ hp.1
  have hk : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => κ (‖q.1‖, q.2)) p :=
    κ.contMDiff.contDiff.contDiffAt.comp p (hr.prodMk contDiffAt_snd)
  exact ((hk.fst.div hr (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_fst).prodMk hk.snd

theorem radialMap_of_far (hκ : IsPlanarMove κ) {p : ℂ × ℝ} (h : 5 / 4 ≤ ‖p.1‖) :
    radialMap κ p = p := by
  have e : κ (‖p.1‖, p.2) = (‖p.1‖, p.2) := hκ _ fun hb => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hb
    linarith [hb.1.2]
  rw [radialMap, e, div_self (by positivity), one_smul]

/-- The bend after a change of radius and height, in the tube `T`. -/
def slideMap {α : Type*} (T : ℝ × ℂ → α) (c η μ : ℝ) (κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ) (p : ℂ × ℝ) : α :=
  bendMap T 0 1 (c : ℂ) η μ (radialMap κ p)

theorem slideMap_of_far {α : Type*} (T : ℝ × ℂ → α) (c η μ : ℝ) (hκ : IsPlanarMove κ)
    {p : ℂ × ℝ} (h : 9 / 5 ≤ ‖p.1‖) :
    slideMap T c η μ κ p = meridianMap T 0 1 (c : ℂ) μ p := by
  rw [slideMap, radialMap_of_far hκ (le_trans (by norm_num) h),
    bendMap_eq_meridianMap _ _ _ _ _ _ h]

variable {c η μ : ℝ}

/-- The planar tube is carried to the tube squeezed by any small collar scale. -/
theorem exists_slideMap_planarTube (hc : 0 < c) (hη : 0 < η) (hμ : μ ≠ 0) :
    ∃ (κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ) (l : ℝ), IsPlanarMove κ ∧ 0 < l ∧ l ≤ 1 ∧
      ∀ {α : Type*} (T : ℝ × ℂ → α), (∀ t w, T (t + 2 * Real.pi, w) = T (t, w)) → ∀ s w,
        ‖w‖ ≤ 1 → slideMap T c η μ κ (planarTube s w) =
          T (s, unsquash ((c * η * (l / 8)) • collarScale μ (squash w))) := by
  obtain ⟨hev, h0, hd⟩ := collarCoord_spec (mul_pos hc hη).ne' hμ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨l, ⟨κ, hκ, hκU⟩, hl, hlr⟩ := ((exists_planar (hev.mono fun z hz => hz.1) h0 hd).and
    (Ioo_mem_nhdsGT (lt_min one_pos hr))).exists
  rw [lt_min_iff] at hlr
  refine ⟨κ, l, hκ, hl, hlr.1.le, fun T hT s w hw => ?_⟩
  have hbd := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hbd' := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hρ : 0 < 1 + w.re / 8 := by linarith
  have hp : planarTube s w ∈ bendRegion :=
    ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _),
      by show |w.im / 8| < 1; rw [abs_lt]; constructor <;> linarith⟩
  have hn : ‖(planarTube s w).1‖ = 1 + w.re / 8 := by
    simp [planarTube, Complex.norm_real, Real.norm_of_nonneg hρ.le, -Complex.ofReal_add]
  have hin : ((1 + w.re / 8, w.im / 8) : ℝ × ℝ) ∈ ball ((1 : ℝ), (0 : ℝ)) (1 / 4) := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hn', hp', harg⟩ := norm_radialMap (κ := κ) hκ hp
  set z : ℝ × ℝ := (l / 8 * (squash w).re, l / 8 * (squash w).im)
  have hsnd : (planarTube s w).2 = w.im / 8 := rfl
  have hk : κ (‖(planarTube s w).1‖, (planarTube s w).2) = collarCoord c η μ z := by
    rw [hn, hsnd]; exact hκU w hw
  have hrad : (collarCoord c η μ z).1 < 5 / 4 := by
    have := IsPlanarMove.mem_ball (κ := κ) hκ hin
    rw [hκU w hw, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
    linarith [this.1.2]
  have hzr : z ∈ ball (0 : ℝ × ℝ) r := by
    have hs := norm_squash_lt_one w
    have h1 : ∀ t : ℝ, |t| ≤ ‖squash w‖ → |l / 8 * t| < r := fun t ht => by
      rw [abs_mul, abs_of_pos (by linarith : 0 < l / 8)]
      exact (mul_le_of_le_one_right (by linarith) (ht.trans hs.le)).trans_lt (by linarith)
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨h1 _ (Complex.abs_re_le_norm _), h1 _ (Complex.abs_im_le_norm _)⟩
  set W : ℂ := 1 + ((c * η)⁻¹ : ℝ) • unsquash ((c * η) • collarScale μ ⟨z.1, z.2⟩)
  have hW : W ≠ 0 := (hball z hzr).2
  rw [slideMap, bendMap, hn', harg, show (radialMap κ (planarTube s w)).2 =
    (κ (‖(planarTube s w).1‖, (planarTube s w).2)).2 from rfl, hk,
    bend_of_le η μ (le_trans hrad.le (by norm_num))]
  have hexp : ((collarCoord c η μ z).1 : ℂ) *
      Complex.exp ((μ * (collarCoord c η μ z).2 / 2 : ℝ) * Complex.I) = W := by
    rw [show μ * (collarCoord c η μ z).2 / 2 = (Complex.log W).im by
      simp only [collarCoord, W]; field_simp]
    show ((Real.exp (Complex.log W).re : ℝ) : ℂ) * _ = W
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, Complex.exp_log hW]
  rw [hexp]
  have hang : Circle.exp (planarTube s w).1.arg = Circle.exp s := by
    refine Circle.ext ?_
    rw [circleExp_arg hp.1, hn, planarTube, mul_div_assoc, mul_comm, div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.2 hρ.ne'
  rw [apply_add_sign_mul hT (.inl rfl) hang]
  congr 2
  · simp
  have e : (c * η * (l / 8)) • collarScale μ (squash w) = (c * η) • collarScale μ ⟨z.1, z.2⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [collarScale, z] <;> ring
  rw [e]
  simp only [W, add_sub_cancel_left, Complex.real_smul]
  push_cast
  have h1 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h2 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  field_simp

/-- The values of the slide map are near the core or in the meridian region. -/
theorem slideMap_near_or_meridian {α : Type*} (T : ℝ × ℂ → α) {δ : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hη1 : η ≤ 1) (hηδ : 8 * η * c ≤ δ) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0) (hκ : IsPlanarMove κ)
    {p : ℂ × ℝ} (hp : p ∈ slideDomain) :
    (∃ t z, ‖z‖ < δ ∧ slideMap T c η μ κ p = T (t, z)) ∨
      ∃ u : ℂ × ℝ, |u.1.re| < 8 ∧ |u.1.im| < 8 ∧ |u.2| < 1 ∧ u.1 ≠ 0 ∧ ‖u.1‖ < 12 ∧
        slideMap T c η μ κ p = meridianMap T 0 1 (c : ℂ) μ u := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  have hbr : p ∈ bendRegion := ⟨norm_pos_iff.1 (lt_trans (by norm_num) hp0), hp3⟩
  obtain ⟨hn, hq, harg⟩ := norm_radialMap (κ := κ) hκ hbr
  obtain ⟨hr0, hτ, hcase⟩ := hκ.mem_strip (p := (‖p.1‖, p.2)) (norm_pos_iff.2 hbr.1) hbr.2
  set q := radialMap κ p with hqdef
  have hq2 : q.2 = (κ (‖p.1‖, p.2)).2 := rfl
  have hcn : ‖((c : ℝ) : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  rcases norm_bend_lt_or_mem_sector (δ := δ / c) hη hη1
      (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hc]; linarith) hμ hμ0
      (r := ‖q.1‖) (τ := q.2) (norm_pos_iff.2 hq.1) hq.2 with h | ⟨R, θ, hR, hRle, hθ, e⟩
  · exact .inl ⟨_, _, by rw [norm_mul, hcn, mul_comm]; exact (lt_div_iff₀ hc).1 h, rfl⟩
  have hr : 0 < ‖p.1‖ := norm_pos_iff.2 hbr.1
  have hR8 : R ≤ ‖p.1‖ ∨ R < 8 := by
    rcases hRle with h | h
    · rcases hcase with h' | h'
      · exact .inl (h.trans (hn.trans h').le)
      · exact .inr (by linarith [h.trans hn.le])
    · exact .inr h
  set ζ : ℂ := ((R / ‖p.1‖ : ℝ) : ℂ) * p.1
  have hpos : 0 < R / ‖p.1‖ := by positivity
  have hbound : ∀ x, |x| ≤ ‖p.1‖ → |x| < 8 → |R / ‖p.1‖ * x| < 8 := fun x hx hx8 => by
    rw [abs_mul, abs_of_pos hpos, div_mul_eq_mul_div, div_lt_iff₀ hr]
    rcases hR8 with h | h <;> nlinarith [abs_nonneg x]
  have hnζ : ‖ζ‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hr.ne']
  refine .inr ⟨(ζ, θ / μ), by simpa [ζ] using hbound _ (Complex.abs_re_le_norm _) hp1,
    by simpa [ζ] using hbound _ (Complex.abs_im_le_norm _) hp2,
    by rwa [abs_div, div_lt_one (abs_pos.2 hμ0)],
    mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') hbr.1, ?_, ?_⟩
  · show ‖ζ‖ < 12
    rw [hnζ]
    rcases hR8 with h | h
    · have := Complex.normSq_apply p.1
      nlinarith [Complex.sq_norm p.1, sq_abs p.1.re, sq_abs p.1.im, abs_nonneg p.1.re,
        abs_nonneg p.1.im]
    · linarith
  · simp only [slideMap, bendMap, meridianMap, ← hqdef, harg, e, ζ,
      Complex.arg_real_mul _ hpos]
    rw [show (‖((R / ‖p.1‖ : ℝ) : ℂ) * p.1‖ : ℝ) = R from hnζ, mul_div_cancel₀ θ hμ0]

/-- The compact part of the slide domain which covers the middle of the square. -/
def slideCore : Set (ℂ × ℝ) := {p | 3 / 4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 6 ∧ |p.2| ≤ 1 / 2}

theorem isCompact_slideCore : IsCompact slideCore := by
  refine ((isCompact_closedBall (0 : ℂ) 6).prod
    (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  · rintro p ⟨-, h1, h2⟩
    exact ⟨mem_closedBall_zero_iff.2 h1, abs_le.1 h2⟩

theorem slideCore_subset : slideCore ⊆ slideDomain := fun p ⟨h0, h1, h2⟩ =>
  ⟨by linarith, ((Complex.abs_re_le_norm _).trans h1).trans_lt (by norm_num),
    ((Complex.abs_im_le_norm _).trans h1).trans_lt (by norm_num), by linarith⟩

/-- The middle plane of the meridian region off the hole and near it is covered. -/
theorem exists_slideMap_eq_meridianMap {α : Type*} (T : ℝ × ℂ → α) (hκ : IsPlanarMove κ) {u : ℂ × ℝ}
    (hu : u.1 ≠ 0) (hu6 : ‖u.1‖ ≤ 6) (hu2 : u.2 = 0) :
    ∃ p ∈ slideCore, slideMap T c η μ κ p = meridianMap T 0 1 (c : ℂ) μ u := by
  obtain ⟨r, ⟨hr1, hr6⟩, hb⟩ := exists_bend_eq η μ (norm_pos_iff.2 hu)
  have hr6 : r ≤ 6 := hr6.trans (max_le hu6 (by norm_num))
  set q : ℂ × ℝ := ((r / ‖u.1‖) • u.1, 0)
  have hn : 0 < ‖u.1‖ := norm_pos_iff.2 hu
  have hqn : ‖q.1‖ = r := by
    show ‖(r / ‖u.1‖) • u.1‖ = r
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  have hq : q ∈ bendRegion :=
    ⟨norm_pos_iff.1 (by rw [hqn]; linarith), by simp [q]⟩
  obtain ⟨hn', hp, harg⟩ := norm_radialMap (κ := κ.symm) hκ.symm hq
  refine ⟨radialMap κ.symm q, ?_, ?_⟩
  · by_cases hb' : ((‖q.1‖, q.2) : ℝ × ℝ) ∈ ball ((1 : ℝ), (0 : ℝ)) (1 / 4)
    · have h := hκ.symm.mem_ball hb'
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_lt] at h
      exact ⟨by rw [hn']; linarith [h.1.1], by rw [hn']; linarith [h.1.2],
        le_trans h.2.le (by norm_num)⟩
    · have e := hκ.symm _ hb'
      refine ⟨by rw [hn', e]; linarith [hqn], by rw [hn', e]; linarith [hqn], ?_⟩
      rw [show (radialMap κ.symm q).2 = (κ.symm (‖q.1‖, q.2)).2 from rfl, e]
      norm_num [q]
  · have hinv : radialMap κ (radialMap κ.symm q) = q := by
      have h := radialMap_symm_apply hκ.symm hq
      rwa [show κ.symm.symm = κ from rfl] at h
    have hang : q.1.arg = u.1.arg := by
      show ((r / ‖u.1‖) • u.1).arg = _
      rw [Complex.real_smul, Complex.arg_real_mul _ (div_pos (by linarith) hn)]
    rw [slideMap, hinv, bendMap, meridianMap, hang, hqn, show q.2 = (0 : ℝ) from rfl, hb, hu2]
    simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {T : ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- In a tube the slide map is an embedding into the level. -/
theorem slideMap_embedding (hT : IsTubeSystem S fun _ : Fin 1 => T) (hc : 0 < c) (hη : 0 < η)
    (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0) (hκ : IsPlanarMove κ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (slideMap T c η μ κ) slideDomain ∧
      InjOn (slideMap T c η μ κ) slideDomain ∧
      (∀ p ∈ slideDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (slideMap T c η μ κ) p)) ∧
      MapsTo (slideMap T c η μ κ) slideDomain S := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hmem : ∀ p ∈ slideDomain, p ∈ bendRegion ∧ radialMap κ p ∈ bendRegion := fun p hp =>
    ⟨slideDomain_subset_bendRegion hp,
      (norm_radialMap hκ (slideDomain_subset_bendRegion hp)).2.1⟩
  have hb : ∀ p ∈ slideDomain, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞
      (bendMap T 0 1 (c : ℂ) η μ) (radialMap κ p) := fun p hp =>
    (contMDiffOn_bendMap hT (.inl rfl)).contMDiffAt (isOpen_bendRegion.mem_nhds (hmem p hp).2)
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun p hp => ?_, fun p _ => hT.mem 0 _⟩
  · exact ((hb p hp).comp p
      (contDiffAt_radialMap κ (hmem p hp).1).contMDiffAt).contMDiffWithinAt
  · have e := injOn_bendMap hT (.inl rfl) hη hη1 hμ hμ0 hc' (hmem p hp).2 (hmem q hq).2 h
    rw [← radialMap_symm_apply hκ (hmem p hp).1, e, radialMap_symm_apply hκ (hmem q hq).1]
  · show Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (bendMap T 0 1 (c : ℂ) η μ ∘ radialMap κ) p)
    rw [mfderiv_comp p ((hb p hp).mdifferentiableAt (by simp))
      ((contDiffAt_radialMap κ (hmem p hp).1).contMDiffAt.mdifferentiableAt (by simp))]
    refine (injective_mfderiv_bendMap hT (.inl rfl) hη hη1 hμ hμ0 hc' (hmem p hp).2).comp
      (f := mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (radialMap κ) p) ?_
    rw [mfderiv_eq_fderiv]
    refine injective_fderiv_of_leftInverse (K := radialMap κ.symm)
      ((contDiffAt_radialMap κ.symm (hmem p hp).2).differentiableAt (by simp))
      ((contDiffAt_radialMap κ (hmem p hp).1).differentiableAt (by simp)) ?_
    filter_upwards [isOpen_bendRegion.mem_nhds (hmem p hp).1] with q hq
    exact radialMap_symm_apply hκ hq

end HandleCalculus.Cerf

end
