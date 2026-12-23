/-
A slide read in a chart of the capped surface about the centre of a disc.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Slides read about a centre

Let a chart of the capped surface have the centre of a disc as its origin, show one arc as the
line at height two, and let the second system show the profile of a slide in its place, the
systems agreeing outside.  A germ supported near the origin turns the chart into the chart of the
disc, and a radial squeeze then continues it across the circle: one arc slides over the circle.

## Main results

* `FloerTheory.BorderedUniqueness.isArcOverCircle_of_chart`: the slide.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Polar

/-- Near a point other than zero there is a smooth angle, measured in turns. -/
theorem exists_capAngle {w : ℂ} (hw : w ≠ 0) :
    ∃ t : ℂ → ℝ, ContDiffAt ℝ ∞ t w ∧ ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ capPolar (t z, ‖z‖) = z := by
  refine ⟨fun z => ((Complex.log (z / w)).im + Complex.arg w) / (2 * Real.pi), ?_, ?_⟩
  · have hlog : ContDiffAt ℝ ∞ Complex.log (w / w) := by
      refine ((analyticAt_clog ?_).contDiffAt).restrict_scalars ℝ
      rw [div_self hw]
      exact Complex.one_mem_slitPlane
    exact ((Complex.imCLM.contDiff.contDiffAt.comp w
      (ContDiffAt.comp (f := fun z => z / w) w hlog (contDiffAt_id.div_const w))).add
        contDiffAt_const).div_const _
  · filter_upwards [eventually_ne_nhds hw] with z hz
    refine ⟨hz, ?_⟩
    rw [capPolar, Complex.log_im, mul_div_cancel₀ _ (by positivity)]
    push_cast
    rw [add_mul, Complex.exp_add, ← div_mul_cancel₀ z hw, mul_div_cancel_right₀ _ hw, norm_mul,
      Complex.ofReal_mul, mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I,
      Complex.norm_mul_exp_arg_mul_I]

/-- Equal points in polar coordinates off zero differ by whole turns. -/
theorem exists_int_of_capPolar_eq {t t' r : ℝ} (hr : r ≠ 0)
    (h : capPolar (t, r) = capPolar (t', r)) : ∃ m : ℤ, t = t' + m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h)
  refine ⟨m, ?_⟩
  have hi := congrArg Complex.im hm
  simp at hi
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hi)

/-- Polar coordinates are smooth. -/
theorem contDiff_capPolar : ContDiff ℝ ∞ capPolar := by
  show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
    (q.2 : ℂ) * Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
    (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {γ : Fin n → Circle → X}
  (C : Capping γ)

/-- The point of a band over the direction of a point of the plane at a height that depends
smoothly on the point: smooth, and immersive where the height sees the distance from zero. -/
theorem injective_mfderiv_bandTurn [IsManifold 𝓘(ℝ, ℂ) ∞ X] (i : Fin n) (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s c : ℝ)
    (hs : s ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z => C.band i (Complex.arg (L z) / (2 * Real.pi), s * (‖z‖ - c))) z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z => C.band i (Complex.arg (L z) / (2 * Real.pi), s * (‖z‖ - c))) z) := by
  have hLz : L z ≠ 0 := fun h => hz (L.injective (h.trans (map_zero L).symm))
  obtain ⟨t, ht, htz⟩ := exists_capAngle hLz
  set q : ℂ → ℝ × ℝ := fun y => (t (L y), s * (‖y‖ - c))
  have hq : ContDiffAt ℝ ∞ q z := (ht.comp z L.toContinuousLinearEquiv.contDiff.contDiffAt).prodMk
    (contDiffAt_const.mul ((contDiffAt_norm ℝ hz).sub contDiffAt_const))
  have hev : ∀ᶠ y in 𝓝 z, C.band i (Complex.arg (L y) / (2 * Real.pi), s * (‖y‖ - c)) =
      C.band i (q y) := by
    filter_upwards [L.continuous.continuousAt.eventually htz] with y hy
    obtain ⟨m, hm⟩ := exists_int_of_capPolar_eq (t := t (L y))
      (t' := Complex.arg (L y) / (2 * Real.pi)) (norm_ne_zero_iff.2 hy.1)
      (hy.2.trans capPolar_arg.symm)
    show _ = C.band i (t (L y), s * (‖y‖ - c))
    rw [hm, C.band_add_int]
  have hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (C.band i ∘ q) z :=
    (C.contMDiff_band i _).comp z hq.contMDiffAt
  refine ⟨hb.congr_of_eventuallyEq hev, ?_⟩
  rw [(show (fun y => C.band i (Complex.arg (L y) / (2 * Real.pi), s * (‖y‖ - c))) =ᶠ[𝓝 z]
      C.band i ∘ q from hev).mfderiv_eq,
    mfderiv_comp z ((C.contMDiff_band i).mdifferentiableAt (by simp))
      (hq.contMDiffAt.mdifferentiableAt (by simp))]
  refine (C.injective_mfderiv_band i _).comp ?_
  -- polar coordinates undo the angle and the distance
  set P : ℝ × ℝ → ℂ := fun p => L.symm (capPolar (p.1, p.2 / s + c))
  have hP : ContDiff ℝ ∞ P := L.symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_capPolar.comp (contDiff_fst.prodMk ((contDiff_snd.div_const _).add contDiff_const)))
  have hPq : P ∘ q =ᶠ[𝓝 z] id := by
    filter_upwards [L.continuous.continuousAt.eventually htz] with y hy
    show L.symm (capPolar (t (L y), s * (‖y‖ - c) / s + c)) = y
    rw [mul_div_cancel_left₀ _ hs, sub_add_cancel, ← L.norm_map y, hy.2, L.symm_apply_apply]
  have hd := hPq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (hP.differentiable (by simp) _) (hq.differentiableAt (by simp)),
    fderiv_id] at hd
  rw [mfderiv_eq_fderiv]
  intro v w hvw
  have h1 := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hd
  have h2 := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) hd
  exact h1.symm.trans ((congrArg _ hvw).trans h2)

end Polar

/-- A radial map with increasing profile has injective differential off zero. -/
theorem injective_fderiv_radial {σ : ℝ → ℝ} {σ' : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hσ : HasDerivAt σ σ' ‖z‖) (hσ0 : σ ‖z‖ ≠ 0) (hσ' : σ' ≠ 0) :
    Injective (fderiv ℝ (fun y : ℂ => (σ ‖y‖ / ‖y‖) • y) z) := by
  have hs : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : HasFDerivAt (fun y : ℂ => ‖y‖) ((‖z‖⁻¹) • innerSL ℝ z) z := by
    have h1 := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (pow_ne_zero 2 hs.ne')
    rw [show (fun y : ℂ => √(‖y‖ ^ 2)) = fun y => ‖y‖ from
      funext fun y => Real.sqrt_sq (norm_nonneg y)] at h1
    refine h1.congr_fderiv ?_
    rw [Real.sqrt_sq hs.le]
    ext v
    simp
    field_simp
  have hφ : HasDerivAt (fun s => σ s / s) ((σ' * ‖z‖ - σ ‖z‖) / ‖z‖ ^ 2) ‖z‖ :=
    (hσ.div (hasDerivAt_id ‖z‖) hs.ne').congr_deriv (by simp)
  have hder : HasFDerivAt (fun y : ℂ => (σ ‖y‖ / ‖y‖) • y) _ z :=
    (hφ.comp_hasFDerivAt z hn).smul (hasFDerivAt_id (𝕜 := ℝ) z)
  rw [hder.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, smul_eq_mul] at hv
  -- the kernel lies along the ray, where the profile increases
  set a := σ ‖z‖ / ‖z‖ with ha
  set b := (σ' * ‖z‖ - σ ‖z‖) / ‖z‖ ^ 2 * (‖z‖⁻¹ * ⟪z, v⟫) with hb
  have ha0 : a ≠ 0 := div_ne_zero hσ0 hs.ne'
  have hv' : v = (-(b / a)) • z := by
    have e := congrArg (fun u : ℂ => a⁻¹ • u) hv
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_zero] at e
    rw [neg_smul, eq_neg_iff_add_eq_zero, div_eq_inv_mul]
    exact e
  set μ := -(b / a) with hμ
  have hzz : ⟪z, v⟫ = μ * ‖z‖ ^ 2 := by
    rw [hv', real_inner_smul_right, real_inner_self_eq_norm_sq]
  have key : μ * σ' = 0 := by
    have hab : μ * a + b = 0 := by rw [hμ, neg_mul, div_mul_cancel₀ _ ha0, neg_add_cancel]
    rw [hb, hzz, ha] at hab
    clear_value μ a b
    field_simp at hab
    exact mul_left_cancel₀ hs.ne' (by linear_combination hab)
  rw [hv', (mul_eq_zero.1 key).resolve_right hσ', zero_smul]

/-- The profile of the squeeze: it moves the radii just above one to those just above zero. -/
private def squeeze (r : ℝ) : ℝ :=
  r - 1 + Real.smoothTransition ((r - 11 / 10) * (5 / 2))

private theorem hasDerivAt_squeeze (r : ℝ) :
    ∃ d, 1 ≤ d ∧ HasDerivAt squeeze d r := by
  have hd : DifferentiableAt ℝ (fun r => Real.smoothTransition ((r - 11 / 10) * (5 / 2))) r :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).comp r
      ((differentiableAt_id.sub_const _).mul_const _)
  refine ⟨1 + deriv (fun r => Real.smoothTransition ((r - 11 / 10) * (5 / 2))) r,
    le_add_of_nonneg_right (Monotone.deriv_nonneg fun a b h => ?_),
    ((hasDerivAt_id r).sub_const 1).add hd.hasDerivAt⟩
  exact Real.smoothTransition.monotone (by linarith)

private theorem strictMono_squeeze : StrictMono squeeze := fun a b h =>
  add_lt_add_of_lt_of_le (by linarith) (Real.smoothTransition.monotone (by linarith))

private theorem squeeze_of_le {r : ℝ} (h : r ≤ 11 / 10) : squeeze r = r - 1 := by
  rw [squeeze, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

private theorem squeeze_of_ge {r : ℝ} (h : 3 / 2 ≤ r) : squeeze r = r := by
  rw [squeeze, Real.smoothTransition.one_of_one_le (by linarith), sub_add_cancel]

private theorem squeeze_pos {r : ℝ} (h : 1 < r) : 0 < squeeze r := by
  simpa [squeeze_of_le (r := 1) (by norm_num)] using strictMono_squeeze h

/-- The line at height two and the profile stay away from the middle. -/
theorem three_halves_le_norm {z : ℂ} (h : z.im = 2 ∨ z.im = slideProfile z.re) : 3 / 2 ≤ ‖z‖ := by
  rcases h with h | h
  · have := Complex.abs_im_le_norm z
    rw [h] at this
    norm_num at this
    linarith
  · rcases le_or_gt (3 / 2) |z.re| with hx | hx
    · exact hx.trans (Complex.abs_re_le_norm z)
    · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      refine le_trans ?_ (Complex.abs_im_le_norm z)
      rw [h, slideProfile, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **A slide about a centre.** -/
theorem isArcOverCircle_of_chart {A A' : AlphaSystem H} (C : Capping A.2.alpha)
    (hA' : A'.2.alpha = A.2.alpha) (i : Fin (2 * k)) (l : Fin H.alphaCount × Bool) {V : Set ℂ}
    (hV : IsOpen V) (h4 : closedBall 0 4 ⊆ V) {κ : ℂ → C.Surface}
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ V) (hinj : InjOn κ V)
    (hd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z)) (h0 : κ 0 = C.centre l)
    (hQ : ∀ p, p ≠ l → C.centre p ∉ κ '' closedBall 0 4)
    (hp : C.incl H.puncture ∉ κ '' closedBall 0 4)
    (hothers : ∀ i', i' ≠ i → range (A.2.arc i') = range (A'.2.arc i') ∧
      Disjoint (κ '' closedBall 0 4) (C.incl '' range (A'.2.arc i')))
    (hline : C.incl '' range (A.2.arc i) ∩ κ '' closedBall 0 4 =
      κ '' (closedBall 0 4 ∩ {z | z.im = 2}))
    (hprof : C.incl '' range (A'.2.arc i) ∩ κ '' closedBall 0 4 =
      κ '' (closedBall 0 4 ∩ {z | z.im = slideProfile z.re}))
    (hout : C.incl '' range (A'.2.arc i) \ κ '' closedBall 0 4 =
      C.incl '' range (A.2.arc i) \ κ '' closedBall 0 4) :
    IsArcOverCircle A A' := by
  classical
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : Nonempty H.Surface := ⟨H.puncture⟩
  have h0V : (0 : ℂ) ∈ V := h4 (mem_closedBall_self (by norm_num))
  have hbij : ∀ z ∈ V, Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z) := fun z hz =>
    ⟨hd z hz, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ z).toLinearMap) rfl).1 (hd z hz)⟩
  have hκo : ∀ {W : Set ℂ}, IsOpen W → W ⊆ V → IsOpen (κ '' W) := fun hW hWV =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hW fun z hz =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        ((eventually_mem_nhds_iff.2 (hV.mem_nhds (hWV hz))).mono fun _ hy => hκ.contMDiffAt hy)
        (hbij z (hWV hz))
  -- the germ which turns the chart into the disc
  set G₀ : ℂ → ℂ := fun z => invFunOn κ V (C.cap l z)
  set W : Set ℂ := C.cap l ⁻¹' (κ '' V)
  have hW : IsOpen W := (hκo hV subset_rfl).preimage (C.contMDiff_cap l).continuous
  have h0W : (0 : ℂ) ∈ W := ⟨0, h0V, h0⟩
  have hG₀ : ∀ z ∈ W, κ (G₀ z) = C.cap l z := fun z hz => invFunOn_eq hz
  have hG₀s : ContDiffOn ℝ ∞ G₀ W := by
    refine contMDiffOn_iff_contDiffOn.1 fun z hz => ?_
    obtain ⟨y, hy, hyz⟩ := hz
    have h := (Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hy
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        ((eventually_mem_nhds_iff.2 (hV.mem_nhds hy)).mono fun _ hy => hκ.contMDiffAt hy)
        (hbij y hy))).contMDiffAt
    rw [hyz] at h
    exact (h.comp z (C.contMDiff_cap l z)).contMDiffWithinAt
  have hG₀0 : G₀ 0 = 0 := by
    show invFunOn κ V (C.centre l) = 0
    rw [← h0]
    exact hinj.leftInvOn_invFunOn h0V
  have hdet₀ : (fderiv ℝ G₀ 0).det ≠ 0 := by
    intro hdet
    have h1 := mfderiv_comp (0 : ℂ) (g := κ)
      ((hκ.contMDiffAt (hV.mem_nhds (hG₀0.symm ▸ h0V))).mdifferentiableAt (by simp))
      ((hG₀s.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).mdifferentiableAt
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := κ ∘ G₀) (f := C.cap l)
      ((hW.eventually_mem h0W).mono fun z hz => hG₀ z hz), mfderiv_eq_fderiv] at h1
    have hinjG : Injective (fderiv ℝ G₀ 0) := fun v w h => C.injective_mfderiv_cap l 0 (by
      rw [h1]
      exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (G₀ 0)) h)
    exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2 ⟨hinjG,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ G₀ 0).toLinearMap) rfl).1 hinjG⟩)).ne_zero hdet
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
      0 < (fderiv ℝ G₀ 0).det * LinearMap.det (L.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rcases hdet₀.lt_or_gt with h | h
    · exact ⟨Complex.conjLIE, by rw [Complex.det_conjLIE]; linarith⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, by simpa using h⟩
  have hdetG : 0 < (fderiv ℝ (G₀ ∘ L) 0).det := by
    have hG₀d : DifferentiableAt ℝ G₀ (L 0) := by
      rw [map_zero]
      exact (hG₀s.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
    rw [fderiv_comp (0 : ℂ) hG₀d L.toContinuousLinearEquiv.differentiableAt, map_zero,
      show fderiv ℝ L 0 = (L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) from
        L.toContinuousLinearEquiv.fderiv]
    exact hL.trans_eq (LinearMap.det_comp _ _).symm
  obtain ⟨Θ, hΘ, -, hΘG⟩ := Manifold.exists_supportedFamily_germ
    (G := G₀ ∘ L) (hW.preimage L.continuous) (by simpa using h0W)
    (hG₀s.comp L.toContinuousLinearEquiv.contDiff.contDiffOn fun z hz => hz)
    (by simp [hG₀0]) hdetG (one_half_pos (α := ℝ))
  set h : ℂ → ℂ := Θ 1
  have hhfix : ∀ {z : ℂ}, 1 / 2 ≤ ‖z‖ → h z = z := fun hz =>
    hΘ.eq_of_notMem 1 fun hb => (mem_ball_zero_iff.1 hb).not_ge hz
  have hhle : ∀ {z : ℂ} {a : ℝ}, 1 / 2 ≤ a → ‖z‖ ≤ a → ‖h z‖ ≤ a := fun {z a} ha hza => by
    rcases le_or_gt (1 / 2) ‖z‖ with hz | hz
    · rwa [hhfix hz]
    · exact ((mem_ball_zero_iff.1 (hΘ.mapsTo 1 (mem_ball_zero_iff.2 hz))).le).trans ha
  obtain ⟨ε₀, hε₀, hball⟩ : ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε →
      κ (h z) = C.cap l (L z) := by
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
      (hΘG.and ((hW.preimage L.continuous).eventually_mem (by simpa using h0W)))
    exact ⟨ε, hε, fun z hz => by
      obtain ⟨h1, h2⟩ := hsub (show dist z 0 < ε by simpa using hz)
      show κ (Θ 1 z) = _
      rw [show Θ 1 z = G₀ (L z) from h1]; exact hG₀ _ h2⟩
  -- a margin free of the other centres
  have hcen : ∀ p, p ≠ l → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      closedBall (0 : ℂ) (4 + δ) ⊆ V ∧ C.centre p ∉ κ '' closedBall 0 (4 + δ) := by
    intro p hp'
    have hO : IsOpen (V ∩ κ ⁻¹' {C.centre p}ᶜ) :=
      hκ.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
    obtain ⟨δ₀, hδ₀, hsub⟩ := (isCompact_closedBall (0 : ℂ) 4).exists_cthickening_subset_open hO
      fun z hz => ⟨h4 hz, fun e => hQ p hp' ⟨z, hz, e⟩⟩
    rw [cthickening_closedBall hδ₀.le (by norm_num)] at hsub
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    have hb : closedBall (0 : ℂ) (4 + δ) ⊆ V ∩ κ ⁻¹' {C.centre p}ᶜ :=
      (closedBall_subset_closedBall (by linarith [hδ.2])).trans hsub
    exact ⟨fun z hz => (hb hz).1, fun ⟨z, hz, e⟩ => (hb hz).2 e⟩
  obtain ⟨δ, ⟨hδ1, hδ⟩, hδcen⟩ : ∃ δ, (δ ∈ Ioo (0 : ℝ) 1 ∧ closedBall (0 : ℂ) (4 + δ) ⊆ V) ∧
      ∀ p, p ≠ l → C.centre p ∉ κ '' closedBall 0 (4 + δ) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), closedBall (0 : ℂ) (4 + δ) ⊆ V := by
      obtain ⟨δ₀, hδ₀, hsub⟩ := (isCompact_closedBall (0 : ℂ) 4).exists_cthickening_subset_open hV h4
      rw [cthickening_closedBall hδ₀.le (by norm_num)] at hsub
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      exact (closedBall_subset_closedBall (by linarith [hδ.2])).trans hsub
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p, p ≠ l →
        C.centre p ∉ κ '' closedBall 0 (4 + δ) :=
      eventually_all.2 fun p => by
        by_cases hp' : p = l
        · exact Eventually.of_forall fun _ h => absurd hp' h
        · exact (hcen p hp').mono fun _ h _ => h.2
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨δ, hδ⟩ := (h3.and (h1.and h2)).exists
    exact ⟨δ, ⟨hδ.1, hδ.2.1⟩, hδ.2.2⟩
  set K : Set C.Surface := κ '' closedBall 0 (4 + δ) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hκ.continuousOn.mono hδ)
  obtain ⟨ε₁, hε₁, hfar⟩ : ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → C.cap (l.1, !l.2) z ∉ K := by
    have hne : (l.1, !l.2) ≠ l := fun e => by simpa using congrArg Prod.snd e
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
      (((C.contMDiff_cap (l.1, !l.2)).continuous.continuousAt).eventually
        (hKc.isClosed.isOpen_compl.mem_nhds
          (show C.cap (l.1, !l.2) 0 ∈ Kᶜ from hδcen _ hne)))
    exact ⟨ε, hε, fun z hz => hsub (show dist z 0 < ε by simpa using hz)⟩
  -- the squeeze
  set R : ℂ → ℂ := fun z => (squeeze ‖z‖ / ‖z‖) • z with hR
  have hRn : ∀ {z : ℂ}, 1 < ‖z‖ → ‖R z‖ = squeeze ‖z‖ := fun {z} hz => by
    rw [hR]
    simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (squeeze_pos hz) (one_pos.trans hz)),
      div_mul_cancel₀ _ (one_pos.trans hz).ne']
  have hRfix : ∀ {z : ℂ}, 3 / 2 ≤ ‖z‖ → R z = z := fun {z} hz => by
    simp only [hR, squeeze_of_ge hz, div_self (show ‖z‖ ≠ 0 by linarith), one_smul]
  have hRfar : ∀ {z : ℂ}, 1 < ‖z‖ → 3 / 2 ≤ ‖R z‖ → 3 / 2 ≤ ‖z‖ := fun {z} hz hge => by
    by_contra hlt
    have := strictMono_squeeze (lt_of_not_ge hlt)
    rw [squeeze_of_ge le_rfl, ← hRn hz] at this
    linarith
  have hRinj : ∀ {z z' : ℂ}, 1 < ‖z‖ → 1 < ‖z'‖ → R z = R z' → z = z' := fun {z z'} hz hz' e => by
    have hn : ‖z‖ = ‖z'‖ := strictMono_squeeze.injective (by rw [← hRn hz, ← hRn hz', e])
    simp only [hR] at e
    rw [← hn] at e
    exact smul_right_injective ℂ (div_pos (squeeze_pos hz) (one_pos.trans hz)).ne' e
  have hRle : ∀ {z : ℂ} {a : ℝ}, 3 / 2 ≤ a → 1 < ‖z‖ → ‖z‖ ≤ a → ‖R z‖ ≤ a := fun ha hz hza => by
    rw [hRn hz]
    exact (strictMono_squeeze.monotone hza).trans_eq (squeeze_of_ge ha)
  have hout' : ∀ {z : ℂ}, 1 < ‖z‖ → ‖z‖ ≤ 4 + δ → h (R z) ∈ closedBall (0 : ℂ) (4 + δ) ∧
      κ (h (R z)) ∉ range C.centre := fun {z} hz hz4 => by
    have hmem : h (R z) ∈ closedBall (0 : ℂ) (4 + δ) := mem_closedBall_zero_iff.2
      (hhle (by linarith [hδ1.1]) (hRle (by linarith [hδ1.1]) hz hz4))
    refine ⟨hmem, ?_⟩
    rintro ⟨p, hp'⟩
    by_cases hpl : p = l
    · subst hpl
      have h1 : κ (h (R z)) = κ (h 0) := by
        rw [← hp', hball 0 (by simpa using hε₀), map_zero]
        rfl
      have h2 := hinj (hδ hmem) (hδ (mem_closedBall_zero_iff.2 (hhle (by linarith [hδ1.1])
        (by rw [norm_zero]; linarith [hδ1.1])))) h1
      have h3 := congrArg norm ((hΘ.bijective 1).1 h2)
      rw [hRn hz, norm_zero] at h3
      exact (squeeze_pos hz).ne' h3
    · exact hδcen p hpl ⟨_, hmem, hp'.symm⟩
  -- the annulus
  set sgn : ℝ := bif l.2 then 1 else -1 with hsgn
  have hsgn0 : sgn ≠ 0 := by cases hl : l.2 <;> simp [hsgn, hl]
  set F : ℂ → H.Surface := fun z =>
    C.band l.1 (Complex.arg (L z) / (2 * Real.pi), sgn * (‖z‖ - 1))
  set g : ℂ → H.Surface := fun z => if 1 < ‖z‖ then capBack C (κ (h (R z))) else F z with hg
  set ε : ℝ := min (min ε₀ ε₁) (1 / 10)
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hεle : ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ 1 / 10 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  set U : Set ℂ := {z | ‖z‖ ∈ Ioo (1 - ε) (4 + δ)}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hUann : slideAnnulus ⊆ U := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, hδ1.1]⟩
  have hU0 : ∀ {z : ℂ}, z ∈ U → z ≠ 0 := fun {z} hz e => by
    rw [e, mem_ofPred_eq, norm_zero] at hz; linarith [hz.1, hεle.2.2]
  have hFincl : ∀ {z : ℂ}, 1 < ‖z‖ → ‖z‖ < 1 + ε → κ (h (R z)) = C.incl (F z) := fun {z} hz hz1 => by
    have hr : 0 < ‖z‖ - 1 := by linarith
    have hRz : R z = ((‖z‖ - 1) / ‖z‖) • z := by
      simp only [hR, squeeze_of_le (r := ‖z‖) (by linarith [hεle.2.2])]
    rw [hball _ (by rw [hRn hz, squeeze_of_le (by linarith [hεle.2.2])]; linarith [hεle.1])]
    have hF : F z = C.band l.1 (Complex.arg (L z) / (2 * Real.pi),
        bif l.2 then ‖z‖ - 1 else -(‖z‖ - 1)) := by
      cases hl : l.2 <;> simp [F, hsgn, hl]
    rw [hF, C.incl_band l.1 l.2 _ _ hr]
    congr 1
    rw [hRz, LinearIsometryEquiv.map_smul]
    have := capPolar_arg (z := L z)
    rw [L.norm_map] at this
    conv_lhs => rw [← this]
    simp only [capPolar, Complex.real_smul]
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast (one_pos.trans hz).ne')]
  have hFnot : ∀ {z : ℂ}, ‖z‖ ≠ 1 → F z ∉ ⋃ l, range (A.2.alpha l) := fun hz =>
    C.band_notMem _ (mul_ne_zero hsgn0 (sub_ne_zero.2 hz))
  have hgF : ∀ {z : ℂ}, z ∈ U → ‖z‖ < 1 + ε → g z = F z := fun {z} hz hz1 => by
    by_cases h1 : 1 < ‖z‖
    · simp only [hg, if_pos h1, hFincl h1 hz1, capBack_incl C (hFnot h1.ne')]
    · simp only [hg, if_neg h1]
  have hgout : ∀ {z : ℂ}, 1 < ‖z‖ → g z = capBack C (κ (h (R z))) := fun hz => by simp [hg, hz]
  have hgincl : ∀ {z : ℂ}, 1 < ‖z‖ → ‖z‖ ≤ 4 + δ →
      g z ∉ (⋃ l, range (A.2.alpha l)) ∧ C.incl (g z) = κ (h (R z)) := fun hz hz4 => by
    rw [hgout hz]; exact capBack_spec C (hout' hz hz4).2
  have hhs : ContDiff ℝ ∞ h := hΘ.contDiff 1
  have hRs : ∀ {z : ℂ}, z ≠ 0 → ContDiffAt ℝ ∞ R z := fun hz =>
    (((((contDiff_id.sub contDiff_const).add (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const))).contDiffAt).comp _
        (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  have hgs : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) := fun z hz => by
    by_cases h1 : ‖z‖ < 1 + ε
    · have hev : g =ᶠ[𝓝 z] F := by
        filter_upwards [hU.mem_nhds hz, (continuous_norm.tendsto z).eventually
          (Iio_mem_nhds h1)] with y hy hy1 using hgF hy hy1
      obtain ⟨hF1, hF2⟩ := injective_mfderiv_bandTurn C l.1 L sgn 1 hsgn0 (hU0 hz)
      exact ⟨hF1.congr_of_eventuallyEq hev,
        (hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))) ▸ hF2⟩
    · have hz1 : 1 < ‖z‖ := by linarith
      have hev : g =ᶠ[𝓝 z] capBack C ∘ (κ ∘ (h ∘ R)) :=
        ((continuous_norm.tendsto z).eventually (Ioi_mem_nhds hz1)).mono fun y hy => hgout hy
      obtain ⟨hm, hc⟩ := hout' hz1 hz.2.le
      have hin : ContDiffAt ℝ ∞ (h ∘ R) z := hhs.contDiffAt.comp z (hRs (hU0 hz))
      have hκd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (h (R z)) :=
        (hκ.contMDiffAt (hV.mem_nhds (hδ hm))).mdifferentiableAt (by simp)
      have hκc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (κ ∘ (h ∘ R)) z :=
        ContMDiffAt.comp (g := κ) z (hκ.contMDiffAt (hV.mem_nhds (hδ hm))) hin.contMDiffAt
      refine ⟨((contMDiffAt_capBack C hc).comp z hκc).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp (g := capBack C) z
          ((contMDiffAt_capBack C hc).mdifferentiableAt (by simp))
          (hκc.mdifferentiableAt (by simp)),
        mfderiv_comp (g := κ) z hκd (hin.contMDiffAt.mdifferentiableAt (by simp))]
      refine (bijective_mfderiv_capBack C hc).1.comp ((hd _ (hδ hm)).comp ?_)
      rw [mfderiv_eq_fderiv, fderiv_comp z (hhs.differentiable (by simp) _)
        ((hRs (hU0 hz)).differentiableAt (by simp))]
      obtain ⟨d, hd1, hd2⟩ := hasDerivAt_squeeze ‖z‖
      exact (hΘ.bijective_fderiv 1 _).1.comp
        (injective_fderiv_radial (hU0 hz) hd2 (squeeze_pos hz1).ne' (by linarith))
  have hginj : InjOn g U := by
    -- an inner point has the coordinates of the band
    have hin : ∀ z ∈ U, ‖z‖ < 1 + ε → ∀ y ∈ U, g z = g y → z = y := by
      intro z hz hz1 y hy e
      by_cases hy1 : ‖y‖ < 1 + ε
      · rw [hgF hz hz1, hgF hy hy1] at e
        obtain ⟨hr, m, hm⟩ := C.injective_mod_band _ _ _ e
        have hn : ‖z‖ = ‖y‖ := by
          have := mul_left_cancel₀ hsgn0 hr
          linarith
        refine L.injective ?_
        rw [← capPolar_arg (z := L z), ← capPolar_arg (z := L y), L.norm_map, L.norm_map, hn]
        simp only at hm
        simp only [capPolar, hm]
        congr 1
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
        push_cast
        ring
      · exfalso
        have hy2 : 1 < ‖y‖ := by linarith
        obtain ⟨hyc, hyi⟩ := hgincl hy2 hy.2.le
        rcases lt_trichotomy ‖z‖ 1 with hzn | hzn | hzn
        · -- the other side stays out of the chart
          have hF : F z = C.band l.1 (Complex.arg (L z) / (2 * Real.pi),
              bif !l.2 then 1 - ‖z‖ else -(1 - ‖z‖)) := by
            cases hl : l.2 <;> simp [F, hsgn, hl]
          have hzi := C.incl_band l.1 (!l.2) (Complex.arg (L z) / (2 * Real.pi)) (1 - ‖z‖)
            (by linarith)
          rw [← hF, ← hgF hz hz1, e, hyi] at hzi
          refine hfar _ ?_ (hzi ▸ mem_image_of_mem κ (hout' hy2 hy.2.le).1)
          rw [norm_capPolar, abs_of_pos (by linarith)]
          linarith [hz.1, hεle.2.1]
        · exact hyc (e ▸ (hgF hz hz1).symm ▸ mem_iUnion.2
            ⟨l.1, (C.band_mem_circle_iff l.1).2 (by simp [hzn])⟩)
        · obtain ⟨-, hzi⟩ := hgincl hzn hz.2.le
          have h2 : ∀ {x : ℂ}, 1 < ‖x‖ → ‖x‖ ≤ 4 + δ → h (R x) ∈ V := fun a b => hδ (hout' a b).1
          have := hRinj hzn hy2 ((hΘ.bijective 1).1 (hinj (h2 hzn hz.2.le) (h2 hy2 hy.2.le)
            (hzi.symm.trans ((congrArg C.incl e).trans hyi))))
          exact hy1 (this ▸ hz1)
    intro z hz y hy e
    by_cases hz1 : ‖z‖ < 1 + ε
    · exact hin z hz hz1 y hy e
    · by_cases hy1 : ‖y‖ < 1 + ε
      · exact (hin y hy hy1 z hz e.symm).symm
      · have a : 1 < ‖z‖ := by linarith
        have b : 1 < ‖y‖ := by linarith
        exact hRinj a b ((hΘ.bijective 1).1 (hinj (hδ (hout' a hz.2.le).1) (hδ (hout' b hy.2.le).1)
          ((hgincl a hz.2.le).2.symm.trans ((congrArg C.incl e).trans (hgincl b hy.2.le).2))))
  -- the annulus against the curves
  have hgsphere : g '' sphere 0 1 = range (A'.2.alpha l.1) := by
    rw [hA', ← C.range_core l.1]
    have hF : ∀ z ∈ sphere (0 : ℂ) 1, g z = C.band l.1 (Complex.arg (L z) / (2 * Real.pi), 0) :=
      fun z hz => by simp [hg, F, mem_sphere_zero_iff_norm.1 hz]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (hF z hz).symm⟩
    · rintro _ ⟨t, rfl⟩
      have hn : ‖L.symm (capPolar (t, 1))‖ = 1 := by rw [L.symm.norm_map, norm_capPolar, abs_one]
      refine ⟨L.symm (capPolar (t, 1)), mem_sphere_zero_iff_norm.2 hn, ?_⟩
      rw [hF _ (mem_sphere_zero_iff_norm.2 hn), L.apply_symm_apply]
      obtain ⟨m, hm⟩ := exists_int_of_capPolar_eq (t := t)
        (t' := Complex.arg (capPolar (t, 1)) / (2 * Real.pi)) one_ne_zero (by
          have := capPolar_arg (z := capPolar (t, 1))
          rw [norm_capPolar, abs_one] at this
          exact this.symm)
      refine (C.band_add_int l.1 _ 0 m).symm.trans ?_
      rw [← hm]
  have hcases : ∀ z ∈ slideAnnulus, g z ∈ range (A.2.alpha l.1) ∨
      (1 < ‖z‖ ∧ g z ∉ (⋃ l, range (A.2.alpha l)) ∧
        C.incl (g z) = κ (h (R z)) ∧ h (R z) ∈ closedBall (0 : ℂ) 4) := fun z hz => by
    rcases hz.1.eq_or_lt with h1 | h1
    · exact Or.inl (hA' ▸ hgsphere.subset
        (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h1.symm)))
    · have h4' : ‖z‖ ≤ 4 + δ := by linarith [hz.2, hδ1.1]
      obtain ⟨a, b⟩ := hgincl h1 h4'
      exact Or.inr ⟨h1, a, b, mem_closedBall_zero_iff.2
        (hhle (by norm_num) (hRle (by norm_num) h1 hz.2))⟩
  have harc : ∀ {S : AlphaSystem H}, S.2.alpha = A.2.alpha → ∀ i' s,
      S.2.arc i' s ∉ ⋃ l, range (A.2.alpha l) := fun {S} hS i' s => hS ▸ S.arc_notMem_circles i' s
  have hfixpt : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 4 → 3 / 2 ≤ ‖w‖ →
      w ∈ slideAnnulus ∧ C.incl (g w) = κ w ∧ g w ∉ ⋃ l, range (A.2.alpha l) := fun {w} hw hw' => by
    have h1 : 1 < ‖w‖ := by linarith
    have h4' : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.1 hw
    obtain ⟨a, b⟩ := hgincl h1 (by linarith [hδ1.1])
    exact ⟨⟨h1.le, h4'⟩, by rw [b, hRfix hw', hhfix (by linarith)], a⟩
  have hchord : ∀ (S : AlphaSystem H) (P : ℂ → ℝ), S.2.alpha = A.2.alpha →
      (∀ w : ℂ, w.im = P w → 3 / 2 ≤ ‖w‖) →
      C.incl '' range (S.2.arc i) ∩ κ '' closedBall 0 4 =
        κ '' (closedBall 0 4 ∩ {z | z.im = P z}) →
      range (S.2.arc i) ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ {z | z.im = P z}) := by
    intro S P hS hP hmeet
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs⟩, z, hz, rfl⟩
      rcases hcases z hz with hc | ⟨h1, hc, hci, hm⟩
      · exact (harc hS i s (hs.symm ▸ mem_iUnion.2 ⟨l.1, hc⟩)).elim
      · obtain ⟨w, ⟨hw, hwP⟩, hwe⟩ := hmeet.subset
          ⟨hci ▸ mem_image_of_mem C.incl ⟨s, hs⟩, mem_image_of_mem κ hm⟩
        have hw' := hP w hwP
        have hRz : R z = w := (hΘ.bijective 1).1 (by
          show h (R z) = h w
          rw [hhfix (z := w) (by linarith)]
          exact hinj (h4 hm) (h4 hw) hwe.symm)
        have := hRfix (hRfar h1 (hRz.symm ▸ hw'))
        exact ⟨z, ⟨hz, show z.im = P z by rw [← this, hRz]; exact hwP⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzP⟩, rfl⟩
      have h4' : z ∈ closedBall (0 : ℂ) 4 := mem_closedBall_zero_iff.2 hz.2
      obtain ⟨-, hci, hc⟩ := hfixpt h4' (hP z hzP)
      obtain ⟨x, ⟨s, rfl⟩, hx⟩ := (hmeet.symm.subset (mem_image_of_mem κ ⟨h4', hzP⟩)).1
      exact ⟨⟨s, C.injOn_incl (harc hS i s) hc (hx.trans hci.symm)⟩, mem_image_of_mem g hz⟩
  -- outside the annulus the arcs agree
  have hrest : ∀ (S T : AlphaSystem H) (P : ℂ → ℝ), S.2.alpha = A.2.alpha → T.2.alpha = A.2.alpha →
      (∀ w : ℂ, w.im = P w → 3 / 2 ≤ ‖w‖) →
      C.incl '' range (S.2.arc i) ∩ κ '' closedBall 0 4 =
        κ '' (closedBall 0 4 ∩ {z | z.im = P z}) →
      C.incl '' range (S.2.arc i) \ κ '' closedBall 0 4 ⊆ C.incl '' range (T.2.arc i) →
      range (S.2.arc i) \ g '' slideAnnulus ⊆ range (T.2.arc i) := by
    rintro S T P hS hT hP hmeet hsub _ ⟨⟨s, rfl⟩, hns⟩
    by_cases hk : C.incl (S.2.arc i s) ∈ κ '' closedBall 0 4
    · obtain ⟨w, ⟨hw, hwP⟩, hwe⟩ :=
        hmeet.subset ⟨mem_image_of_mem _ (mem_range_self s), hk⟩
      obtain ⟨hwa, hwi, hwc⟩ := hfixpt hw (hP w hwP)
      exact absurd ⟨w, hwa, C.injOn_incl hwc (harc hS i s) (hwi.trans hwe)⟩ hns
    · obtain ⟨x, ⟨t, rfl⟩, hx⟩ := hsub ⟨mem_image_of_mem _ (mem_range_self s), hk⟩
      exact ⟨t, C.injOn_incl (harc hT i t) (harc hS i s) hx⟩
  refine ⟨⟨Equiv.refl _, fun j => by rw [hA']; rfl⟩, i, l.1, U, g, fun i' hi' => (hothers i' hi').1,
    hU, hUann, hginj, fun z hz => (hgs z hz).1.contMDiffWithinAt, fun z hz => (hgs z hz).2,
    hgsphere, ?_, fun i' hi' => disjoint_left.2 ?_, fun j hj => disjoint_left.2 ?_, ?_,
    hchord A' _ hA' (fun w hw => three_halves_le_norm (Or.inr hw)) hprof, ?_⟩
  · rintro ⟨z, hz, hzp⟩
    rcases hcases z hz with hc | ⟨-, hc, hci, hm⟩
    · exact A.puncture_notMem_circles (mem_iUnion.2 ⟨_, hzp ▸ hc⟩)
    · exact hp (hzp ▸ hci ▸ mem_image_of_mem κ hm)
  · rintro _ ⟨z, hz, rfl⟩ ⟨s, hs⟩
    rcases hcases z hz with hc | ⟨-, hc, hci, hm⟩
    · exact harc hA' i' s (hs.symm ▸ mem_iUnion.2 ⟨_, hc⟩)
    · exact disjoint_left.1 (hothers i' hi').2 (mem_image_of_mem κ hm)
        (hci ▸ mem_image_of_mem C.incl ⟨s, hs⟩)
  · rintro _ ⟨z, hz, rfl⟩ hzj
    rw [hA'] at hzj
    rcases hcases z hz with hc | ⟨-, hc, -, -⟩
    · exact disjoint_left.1 (A.2.circle_spec.2 hj) hzj hc
    · exact hc (mem_iUnion.2 ⟨_, hzj⟩)
  · exact hchord A (fun _ => 2) rfl (fun w hw => three_halves_le_norm (Or.inl hw)) hline
  · refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
    · exact hrest A' A _ hA' rfl (fun w hw => three_halves_le_norm (Or.inr hw)) hprof
        (hout.subset.trans sdiff_subset) hx
    · exact hrest A A' (fun _ => 2) rfl hA' (fun w hw => three_halves_le_norm (Or.inl hw)) hline
        (hout.symm.subset.trans sdiff_subset) hx

end FloerTheory.BorderedUniqueness

end
