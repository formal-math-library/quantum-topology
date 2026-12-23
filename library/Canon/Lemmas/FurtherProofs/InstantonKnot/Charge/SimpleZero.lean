/-
The charges of two connections which a function with a simple zero turns into one another.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Jacobian

/-!
# The charge of a simple zero

Let `v` be a function to the quaternions on a framed four-manifold with a non-degenerate zero, and
let a connection be the transform of another one by `v / |v|` off a small ball around the zero.
Then the charges near the zero differ by the sign of the Jacobian of `v`.

## Main results

* `FurtherProofs.InstantonKnot.exists_ballCoordinates`: `v` is a coordinate near the zero.
* `FurtherProofs.InstantonKnot.setIntegral_chargeDensity_sub_eq`: the change of the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Module Filter Metric
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {v : M → ℍ[ℝ]} {j : OpenPartialHomeomorph M ℍ[ℝ]}
  (hj : ∀ x ∈ j.source, j x = v x)

include hj in
/-- The derivatives of the coordinates. -/
theorem frameDeriv_eq_of_mem {x : M} (hx : x ∈ j.source) (l : Fin 4) :
    frameDeriv e l j x = frameDeriv e l v x := by
  have h : j =ᶠ[𝓝 x] v := by filter_upwards [j.open_source.mem_nhds hx] with y hy using hj y hy
  simp only [frameDeriv, h.mfderiv_eq]
  rfl

/-- A smooth step. -/
private theorem exists_step {c C : ℝ} (h : c < C) : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧
    (∀ t ≤ c, η t = 1) ∧ ∀ t, C ≤ t → η t = 0 := by
  refine ⟨fun t => Real.smoothTransition ((C - t) / (C - c)), Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _), fun t ht => ?_, fun t ht => ?_⟩
  · exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (by linarith))
  · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.2 h).le)

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
  (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hj' : ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) I ∞ j.symm j.target)
  {r : ℝ} (hr : j.target = ball 0 r)

include hj he hv hj' hr

/-- The sign of the Jacobian is constant. -/
theorem sign_det_frameDeriv_eq {x p : M} (hx : x ∈ j.source) (hp : p ∈ j.source) :
    SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x) =
      SignType.sign (quaternionBasis.det fun l => frameDeriv e l v p) := by
  have h1 : IsPreconnected j.source := by
    rw [← j.symm_image_target_eq_source, hr]
    exact (convex_ball _ _).isPreconnected.image _ (hr ▸ j.continuousOn_symm)
  have h2 : Continuous fun x => quaternionBasis.det fun l => frameDeriv e l v x :=
    continuous_det_quaternionBasis.comp (continuous_pi fun l =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l) hv).continuous)
  refine h1.constant (f := fun x => SignType.sign (quaternionBasis.det fun l => frameDeriv e l v x))
    (fun y hy => ?_) hx hp
  have h3 := det_frameDeriv_ne_zero he (hv.contMDiffOn.congr hj) hj' hy
  simp only [frameDeriv_eq_of_mem hj hy] at h3
  exact (ContinuousAt.comp (f := fun x => quaternionBasis.det fun l => frameDeriv e l v x)
    (continuousAt_sign_of_ne_zero h3) h2.continuousAt).continuousWithinAt

omit [IsManifold I ∞ M] he hj' in
/-- Functions of the norm, cut off outside the coordinates. -/
theorem contMDiff_indicator_ball [T2Space M] {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {C : ℝ}
    (hr0 : 0 < r) (hC : C < r ^ 2) (h0 : ∀ t, C ≤ t → η t = 0) :
    ContMDiff I 𝓘(ℝ) ∞ (j.source.indicator fun x => η (‖v x‖ ^ 2)) ∧
      HasCompactSupport (j.source.indicator fun x => η (‖v x‖ ^ 2)) ∧
        tsupport (j.source.indicator fun x => η (‖v x‖ ^ 2)) ⊆ j.source := by
  have hCr : closedBall 0 (√C) ⊆ j.target :=
    hr ▸ closedBall_subset_ball ((Real.sqrt_lt' hr0).2 hC)
  have hK : IsCompact (j.symm '' closedBall 0 (√C)) :=
    (isCompact_closedBall 0 (√C)).image_of_continuousOn (j.continuousOn_symm.mono hCr)
  have hφK : ∀ x ∉ j.symm '' closedBall 0 (√C),
      j.source.indicator (fun x => η (‖v x‖ ^ 2)) x = 0 := fun x hx => by
    by_cases hxs : x ∈ j.source
    · refine (indicator_of_mem hxs _).trans (h0 _ (not_lt.1 fun h2 => hx ⟨v x, ?_, ?_⟩))
      · rw [mem_closedBall_zero_iff]
        exact Real.le_sqrt_of_sq_le h2.le
      · rw [← hj x hxs, j.left_inv hxs]
    · exact indicator_of_notMem hxs _
  have hφs : tsupport (j.source.indicator fun x => η (‖v x‖ ^ 2)) ⊆ j.source :=
    (closure_minimal (fun x (hx : _ ≠ _) => by_contra fun h => hx (hφK x h)) hK.isClosed).trans
      (image_subset_iff.2 fun z hz => j.map_target (hCr hz))
  refine ⟨contMDiff_of_tsupport fun x hx => ?_, HasCompactSupport.intro hK hφK, hφs⟩
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => η (‖v x‖ ^ 2) :=
    hη.contMDiff.comp ((contDiff_norm_sq ℝ).contMDiff.comp hv)
  refine (h1 x).congr_of_eventuallyEq ?_
  filter_upwards [j.open_source.mem_nhds (hφs hx)] with y hy using indicator_of_mem hy _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- The charge of a connection which is the transform of the trivial one off a smaller ball. -/
theorem setIntegral_chargeDensity_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < r)
    {B : Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i)) (hB0 : ∀ i x, (B i x).re = 0)
    (hBv : ∀ x ∈ j.source, ρ < ‖v x‖ → ∀ i,
      B i x = gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 i x) {p : M} (hp : p ∈ j.source) :
    ∫ x in j.source, chargeDensity he B x ∂frameVolume e =
      2 * Real.pi ^ 2 * SignType.sign (quaternionBasis.det fun l => frameDeriv e l v p) := by
  obtain ⟨c, hc, hcr⟩ := exists_between (pow_lt_pow_left₀ hρ hρ0.le two_ne_zero)
  obtain ⟨C, hcC, hC⟩ := exists_between hcr
  have hc0 : 0 < c := (pow_pos hρ0 2).trans hc
  have hr0 : 0 < r := hρ0.trans hρ
  obtain ⟨η, hη, h1, h0⟩ := exists_step hcC
  let φ : M → ℝ := j.source.indicator fun x => η (‖v x‖ ^ 2)
  obtain ⟨hφ, hφc, hφt⟩ : ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ j.source :=
    contMDiff_indicator_ball hj hv hr hη hr0 hC h0
  have hφs : ∀ x ∈ j.source, φ =ᶠ[𝓝 x] fun x => η (‖v x‖ ^ 2) := fun x hx => by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hφ0 : ∀ x ∉ j.source, φ =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hφt h)
  have hflat : ∀ x ∈ j.source, ρ < ‖v x‖ → ∀ i l, curvature he B i l x = 0 := fun x hx hxρ i l => by
    have h2 : ∀ i, B i =ᶠ[𝓝 x] gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) 0 i := fun i => by
      filter_upwards [j.open_source.mem_nhds hx, (isOpen_lt continuous_const
        hv.continuous.norm).mem_nhds hxρ] with y hy hyρ using hBv y hy hyρ i
    have hz : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((0 : Fin 4 → M → ℍ[ℝ]) i) := fun i => contMDiff_const
    rw [curvature_congr he h2, curvature_gaugeTransform_of_contMDiffOn he
      (isOpen_ne.preimage hv.continuous) (contMDiffOn_normalize hv)
      (fun y hy => norm_smul_inv_norm hy) (norm_pos_iff.1 (hρ0.trans hxρ)) hz, curvature_zero he,
      mul_zero, zero_mul]
  have h := (integral_mul_chargeDensity he hφ hφc hB hB0).2
  have h2 : ∀ x, φ x * chargeDensity he B x =
      j.source.indicator (chargeDensity he B) x := fun x => by
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      by_cases hxρ : ρ < ‖v x‖
      · simp [chargeDensity, hflat x hx hxρ]
      · have h3 : φ x = 1 := (indicator_of_mem hx _).trans
          (h1 _ ((pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hxρ) 2).trans hc.le))
        rw [h3, one_mul]
    · rw [indicator_of_notMem hx, (hφ0 x hx).eq_of_nhds, zero_mul]
  have h3 : ∀ x, ∑ l, frameDeriv e l φ x * wedgeField (fun i => B i x)
      (fun i m => (2⁻¹ : ℝ) • curvature he B i m x - (6⁻¹ : ℝ) • ⁅B i x, B m x⁆) l =
      j.source.indicator (fun x => 2 * (deriv η (‖v x‖ ^ 2) * (‖v x‖ ^ 2)⁻¹ *
        quaternionBasis.det fun l => frameDeriv e l v x)) x := fun x => by
    by_cases hx : x ∈ j.source
    · have h4 : ∀ l, frameDeriv e l φ x = frameDeriv e l (fun x => η (‖v x‖ ^ 2)) x := fun l => by
        simp only [frameDeriv, (hφs x hx).mfderiv_eq]
        rfl
      have h5 := sum_frameDeriv_mul_wedgeField_normalize (e := e) (hη.differentiable (by simp)) hv x
      rw [indicator_of_mem hx]
      simp only [h4]
      by_cases hxρ : ρ < ‖v x‖
      · have h6 := wedgeField_add_smul (fun i => B i x) (fun i j => ⁅B i x, B j x⁆) 0 (-6⁻¹) 0
        simp only [Pi.zero_apply, smul_zero, add_zero, zero_mul, neg_smul] at h6
        simp only [← hBv x hx hxρ] at h5
        simp only [hflat x hx hxρ, smul_zero, zero_sub, h6, mul_left_comm _ (-6⁻¹ : ℝ),
          ← Finset.mul_sum, h5]
        ring
      · have h7 : η =ᶠ[𝓝 (‖v x‖ ^ 2)] fun _ => 1 := by
          filter_upwards [gt_mem_nhds ((pow_le_pow_left₀ (norm_nonneg _)
            (not_lt.1 hxρ) 2).trans_lt hc)] with t ht using h1 t ht.le
        simp [frameDeriv_comp_norm_sq (hη.differentiable (by simp))
          ((hv x).mdifferentiableAt (by simp)), h7.deriv_eq]
    · rw [indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [frameDeriv, (hφ0 x hx).mfderiv_eq]
      exact mul_eq_zero_of_left (frameDeriv_fun_const e l (0 : ℝ) x) _
  simp only [h2, h3] at h
  rw [integral_indicator j.open_source.measurableSet,
    integral_indicator j.open_source.measurableSet, integral_const_mul] at h
  rw [h]
  have h4 := setIntegral_deriv_mul_abs_det he (hv.contMDiffOn.congr hj) hj' hr0.le hr hη hc0 hC h1
    h0
  have h5 : ∀ x ∈ j.source, deriv η (‖v x‖ ^ 2) * (‖v x‖ ^ 2)⁻¹ *
      quaternionBasis.det (fun l => frameDeriv e l v x) =
        SignType.sign (quaternionBasis.det fun l => frameDeriv e l v p) * (deriv η (‖j x‖ ^ 2) *
          (‖j x‖ ^ 2)⁻¹ * |quaternionBasis.det fun l => frameDeriv e l j x|) := fun x hx => by
    simp only [← sign_det_frameDeriv_eq hj he hv hj' hr hx hp, frameDeriv_eq_of_mem hj hx, hj x hx]
    rw [mul_left_comm, sign_mul_abs]
  rw [setIntegral_congr_fun j.open_source.measurableSet h5, integral_const_mul, h4]
  ring

/-- **The change of the charge at a simple zero** of the function which turns one connection into
the other off a smaller ball. -/
theorem setIntegral_chargeDensity_sub_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < r)
    {A B : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (hB : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B i))
    (hB0 : ∀ i x, (B i x).re = 0)
    (hBv : ∀ x ∈ j.source, ρ < ‖v x‖ → ∀ i,
      B i x = gaugeTransform e (fun y => ‖v y‖⁻¹ • v y) A i x) {p : M} (hp : p ∈ j.source) :
    ∫ x in j.source, (chargeDensity he B x - chargeDensity he A x) ∂frameVolume e =
      2 * Real.pi ^ 2 * SignType.sign (quaternionBasis.det fun l => frameDeriv e l v p) := by
  have hr0 : 0 < r := hρ0.trans hρ
  obtain ⟨ρ', hρ', hr'⟩ := exists_between hρ
  obtain ⟨s, hs, hsr⟩ := exists_between hr'
  obtain ⟨s', hs', hsr'⟩ := exists_between hsr
  have hρ'0 : 0 < ρ' := hρ0.trans hρ'
  have hs0 : 0 < s := hρ'0.trans hs
  obtain ⟨η, hη, hη1, hη0⟩ := exists_step (pow_lt_pow_left₀ hs' hs0.le two_ne_zero)
  obtain ⟨ψ, hψ, hψ1, hψ0⟩ := exists_step (pow_lt_pow_left₀ hρ' hρ0.le two_ne_zero)
  set u : M → ℍ[ℝ] := fun y => ‖v y‖⁻¹ • v y
  have hO : IsOpen {y | v y ≠ 0} := isOpen_ne.preimage hv.continuous
  have hus : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u {y | v y ≠ 0} := contMDiffOn_normalize hv
  have hu1 : ∀ y ∈ {y | v y ≠ 0}, ‖u y‖ = 1 := fun y hy => norm_smul_inv_norm hy
  let χ : M → ℝ := j.source.indicator fun x => η (‖v x‖ ^ 2)
  obtain ⟨hχ, hχc, hχs⟩ : ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ j.source :=
    contMDiff_indicator_ball hj hv hr hη hr0
      (pow_lt_pow_left₀ hsr' (hs0.trans hs').le two_ne_zero) hη0
  have hχ1 : ∀ x ∈ j.source, ‖v x‖ ≤ s → χ x = 1 := fun x hx hxs => (indicator_of_mem hx _).trans
    (hη1 _ (pow_le_pow_left₀ (norm_nonneg _) hxs 2))
  let c : M → ℝ := fun x => (1 - ψ (‖v x‖ ^ 2)) * χ x
  have hc : ContMDiff I 𝓘(ℝ) ∞ c := (contMDiff_const.sub
    (hψ.contMDiff.comp ((contDiff_norm_sq ℝ).contMDiff.comp hv))).mul hχ
  have hcχ : ∀ x, ρ' < ‖v x‖ → c x = χ x := fun x hx => by
    simp only [c, hψ0 _ (pow_le_pow_left₀ hρ'0.le hx.le 2), sub_zero, one_mul]
  have hcO : tsupport c ⊆ {y | v y ≠ 0} := by
    refine (closure_minimal (t := {x | ρ ≤ ‖v x‖}) (fun x (hx : c x ≠ 0) => ?_)
      (isClosed_le continuous_const hv.continuous.norm)).trans fun x (hx : ρ ≤ ‖v x‖) =>
        norm_pos_iff.1 (hρ0.trans_le hx)
    by_contra h
    exact hx (by simp [c, hψ1 _ (pow_le_pow_left₀ (norm_nonneg _) (not_le.1 h).le 2)])
  have hz : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((0 : Fin 4 → M → ℍ[ℝ]) i) := fun i => contMDiff_const
  let A' : Fin 4 → M → ℍ[ℝ] := fun i x => (1 - χ x) • A i x
  let B' : Fin 4 → M → ℍ[ℝ] := fun i x =>
    B i x - c x • (gaugeTransform e u A i x - gaugeTransform e u 0 i x)
  have hA' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A' i) := fun i => (contMDiff_const.sub hχ).smul (hA i)
  have hA'0 : ∀ i x, (A' i x).re = 0 := fun i x => by simp [A', hA0]
  have hB' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (B' i) := fun i =>
    ((hB i).sub ((contMDiff_smul_gaugeTransform he hO hus hu1 hc hcO hA i).sub
      (contMDiff_smul_gaugeTransform he hO hus hu1 hc hcO hz i))).congr fun x => by
        simp only [B', smul_sub]
  have hB'0 : ∀ i x, (B' i x).re = 0 := fun i x => by
    by_cases hx : x ∈ tsupport c
    · simp [B', hB0, re_gaugeTransform_of_contMDiffOn hO hus hu1 (hcO hx) i (hA0 i x),
        re_gaugeTransform_of_contMDiffOn (A := 0) hO hus hu1 (hcO hx) i rfl]
    · simp [B', hB0, image_eq_zero_of_notMem_tsupport hx]
  -- changes in a compact part of the coordinates
  have h1 := integral_chargeDensity_sub_eq_zero he hA hA0 hA' hA'0 fun i =>
    HasCompactSupport.intro hχc fun x hx => by simp [A', image_eq_zero_of_notMem_tsupport hx]
  have h2 := integral_chargeDensity_sub_eq_zero he hB' hB'0 hB hB0 fun i =>
    HasCompactSupport.intro hχc fun x hx => by
      simp [B', c, image_eq_zero_of_notMem_tsupport hx]
  have hχ0 : ∀ x ∉ j.source, χ =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hχs h)
  have h1' : ∀ x ∉ j.source, chargeDensity he A' x - chargeDensity he A x = 0 := fun x hx =>
    sub_eq_zero.2 (density_congr he fun i => by
      filter_upwards [hχ0 x hx] with y hy
      simp [A', hy]).2
  have h2' : ∀ x ∉ j.source, chargeDensity he B x - chargeDensity he B' x = 0 := fun x hx =>
    sub_eq_zero.2 (density_congr he fun i => by
      filter_upwards [hχ0 x hx] with y hy
      simp [B', c, hy]).2
  -- the changed connections
  have hρO : ∀ x ∈ j.source, ρ' < ‖v x‖ → ∀ᶠ y in 𝓝 x, y ∈ j.source ∧ ρ' < ‖v y‖ := fun x hx hxρ =>
    (j.open_source.eventually_mem hx).and
      ((isOpen_lt continuous_const hv.continuous.norm).eventually_mem hxρ)
  have h3 : ∀ x ∈ j.source, ρ' < ‖v x‖ → chargeDensity he B' x - chargeDensity he A' x = 0 :=
    fun x hx hxρ => by
      rw [sub_eq_zero, ← (density_gaugeTransform_of_contMDiffOn he hO hus hu1
        (norm_pos_iff.1 (hρ'0.trans hxρ)) hA').2]
      refine (density_congr he fun i => ?_).2
      filter_upwards [hρO x hx hxρ] with y hy
      simp only [B', A', hcχ y hy.2, hBv y hy.1 (hρ'.trans hy.2), gaugeTransform, Pi.zero_apply,
        mul_zero, zero_mul, zero_add, add_sub_cancel_right, sub_smul, one_smul, mul_sub, sub_mul,
        mul_smul_comm, smul_mul_assoc]
      abel
  -- the smaller ball
  let j₀ := (j.symm.restrOpen (ball 0 s) isOpen_ball).symm
  have hj₀ : ∀ x, x ∈ j₀.source ↔ x ∈ j.source ∧ ‖v x‖ < s := fun x => by
    have h : x ∈ j₀.source ↔ x ∈ j.source ∧ ‖j x‖ < s := by
      simp [j₀, OpenPartialHomeomorph.restrOpen]
    exact h.trans (and_congr_right fun hx => by rw [hj x hx])
  have ht₀ : j₀.target = ball 0 s := inter_eq_right.2 ((ball_subset_ball hsr.le).trans_eq hr.symm)
  have h0 : j.symm 0 ∈ j.source := j.map_target (hr ▸ mem_ball_self hr0)
  have h4 : ∫ x in j₀.source, chargeDensity he B' x ∂frameVolume e =
      2 * Real.pi ^ 2 * SignType.sign (quaternionBasis.det fun l => frameDeriv e l v p) := by
    rw [← sign_det_frameDeriv_eq hj he hv hj' hr h0 hp]
    refine setIntegral_chargeDensity_eq (j := j₀) (fun x hx => hj x ((hj₀ x).1 hx).1) he hv
      (hj'.mono inter_subset_left) ht₀ hρ'0 hs hB' hB'0 (fun x hx hxρ i => ?_) ((hj₀ _).2 ⟨h0, ?_⟩)
    · have hx' := (hj₀ x).1 hx
      simp only [B', hcχ x hxρ, hBv x hx'.1 (hρ'.trans hxρ), hχ1 x hx'.1 hx'.2.le, one_smul,
        sub_sub_cancel]
      rfl
    · rwa [← hj _ h0, j.right_inv (hr ▸ mem_ball_self hr0), norm_zero]
  have h5 : ∫ x in j.source, (chargeDensity he B' x - chargeDensity he A' x) ∂frameVolume e =
      ∫ x in j₀.source, chargeDensity he B' x ∂frameVolume e := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero j.open_source.measurableSet
      (fun x hx => ((hj₀ x).1 hx).1) fun x hx => h3 x hx.1 (hs.trans_le (not_lt.1 fun h =>
        hx.2 ((hj₀ x).2 ⟨hx.1, h⟩)))]
    refine setIntegral_congr_fun j₀.open_source.measurableSet fun x hx => ?_
    have h6 : chargeDensity he A' x = chargeDensity he (0 : Fin 4 → M → ℍ[ℝ]) x :=
      (density_congr he fun i => by
        filter_upwards [j₀.open_source.mem_nhds hx] with y hy
        simp [A', hχ1 y ((hj₀ y).1 hy).1 ((hj₀ y).1 hy).2.le]).2
    rw [h6]
    simp [chargeDensity, curvature_zero he]
  have h6 : IntegrableOn (fun x => chargeDensity he B' x - chargeDensity he A' x) j.source
      (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    have hK : IsCompact (j.symm '' closedBall 0 ρ') :=
      (isCompact_closedBall 0 ρ').image_of_continuousOn
        (j.continuousOn_symm.mono (hr ▸ closedBall_subset_ball hr'))
    refine (((continuous_chargeDensity he hB').sub (continuous_chargeDensity he hA')).continuousOn
      |>.integrableOn_compact hK).of_forall_sdiff_eq_zero j.open_source.measurableSet fun x hx =>
        h3 x hx.1 (not_le.1 fun h => hx.2 ⟨j x, ?_, j.left_inv hx.1⟩)
    rwa [mem_closedBall_zero_iff, hj x hx.1]
  have h7 : IntegrableOn (fun x => chargeDensity he B x - chargeDensity he B' x +
      (chargeDensity he B' x - chargeDensity he A' x)) j.source (frameVolume e) :=
    h2.1.integrableOn.add h6
  have h8 : ∀ x, chargeDensity he B x - chargeDensity he A x =
      chargeDensity he B x - chargeDensity he B' x +
        (chargeDensity he B' x - chargeDensity he A' x) +
          (chargeDensity he A' x - chargeDensity he A x) := fun x => by ring
  rw [← h4, ← h5]
  simp only [h8]
  rw [integral_add h7 h1.1.integrableOn, integral_add h2.1.integrableOn h6,
    setIntegral_eq_integral_of_forall_compl_eq_zero h1', h1.2,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2', h2.2, zero_add, add_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] hj he hj' hr in
/-- **Coordinates at a non-degenerate zero.** -/
theorem exists_ballCoordinates (hE : finrank ℝ E = 4) {p : M} (h0 : v p = 0)
    (hp : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v p)) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ (j : OpenPartialHomeomorph M ℍ[ℝ]) (r : ℝ), 0 < r ∧ p ∈ j.source ∧ j.source ⊆ U ∧
      (∀ x ∈ j.source, j x = v x) ∧ ContMDiffOn 𝓘(ℝ, ℍ[ℝ]) I ∞ j.symm j.target ∧
        j.target = ball 0 r := by
  have hb : Function.Bijective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v p) := by
    let L : E →ₗ[ℝ] ℍ[ℝ] := (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v p).toLinearMap
    exact ⟨hp, (L.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hE, Quaternion.finrank_eq_four])).1 hp⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hv y) hb
  let Ψ := Φ.toOpenPartialHomeomorph
  have hp0 : Ψ p = 0 := (hΦ hpΦ).symm.trans h0
  have h1 : Ψ.target ∩ Ψ.symm ⁻¹' U ∈ 𝓝 0 := by
    refine inter_mem (Ψ.open_target.mem_nhds (hp0 ▸ Ψ.map_source hpΦ)) ?_
    have h2 := Ψ.continuousAt_symm (Ψ.map_source hpΦ)
    rw [hp0] at h2
    exact h2 (by rwa [← hp0, Ψ.left_inv hpΦ])
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
  let j := (Ψ.symm.restrOpen (ball 0 r) isOpen_ball).symm
  have ht : j.target = ball 0 r := inter_eq_right.2 fun z hz => (hrU hz).1
  have hs : j.source = Ψ.source ∩ Ψ ⁻¹' ball 0 r := by
    simp [j, OpenPartialHomeomorph.restrOpen]
  refine ⟨j, r, hr, ?_, fun x hx => ?_, fun x hx => (hΦ (hs ▸ hx).1).symm, ?_, ht⟩
  · rw [hs]
    exact ⟨hpΦ, by simp [hp0, hr]⟩
  · rw [hs] at hx
    have h2 := (hrU hx.2).2
    rwa [mem_preimage, Ψ.left_inv hx.1] at h2
  · exact Φ.contMDiffOn_invFun.mono fun z hz => hz.1

end FurtherProofs.InstantonKnot
