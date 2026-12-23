/-
Fields of one tuple of crossings for two diagrams with one surface, matched along the surface.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Setup
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic

/-!
# Matched fields of two diagrams on one surface

Two diagrams with the same surface are given, and a generator of each, with one set of crossings.
Each generator's structure has a field that is explicit near the surface: on small discs about the
crossings it is the bubble of a coordinate, read in the flow coordinates of its own diagram.  With
the discs and bumps shared, and the second coordinate the transport of the first with its modulus,
the two fields are nowhere opposite along the surface; each is its diagram's field on a given
closed set off the trajectories of the crossings.

## Main results

* `FarFloer.Sutured.Matched.exists_phase`: the transported coordinate.
* `FarFloer.Sutured.Matched.exists_fields`: the explicit field of one generator.
* `FarFloer.Sutured.exists_matched_fields`: the two fields.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Topology Metric
open _root_.Sutured

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured.CountedSpinc

namespace Matched

section Chart

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- The differential of an inverse chart is the change of coordinates. -/
theorem hasMFDerivAt_chartSymm (p : S) {w : S} (hw : w ∈ (chartAt ℂ p).source) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p w)
      (tangentCoordChange 𝓘(ℝ, ℂ) p w w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hpq : w ∈ (extChartAt 𝓘(ℝ, ℂ) p).source ∩ (extChartAt 𝓘(ℝ, ℂ) w).source := by
    simpa using hw
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hpq
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  refine ⟨(chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hw), ?_⟩
  simp only [writtenInExtChartAt, mfld_simps, comp_def, (chartAt ℂ p).left_inv hw]
  exact hT.hasFDerivWithinAt

/-- The change of coordinates is injective. -/
theorem injective_tangentCoordChange (p : S) {w : S} (hw : w ∈ (chartAt ℂ p).source) :
    Injective (tangentCoordChange 𝓘(ℝ, ℂ) p w w) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine LeftInverse.injective (g := tangentCoordChange 𝓘(ℝ, ℂ) w p w) fun v => ?_
  rw [tangentCoordChange_comp (by simpa using hw), tangentCoordChange_self (by simpa using hw)]

/-- The chart-constant field: continuous, without zero, and its multiples are the vectors with
constant coordinates. -/
theorem continuousOn_constField (p : S) :
    ContinuousOn (fun w => (⟨w, tangentCoordChange 𝓘(ℝ, ℂ) p w w 1⟩ : TangentBundle 𝓘(ℝ, ℂ) S))
        (chartAt ℂ p).source ∧
      (∀ w ∈ (chartAt ℂ p).source, tangentCoordChange 𝓘(ℝ, ℂ) p w w (1 : ℂ) ≠ 0) ∧
      ∀ w ∈ (chartAt ℂ p).source, ∀ z : ℂ,
        z * tangentCoordChange 𝓘(ℝ, ℂ) p w w 1 = tangentCoordChange 𝓘(ℝ, ℂ) p w w z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine ⟨fun w hw => ?_, fun w hw h0 => one_ne_zero
    (injective_tangentCoordChange p hw (h0.trans (map_zero _).symm)), fun w hw z => ?_⟩
  · refine (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨continuousWithinAt_id, ?_⟩
    simp only [TangentBundle.trivializationAt_apply]
    have hm : (chartAt ℂ p).source ∩ (chartAt ℂ w).source ∈ 𝓝 w :=
      inter_mem ((chartAt ℂ p).open_source.mem_nhds hw)
        ((chartAt ℂ w).open_source.mem_nhds (mem_chart_source ℂ w))
    have hc : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, ℂ) p w y 1) w :=
      ((continuousOn_tangentCoordChange (I := 𝓘(ℝ, ℂ)) p w).clm_apply
        continuousOn_const).continuousAt (by simpa using hm)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds hw,
      (chartAt ℂ w).open_source.mem_nhds (mem_chart_source ℂ w)] with y hy hyw
    exact (tangentCoordChange_comp (by simpa using ⟨hy, hyw⟩)).symm
  · have hpq : w ∈ (extChartAt 𝓘(ℝ, ℂ) p).source ∩ (extChartAt 𝓘(ℝ, ℂ) w).source := by
      simpa using hw
    rw [FloerAnalysis.tangentCoordChange_eq_mul hpq z,
      FloerAnalysis.tangentCoordChange_eq_mul hpq 1, one_mul]

/-- **The transported coordinate.**  A diffeomorphism carries the coordinate about a point to a
function about the image with a zero of positive sign at late times, and of the same modulus at
time zero, where their conjugates are positive multiples of corresponding vectors. -/
theorem exists_phase (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (p : S) :
    ∃ a : ℝ × S' → ℂ,
      ContinuousOn a
          (univ ×ˢ (e '' ((chartAt ℂ p).source ∩ e ⁻¹' (chartAt ℂ (e p)).source))) ∧
      (∀ t, ∀ w ∈ (chartAt ℂ p).source ∩ e ⁻¹' (chartAt ℂ (e p)).source,
        a (t, e w) = 0 → w = p) ∧
      (∀ t : ℝ, 2 ≤ |t| → a (t, e p) = 0 ∧ ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
        HasFDerivAt (fun u : ℝ × ℂ => a (u.1, (chartAt ℂ (e p)).symm u.2))
          (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (e p) (e p))) ∧
      ∀ w ∈ (chartAt ℂ p).source ∩ e ⁻¹' (chartAt ℂ (e p)).source,
        ‖a (0, e w)‖ = ‖chartAt ℂ p w - chartAt ℂ p p‖ ∧ ∃ μ : ℝ, 0 < μ ∧
          tangentCoordChange 𝓘(ℝ, ℂ) (e p) (e w) (e w) (conj (a (0, e w))) =
            (μ • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w (tangentCoordChange 𝓘(ℝ, ℂ) p w w
              (conj (chartAt ℂ p w - chartAt ℂ p p))) : ℂ) : ℂ) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S' := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  set φ := chartAt ℂ p with hφ
  set ψ := chartAt ℂ (e p) with hψ
  set O := φ.source ∩ e ⁻¹' ψ.source with hO
  have hOo : IsOpen O := φ.open_source.inter (ψ.open_source.preimage e.continuous)
  have hpO : p ∈ O := ⟨mem_chart_source ℂ p, mem_chart_source ℂ (e p)⟩
  set F : ℂ → ℂ := fun z => ψ (e (φ.symm z)) with hF
  set Finv : ℂ → ℂ := fun z => φ (e.symm (ψ.symm z)) with hFinv
  have hsF : ∀ w ∈ O, ContDiffAt ℝ ∞ F (φ w) := fun w hw => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ w) :=
      ((contMDiffOn_chart_symm (x := p)) _ (φ.map_source hw.1)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hw.1))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => e (φ.symm z)) (φ w) :=
      (e.contMDiff _).comp (φ w) h1
    refine (ContMDiffAt.comp (φ w) ?_ h2).contDiffAt
    rw [φ.left_inv hw.1]
    exact ((contMDiffOn_chart (x := e p)) _ hw.2).contMDiffAt (ψ.open_source.mem_nhds hw.2)
  -- the differential in the two charts
  have hG : ∀ w ∈ O, ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w (tangentCoordChange 𝓘(ℝ, ℂ) p w w z) =
      tangentCoordChange 𝓘(ℝ, ℂ) (e p) (e w) (e w) (fderiv ℝ F (φ w) z) := fun w hw z => by
    have hFd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (φ w) (fderiv ℝ F (φ w)) :=
      ((hsF w hw).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have hFw : F (φ w) = ψ (e w) := by simp only [hF, φ.left_inv hw.1]
    have h1 := HasMFDerivAt.comp (φ w) (g := ψ.symm) (f := F)
      (by rw [hFw]; exact hasMFDerivAt_chartSymm (e p) hw.2) hFd
    have h2 := HasMFDerivAt.comp (φ w) (g := e) (f := φ.symm)
      (by rw [φ.left_inv hw.1]; exact ((e.contMDiff w).mdifferentiableAt (by simp)).hasMFDerivAt)
      (hasMFDerivAt_chartSymm p hw.1)
    have hev : (e ∘ φ.symm) =ᶠ[𝓝 (φ w)] (ψ.symm ∘ F) := by
      filter_upwards [(φ.isOpen_image_of_subset_source hOo inter_subset_left).mem_nhds
        (mem_image_of_mem φ hw)] with y hy
      obtain ⟨y, hy, rfl⟩ := hy
      simp only [comp_apply, hF, φ.left_inv hy.1, ψ.left_inv hy.2]
    exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq hev)) z
  have hGinj : ∀ w ∈ O, ∀ z : ℂ, fderiv ℝ F (φ w) z = 0 → z = 0 := fun w hw z hz => by
    have h := hG w hw z
    rw [hz, map_zero] at h
    have h1 := (e.mfderivToContinuousLinearEquiv (by simp) w).injective
      (a₁ := tangentCoordChange 𝓘(ℝ, ℂ) p w w z) (a₂ := 0) (h.trans (map_zero _).symm)
    exact injective_tangentCoordChange p hw.1 (h1.trans (map_zero _).symm)
  -- the function before and after scaling
  set z₀ : S → ℂ := fun w => φ w - φ p with hz₀
  set A : S → ℂ := fun w => conj (fderiv ℝ F (φ w) (conj (z₀ w))) with hA
  set N : S → ℂ := fun w => (‖z₀ w‖ / ‖A w‖) • A w with hN
  have hz₀0 : ∀ w ∈ O, (z₀ w = 0 ↔ w = p) := fun w hw =>
    ⟨fun h => φ.injOn hw.1 hpO.1 (sub_eq_zero.1 h), fun h => by simp [hz₀, h]⟩
  have hA0 : ∀ w ∈ O, (A w = 0 ↔ w = p) := fun w hw => by
    rw [← hz₀0 w hw]
    refine ⟨fun h => ?_, fun h => by simp [hA, h]⟩
    simpa using hGinj w hw _ ((map_eq_zero _).1 h)
  have hφc : ContinuousOn φ O := φ.continuousOn.mono inter_subset_left
  have hGc : ContinuousOn (fun w => fderiv ℝ F (φ w)) O := fun w hw =>
    (ContinuousAt.comp (g := fderiv ℝ F) ((hsF w hw).fderiv_right (m := 0) (by simp)).continuousAt
      (φ.continuousAt hw.1)).continuousWithinAt
  have hzc : ContinuousOn z₀ O := hφc.sub continuousOn_const
  have hAc : ContinuousOn A O :=
    Complex.continuous_conj.comp_continuousOn
      (hGc.clm_apply (Complex.continuous_conj.comp_continuousOn hzc))
  have hNle : ∀ w, ‖N w‖ ≤ ‖z₀ w‖ := fun w => by
    rw [hN, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases h : ‖A w‖ = 0
    · rw [h, mul_zero]; exact norm_nonneg _
    · rw [div_mul_cancel₀ _ h]
  have hNn : ∀ w ∈ O, ‖N w‖ = ‖z₀ w‖ := fun w hw => by
    by_cases h : A w = 0
    · simp [hN, h, (hz₀0 w hw).2 ((hA0 w hw).1 h)]
    · rw [hN, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]
  have hNc : ContinuousOn N O := fun w hw => by
    by_cases h : A w = 0
    · have hN0 : N w = 0 := by simp [hN, h]
      have hzw : z₀ w = 0 := (hz₀0 w hw).2 ((hA0 w hw).1 h)
      show Tendsto N (𝓝[O] w) (𝓝 (N w))
      rw [hN0]
      refine squeeze_zero_norm hNle ?_
      have := (hzc w hw).norm
      rwa [ContinuousWithinAt, hzw, norm_zero] at this
    · exact ((hzc w hw).norm.div (hAc w hw).norm (norm_ne_zero_iff.2 h)).smul (hAc w hw)
  set χ : ℝ → ℝ := fun t => min 1 |t| with hχ
  refine ⟨fun y => χ y.1 • A (e.symm y.2) + (1 - χ y.1) • N (e.symm y.2), ?_, ?_, ?_, ?_⟩
  · have hχc : Continuous fun y : ℝ × S' => χ y.1 := continuous_const.min continuous_fst.abs
    have hsc : ContinuousOn (fun y : ℝ × S' => e.symm y.2) (univ ×ˢ (e '' O)) :=
      (e.symm.continuous.comp continuous_snd).continuousOn
    have hsm : MapsTo (fun y : ℝ × S' => e.symm y.2) (univ ×ˢ (e '' O)) O := by
      rintro ⟨t, y⟩ ⟨-, w, hw, rfl⟩
      simpa using hw
    exact (hχc.continuousOn.smul (hAc.comp hsc hsm)).add
      ((continuous_const.sub hχc).continuousOn.smul (hNc.comp hsc hsm))
  · intro t w hw h
    simp only [e.symm_apply_apply, hN, smul_smul, ← add_smul, smul_eq_zero] at h
    by_cases hne : A w = 0
    · exact (hA0 w hw).1 hne
    · have hc := h.resolve_right hne
      exfalso
      have hd : 0 < ‖z₀ w‖ / ‖A w‖ := div_pos
        (norm_pos_iff.2 fun hz => hne ((hA0 w hw).2 ((hz₀0 w hw).1 hz))) (norm_pos_iff.2 hne)
      have h0 : 0 ≤ χ t := le_min zero_le_one (abs_nonneg t)
      have h1 : χ t ≤ 1 := min_le_left _ _
      rcases h1.lt_or_eq with hlt | heq
      · linarith [mul_pos (sub_pos.2 hlt) hd]
      · rw [heq] at hc; norm_num at hc
  · intro t ht
    have h1 : χ t = 1 := min_eq_left (by linarith)
    refine ⟨by simp [h1, (hA0 p hpO).2 rfl], ?_⟩
    -- the derivative of the inverse change
    set G₀ := fderiv ℝ F (φ p) with hG₀
    have hu₀ : ψ.symm (ψ (e p)) = e p := ψ.left_inv (mem_chart_source ℂ _)
    have hFp : F (φ p) = ψ (e p) := by simp only [hF, φ.left_inv hpO.1]
    have hsInv : ContDiffAt ℝ ∞ Finv (ψ (e p)) := by
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => e.symm (ψ.symm z)) (ψ (e p)) :=
        (e.symm.contMDiff _).comp _
          (((contMDiffOn_chart_symm (x := e p)) _ (mem_chart_target ℂ _)).contMDiffAt
            (ψ.open_target.mem_nhds (mem_chart_target ℂ _)))
      refine (ContMDiffAt.comp (ψ (e p)) ?_ h3).contDiffAt
      rw [hu₀, e.symm_apply_apply]
      exact ((contMDiffOn_chart (x := p)) _ hpO.1).contMDiffAt (φ.open_source.mem_nhds hpO.1)
    set H₀ := fderiv ℝ Finv (ψ (e p)) with hH₀
    have hH : HasFDerivAt Finv H₀ (ψ (e p)) := (hsInv.differentiableAt (by simp)).hasFDerivAt
    have hdet : H₀.det * G₀.det = 1 := by
      have hc := HasFDerivAt.comp (φ p) (g := Finv) (f := F) (hFp ▸ hH)
        ((hsF p hpO).differentiableAt (by simp)).hasFDerivAt
      have hid : (fun z : ℂ => z) =ᶠ[𝓝 (φ p)] Finv ∘ F := by
        filter_upwards [(φ.isOpen_image_of_subset_source hOo inter_subset_left).mem_nhds
          (mem_image_of_mem φ hpO)] with y hy
        obtain ⟨y, hy, rfl⟩ := hy
        simp only [comp_apply, hF, hFinv, φ.left_inv hy.1, ψ.left_inv hy.2, e.symm_apply_apply]
      have heq := (hasFDerivAt_id (φ p)).unique (hc.congr_of_eventuallyEq hid)
      show LinearMap.det _ * LinearMap.det _ = _
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, ← heq]
      exact LinearMap.det_id
    refine ⟨Complex.conjCLE.toContinuousLinearMap.comp
      (G₀.comp (Complex.conjCLE.toContinuousLinearMap.comp H₀)), ?_, ?_⟩
    · have : LinearMap.det (Complex.conjCLE.toContinuousLinearMap.comp
          (G₀.comp (Complex.conjCLE.toContinuousLinearMap.comp H₀))).toLinearMap = 1 := by
        rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
          ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp,
          LinearMap.det_comp, show (Complex.conjCLE.toContinuousLinearMap).toLinearMap =
            Complex.conjAe.toLinearMap from rfl, Complex.det_conjAe]
        linarith [show H₀.det * G₀.det = LinearMap.det H₀.toLinearMap * LinearMap.det G₀.toLinearMap
          from rfl, hdet]
      show 0 < LinearMap.det _
      rw [this]
      exact zero_lt_one
    · -- read in the chart, near that time
      have hinner : HasFDerivAt (fun z => conj (Finv z - φ p))
          (Complex.conjCLE.toContinuousLinearMap.comp H₀) (ψ (e p)) :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ (hH.sub_const (φ p))
      have hval : Finv (ψ (e p)) = φ p := by simp [hFinv, hu₀]
      have hfd : ContinuousAt (fun z => fderiv ℝ F (Finv z)) (ψ (e p)) :=
        ContinuousAt.comp (g := fderiv ℝ F)
          (by rw [hval]; exact ((hsF p hpO).fderiv_right (m := 0) (by simp)).continuousAt)
          hH.continuousAt
      have hmid := hasFDerivAt_clm_apply_zero hfd hinner (by simp [hval])
      rw [hval] at hmid
      have hout := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _ hmid).comp
        ((t, ψ (e p)) : ℝ × ℂ) (f := Prod.snd) hasFDerivAt_snd
      refine hout.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.abs.tendsto ((t, ψ (e p)) : ℝ × ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < |t| by linarith))] with u hu
      simp only [show χ u.1 = 1 from min_eq_left hu.le, one_smul, sub_self, zero_smul, add_zero]
      rfl
  · intro w hw
    have h0 : χ 0 = 0 := by simp [hχ]
    simp only [h0, zero_smul, zero_add, sub_zero, one_smul, e.symm_apply_apply]
    refine ⟨hNn w hw, ?_⟩
    have key : ∀ μ : ℝ, 0 < μ → conj (N w) = μ • fderiv ℝ F (φ w) (conj (z₀ w)) →
        ∃ μ : ℝ, 0 < μ ∧ tangentCoordChange 𝓘(ℝ, ℂ) (e p) (e w) (e w) (conj (N w)) =
          (μ • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w (tangentCoordChange 𝓘(ℝ, ℂ) p w w
            (conj (z₀ w))) : ℂ) : ℂ) := fun μ hμ he' => by
      refine ⟨μ, hμ, ?_⟩
      rw [he', map_smul]
      exact congrArg (μ • ·) (hG w hw _).symm
    by_cases h : A w = 0
    · refine key 1 one_pos ?_
      simp [hN, h, (hz₀0 w hw).2 ((hA0 w hw).1 h)]
    · refine key (‖z₀ w‖ / ‖A w‖) (div_pos
        (norm_pos_iff.2 fun hz => h ((hA0 w hw).2 ((hz₀0 w hw).1 hz))) (norm_pos_iff.2 h)) ?_
      simp [hN, hA, Complex.real_smul]

end Chart

/-- Two bubbles of one height and one modulus: the same two coefficients, not both zero. -/
theorem exists_bubble_coefficients {a a' : ℂ} (h : ‖a‖ = ‖a'‖) (b : ℝ) :
    ∃ r k : ℝ, bubble a b = (r, (k : ℂ) * conj a) ∧ bubble a' b = (r, (k : ℂ) * conj a') ∧
      (r = 0 → k ≠ 0 ∧ a ≠ 0) := by
  by_cases hb : b = 0
  · exact ⟨1, 0, by simp [bubble, hb], by simp [bubble, hb], fun h1 => absurd h1 one_ne_zero⟩
  have hsq : Complex.normSq a' = Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
  set n := Complex.normSq a + b * b with hn'
  have hn : n ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (mul_self_pos.2 hb)).ne'
  have e : ∀ c : ℂ, Complex.normSq c = Complex.normSq a → bubble c b =
      ((Complex.normSq a - b * b) / n, ((2 * b / n : ℝ) : ℂ) * conj c) := fun c hc => by
    rw [bubble, if_neg hb, turn]
    refine Prod.ext ?_ ?_
    · simp [EulerVect.spinorRotation_apply, hn', hc]
      field_simp
    · simp [EulerVect.spinorRotation_apply, hn', hc, Complex.real_smul]
      field_simp
  refine ⟨_, _, e a rfl, e a' hsq, fun hr => ⟨div_ne_zero (mul_ne_zero two_ne_zero hb) hn,
    fun ha => ?_⟩⟩
  rw [div_eq_zero_iff, ha, map_zero, zero_sub, neg_eq_zero, mul_self_eq_zero] at hr
  exact hb (hr.resolve_right hn)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **An explicit field of one generator.**  About each crossing there is a neighbourhood so that
discs, bumps, a frame and functions with positive zeros there give a field of the generator's
structure which is the field of the diagram on a given closed set off the trajectories and, on the
surface, the bubbles in the discs and the field elsewhere. -/
theorem exists_fields (D : BalancedDiagram γ) {x : D.Generator} {p : Fin D.size → D.Surface}
    (hp : SymmetricProductSpace.mk p = (x : D.SymProduct)) (hlow : ∀ k, p k ∈ range (D.lower k))
    {Z : Set M} (hZ : IsClosed Z)
    (hZp : ∀ k (c : ℝ → M), IsMIntegralCurve c D.field → c 0 = D.inclusion (p k) →
      Disjoint (closure (range c)) Z) :
    ∃ V : Fin D.size → Set D.Surface, (∀ k, IsOpen (V k) ∧ p k ∈ V k) ∧
      (Pairwise fun k l => Disjoint (V k) (V l)) ∧
      ∀ (U : Fin D.size → Set D.Surface) (b : Fin D.size → D.Surface → ℝ) (ξ : D.Surface → ℂ)
        (a : ℝ × D.Surface → ℂ),
        (∀ k, IsDisc (p k) (U k) (b k)) → (∀ k, U k ⊆ V k) →
        ContinuousOn (fun w => (⟨w, ξ w⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) (⋃ k, U k) →
        (∀ w ∈ ⋃ k, U k, ξ w ≠ 0) → (∀ k, ContinuousOn a (univ ×ˢ U k)) →
        (∀ k t, ∀ w ∈ U k, a (t, w) = 0 → w = p k) →
        (∀ k, ∀ t : ℝ, 2 ≤ |t| → a (t, p k) = 0 ∧ ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
          HasFDerivAt (fun u : ℝ × ℂ => a (u.1, (chartAt ℂ (p k)).symm u.2))
            (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, chartAt ℂ (p k) (p k))) →
        ∃ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hu : γ.IsBoundaryCompatible u),
          D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk γ u hu) ∧ (∀ q ∈ Z, u q = D.field q) ∧
          (∀ k, ∀ w ∈ U k, (u (D.inclusion w) : E3) =
            (bubble (a (0, w)) (b k w)).1 • (D.field (D.inclusion w) : E3) +
              (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion w ((bubble (a (0, w)) (b k w)).2 * ξ w) : E3)) ∧
          ∀ w ∉ ⋃ k, U k, u (D.inclusion w) = D.field (D.inclusion w) := by
  classical
  have := D.t2Space_surface
  obtain ⟨v, Θ, s, h⟩ := exists_isDiagramFlow D
  have hc : Continuous (flowMap D Θ) := h.continuous_flowMap
  have h0 : ∀ w, flowMap D Θ (0, w) = D.inclusion w := fun w => by simp [flowMap, h.flow.map_zero]
  obtain ⟨-, σ, -, hσ, hpi⟩ := D.exists_perm_mem_circles hp
  have horb : ∀ k, IsMIntegralCurve (fun t => flowMap D Θ (t, p k)) D.field := fun k =>
    h.isMIntegralCurve_flowMap (hlow k) (hσ k)
  obtain ⟨B, hBi, hBc, hBd, -⟩ := D.exists_balls_of_generator hp
    (c := fun k t => flowMap D Θ (t, p k)) horb (fun k => h0 (p k))
    (N := fun _ => Zᶜ) (fun _ => hZ.isOpen_compl)
    (fun k _ hq => disjoint_left.1 (hZp k _ (horb k) (h0 (p k))) hq)
  set N : Fin D.size ⊕ Fin D.size → Set M := fun i => {q | D.height q ≠ 0} ∩
    Sum.elim (fun k => interior (B k)) (fun j => interior (B (σ.symm j))) i
  obtain ⟨Φ, r, hS, hrN⟩ := exists_isSaddleBalls h (N := N) (by
    rintro (k | j) <;> refine IsOpen.mem_nhds
      ((isOpen_ne_fun D.isGradientLike.2.1.continuous continuous_const).inter isOpen_interior) ?_
    · exact ⟨(D.isGradientLike.2.2.2.2.1 k).2.ne,
        (hBc k).2 (h.saddle_mem_closure (hlow k) (hσ k)).1⟩
    · have h1 := (h.saddle_mem_closure (hlow (σ.symm j)) (hσ (σ.symm j))).2
      rw [σ.apply_symm_apply] at h1
      exact ⟨(D.isGradientLike.2.2.2.2.2.1 j).2.ne', (hBc _).2 h1⟩)
  have hcore : ∀ i, IsOpen (saddleCore D Φ r i) ∧ saddleCore D Φ r i ∈ 𝓝 (saddle D i) := fun i => by
    have ho : IsOpen (saddleCore D Φ r i) :=
      (Φ i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall
          (by linarith [hS.pos i]))).trans (hS.subset_target i))
    exact ⟨ho, ho.mem_nhds
      ⟨_, mem_ball_self (by linarith [hS.pos i]), (Φ i).left_inv' (hS.mem_source i)⟩⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (eventually_all.2 fun k =>
    h.eventually_flowMap_lower_mem k (hcore (Sum.inl k)).2)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
    h.eventually_flowMap_upper_mem j (hcore (Sum.inr j)).2)
  set T := max 1 (max (-t₀) t₁)
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : -t₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁ : t₁ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  choose N₀ hN₀o hN₀p hN₀b hN₀e hN₀l using fun k => exists_isOpen_tube h (hlow k) (hσ k)
    (hBc k).2 (hcore (Sum.inl k)).1 (hcore (Sum.inr (σ k))).1 (T := T)
    (fun t ht => by
      obtain ⟨z, hz⟩ := hlow k
      exact hz ▸ ht₀ t (by linarith [ht.2]) k z)
    (fun t ht => by
      obtain ⟨z, hz⟩ := hσ k
      exact hz ▸ ht₁ t (by linarith [ht.1]) (σ k) z)
  obtain ⟨sep, hsep, hsepd⟩ := (finite_range p).t2_separation
  refine ⟨fun k => N₀ k ∩ sep (p k),
    fun k => ⟨(hN₀o k).inter (hsep _).2, hN₀p k, (hsep _).1⟩,
    fun k l hkl => (hsepd (mem_range_self k) (mem_range_self l) (hpi.ne hkl)).mono
      inter_subset_right inter_subset_right, ?_⟩
  intro U b ξ a hd hUV hξ hξ0 hac ha0 had
  set W : Set D.Surface := ⋃ k, U k with hW
  have hWo : IsOpen W := isOpen_iUnion fun k => (hd k).isOpen
  set U' : D.Surface → Set D.Surface := Function.extend p U fun _ => ∅
  set b' : D.Surface → D.Surface → ℝ := Function.extend p b fun _ _ => 0
  have eU : ∀ k, U' (p k) = U k := fun k => hpi.extend_apply _ _ k
  have eb : ∀ k, b' (p k) = b k := fun k => hpi.extend_apply _ _ k
  have hd' : ∀ k, IsDisc (p k) (U' (p k)) (b' (p k)) := fun k => by rw [eU, eb]; exact hd k
  have hdis : ∀ k l, k ≠ l → Disjoint (U' (p k)) (U' (p l)) := fun k l hkl => by
    rw [eU, eU]
    exact (hsepd (mem_range_self k) (mem_range_self l) (hpi.ne hkl)).mono
      ((hUV k).trans inter_subset_right) ((hUV l).trans inter_subset_right)
  have hbox : ∀ k, ∀ t ∈ Icc (-T - 2) (T + 2), ∀ w ∈ U' (p k),
      (t, w) ∈ coordDomain D Θ W s ∧ flowMap D Θ (t, w) ∈ B k := fun k t ht w hw => by
    rw [eU] at hw
    exact ⟨⟨mem_iUnion.2 ⟨k, hw⟩, (hN₀b k t ht w (hUV k hw).1).1⟩, (hN₀b k t ht w (hUV k hw).1).2⟩
  obtain ⟨u, hu, hgs, heq⟩ := exists_isGeneratorSpinc_of_discs h hξ hξ0 hWo hS hT hp hlow σ hσ
    hBi hBd (fun k => (hBc k).2) (fun k => (hrN (Sum.inl k)).trans fun q hq => interior_subset hq.2)
    (fun k => (hrN (Sum.inr (σ k))).trans fun q hq => by
      have := interior_subset hq.2
      rwa [σ.symm_apply_apply] at this)
    hd' hdis hbox (fun k t ht w hw => hN₀e k t ht w (hUV k (eU k ▸ hw)).1)
    (fun k t ht w hw => hN₀l k t ht w (hUV k (eU k ▸ hw)).1)
    (fun k => (eU k).symm ▸ hac k) (fun k t w hw => ha0 k t w (eU k ▸ hw))
    (fun k t ht => had k t (by rw [ht]; linarith))
  have hball : ∀ q ∈ ⋃ i, interior (saddleBall D Φ r i), D.height q ≠ 0 ∧ q ∉ Z := fun q hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨h1, h2⟩ := hrN i (interior_subset hi)
    refine ⟨h1, ?_⟩
    rcases i with k | j <;> exact (hBc _).1 (interior_subset h2)
  set g : ℝ × D.Surface → ℝ × ℂ :=
    fun y => bubbleField (window T y.1) (a y) (discSum b' p y.2) with hg
  have hson : ∀ w, D.inclusion w ∉ ⋃ i, interior (saddleBall D Φ r i) := fun w hw =>
    (hball _ hw).1 (IsDiagramFlow.inclusion_mem w).2
  refine ⟨u, hu, hgs, fun q hq => ?_, fun k w hw => ?_, fun w hw => ?_⟩
  · rw [heq q fun hm => (hball q hm).2 hq]
    by_cases hqO : q ∈ flowMap D Θ '' coordDomain D Θ W s
    · obtain ⟨⟨t, w⟩, hy, rfl⟩ := hqO
      have hg1 : g (t, w) = (1, 0) := by
        by_cases ht : t ∈ Icc (-T - 2) (T + 2)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hy.1
          exact absurd hq ((hBc k).1 (hbox k t ht w ((eU k).symm ▸ hk)).2)
        · have h2 : T + 2 ≤ |t| := le_of_lt (not_le.1 fun hle =>
            ht ⟨by linarith [(abs_le.1 hle).1], (abs_le.1 hle).2⟩)
          simp [hg, bubbleField, window_of_le_abs h2]
      exact (patch_flowMap (g := g) h hy).trans ((congrArg (readout D Θ ξ (t, w)) hg1).trans
        ((readout_north h (t, w)).trans (h.eq_field _ hy.2.le)))
    · exact patch_of_notMem hqO
  · have hy : ((0 : ℝ), w) ∈ coordDomain D Θ W s := ⟨mem_iUnion.2 ⟨k, hw⟩, by
      rw [h0, (IsDiagramFlow.inclusion_mem w).2, abs_zero]; exact h.pos⟩
    have hsum' : discSum b' p w = b k w := by
      rw [discSum_of_mem hd' hdis ((eU k).symm ▸ hw), eb]
    have hgv : g (0, w) = bubble (a (0, w)) (b k w) := by
      simp [hg, bubbleField, window_of_abs_le (show |(0 : ℝ)| ≤ T by simp; linarith), hsum']
    have hz : ∀ z : ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (0, w)
        ((0 : ℝ), z) : E3) = (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion w z : E3) := fun z => by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun y : D.Surface => ((0 : ℝ), y)) w
          ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
        (hasMFDerivAt_const (0 : ℝ) w).prodMk (hasMFDerivAt_id w)
      have h2 := HasMFDerivAt.comp w (g := flowMap D Θ)
        ((h.contMDiff_flowMap (0, w)).mdifferentiableAt (by simp)).hasMFDerivAt h1
      rw [show (flowMap D Θ ∘ fun y : D.Surface => ((0 : ℝ), y)) = D.inclusion from funext h0] at h2
      exact (DFunLike.congr_fun h2.mfderiv z).symm
    have hdec : ∀ (c : ℝ) (z : ℂ), (readout D Θ ξ (0, w) (c, z) : E3) =
        c • (D.field (D.inclusion w) : E3) +
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion w (z * ξ w) : E3) := fun c z => by
      have hf : (v (flowMap D Θ (0, w)) : E3) = (D.field (D.inclusion w) : E3) := by
        rw [h0]
        exact h.eq_field _ (by rw [(IsDiagramFlow.inclusion_mem w).2, abs_zero]; exact h.pos.le)
      rw [← hf, ← h.mfderiv_flowMap_fst (0, w), ← hz, readout,
        show ((c, z * ξ w) : ℝ × ℂ) = c • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), z * ξ w) by
          refine Prod.ext ?_ ?_ <;> simp]
      exact (map_add _ _ _).trans (congrArg (· + _) (map_smul _ c _))
    have hpt : (u (flowMap D Θ (0, w)) : E3) = readout D Θ ξ (0, w) (bubble (a (0, w)) (b k w)) :=
      ((heq _ (h0 w ▸ hson w)).trans (patch_flowMap (g := g) h hy)).trans
        (congrArg (readout D Θ ξ (0, w)) hgv)
    have hu0 : (u (flowMap D Θ (0, w)) : E3) = (u (D.inclusion w) : E3) := by rw [h0]
    exact hu0.symm.trans (hpt.trans (hdec _ _))
  · rw [heq _ (hson w)]
    refine patch_of_notMem fun hqO => ?_
    obtain ⟨⟨t, y⟩, hy, hy'⟩ := hqO
    have := h.injective_flowMap (hy'.trans (h0 w).symm)
    exact hw (Prod.mk.inj this |>.2 ▸ hy.1)

end Matched

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Matched in
/-- **Matched fields.**  Generators of two diagrams with one surface and one set of crossings have
fields of their structures that are nowhere opposite along the surface, each equal to the field
of its diagram on a closed set off that diagram's trajectories of the crossings. -/
theorem exists_matched_fields {D D' : BalancedDiagram γ} (h : D.SameCurves D')
    {x : D.Generator} {x' : D'.Generator} {p : Fin D.size → D.Surface}
    {p' : Fin D'.size → D'.Surface} (hp : SymmetricProductSpace.mk p = (x : D.SymProduct))
    (hp' : SymmetricProductSpace.mk p' = (x' : D'.SymProduct))
    (hP : range (D.inclusion ∘ p) = range (D'.inclusion ∘ p'))
    {Z Z' : Set M} (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hZp : ∀ k (c : ℝ → M), IsMIntegralCurve c D.field → c 0 = D.inclusion (p k) →
      Disjoint (closure (range c)) Z)
    (hZp' : ∀ k (c : ℝ → M), IsMIntegralCurve c D'.field → c 0 = D'.inclusion (p' k) →
      Disjoint (closure (range c)) Z') :
    ∃ (u u' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hu : γ.IsBoundaryCompatible u)
      (hu' : γ.IsBoundaryCompatible u'),
      D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk γ u hu) ∧
      D'.IsGeneratorSpinc x' (SuturedManifold.Spinc.mk γ u' hu') ∧
      (∀ q ∈ Z, u q = D.field q) ∧ (∀ q ∈ Z', u' q = D'.field q) ∧
      ∀ z, ∀ τ ∈ Icc (0 : ℝ) 1,
        (1 - τ) • u (D.inclusion z) + τ • u' (D.inclusion z) ≠ 0 := by
  classical
  have := D.t2Space_surface
  -- tuples ordered by the lower circles
  obtain ⟨α, -, hα, -, hpinj⟩ := D.exists_perm_mem_circles hp
  obtain ⟨α', -, hα', -, hpinj'⟩ := D'.exists_perm_mem_circles hp'
  set q : Fin D.size → D.Surface := p ∘ α.symm with hq
  set q' : Fin D'.size → D'.Surface := p' ∘ α'.symm with hq'
  have hqx : SymmetricProductSpace.mk q = (x : D.SymProduct) :=
    ((SymmetricProductSpace.mk_eq_mk_iff p q).2 ⟨α.symm, rfl⟩).symm.trans hp
  have hqx' : SymmetricProductSpace.mk q' = (x' : D'.SymProduct) :=
    ((SymmetricProductSpace.mk_eq_mk_iff p' q').2 ⟨α'.symm, rfl⟩).symm.trans hp'
  obtain ⟨V, hV, hVd, hmk⟩ := exists_fields D hqx
    (fun k => by simpa [hq] using hα (α.symm k)) hZ fun k c hc h0 => hZp _ c hc h0
  obtain ⟨V', hV', hVd', hmk'⟩ := exists_fields D' hqx'
    (fun k => by simpa [hq'] using hα' (α'.symm k)) hZ' fun k c hc h0 => hZp' _ c hc h0
  -- the map of the surfaces
  obtain ⟨e, he⟩ := D.exists_surfaceDiffeomorph D' (Diffeomorph.refl _ M ∞)
    (by simpa using h.range_inclusion.symm)
  have he' : ∀ z, D'.inclusion (e z) = D.inclusion z := fun z => by simpa using he z
  have hrange : range (e ∘ q) = range q' := by
    apply D'.isEmbedding.injective.image_injective
    rw [← range_comp, ← range_comp,
      show D'.inclusion ∘ (e ∘ q) = (D.inclusion ∘ p) ∘ α.symm from funext fun k => he' _,
      show D'.inclusion ∘ q' = (D'.inclusion ∘ p') ∘ α'.symm from rfl,
      EquivLike.range_comp, EquivLike.range_comp, hP]
  have hqi : Injective q := hpinj.comp α.symm.injective
  have hqi' : Injective q' := hpinj'.comp α'.symm.injective
  set π : Fin D.size ≃ Fin D'.size := (Equiv.ofInjective (e ∘ q) (e.injective.comp hqi)).trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective q' hqi').symm) with hπ'
  have hπ : ∀ k, q' (π k) = e (q k) := fun k => by
    simp [hπ', Equiv.apply_ofInjective_symm hqi']
  -- the shared discs
  set U : Fin D.size → Set D.Surface := fun k =>
    (V k ∩ e ⁻¹' V' (π k)) ∩ ((chartAt ℂ (q k)).source ∩ e ⁻¹' (chartAt ℂ (e (q k))).source)
    with hU
  have hUo : ∀ k, IsOpen (U k) := fun k =>
    ((hV k).1.inter ((hV' (π k)).1.preimage e.continuous)).inter
      ((chartAt ℂ _).open_source.inter ((chartAt ℂ _).open_source.preimage e.continuous))
  have hUq : ∀ k, q k ∈ U k := fun k =>
    ⟨⟨(hV k).2, show e (q k) ∈ V' (π k) from hπ k ▸ (hV' (π k)).2⟩,
      mem_chart_source ℂ _, mem_chart_source ℂ (e (q k))⟩
  choose b hb using fun k => exists_isDisc (hUo k) (hUq k) fun w hw => hw.2.1
  have hUd : ∀ {k l w}, w ∈ U k → w ∈ U l → k = l := fun {k l w} hk hl =>
    by_contra fun hne => disjoint_left.1 (hVd hne) hk.1.1 hl.1.1
  choose A hAc hA0 hAd hA1 using fun k => exists_phase e (q k)
  let a : ℝ × D.Surface → ℂ := fun y =>
    if hy : ∃ k, y.2 ∈ U k then chartAt ℂ (q hy.choose) y.2 - chartAt ℂ (q hy.choose) (q hy.choose)
    else 0
  have ha : ∀ k t, ∀ w ∈ U k,
      a (t, w) = chartAt ℂ (q k) w - chartAt ℂ (q k) (q k) := fun k t w hw => by
    have hy : ∃ l, w ∈ U l := ⟨k, hw⟩
    simp only [a, dif_pos hy, hUd hy.choose_spec hw]
  let ξ : D.Surface → ℂ := fun w =>
    if hy : ∃ k, w ∈ U k then tangentCoordChange 𝓘(ℝ, ℂ) (q hy.choose) w w 1 else 1
  have hξ : ∀ k, ∀ w ∈ U k, ξ w = tangentCoordChange 𝓘(ℝ, ℂ) (q k) w w 1 := fun k w hw => by
    have hy : ∃ l, w ∈ U l := ⟨k, hw⟩
    simp only [ξ, dif_pos hy, hUd hy.choose_spec hw]
  set U' : Fin D'.size → Set D'.Surface := fun l => e '' U (π.symm l) with hU'
  have hmem' : ∀ {l w'}, w' ∈ U' l → e.symm w' ∈ U (π.symm l) := by
    rintro l _ ⟨w, hw, rfl⟩
    simpa using hw
  have hq'e : ∀ l, q' l = e (q (π.symm l)) := fun l => by rw [← hπ, π.apply_symm_apply]
  let a' : ℝ × D'.Surface → ℂ := fun y =>
    if hy : ∃ k, e.symm y.2 ∈ U k then A hy.choose y else 0
  have ha' : ∀ k t, ∀ w ∈ U k, a' (t, e w) = A k (t, e w) := fun k t w hw => by
    have hy : ∃ l, e.symm (e w) ∈ U l := ⟨k, by simpa using hw⟩
    have hcast : ∀ l, e.symm (e w) ∈ U l → w ∈ U l := fun l hl => by simpa using hl
    simp only [a', dif_pos hy, hUd (hcast _ hy.choose_spec) hw]
  let ξ' : D'.Surface → ℂ := fun w' =>
    if hy : ∃ k, e.symm w' ∈ U k then tangentCoordChange 𝓘(ℝ, ℂ) (e (q hy.choose)) w' w' 1 else 1
  have hξ' : ∀ k, ∀ w ∈ U k,
      ξ' (e w) = tangentCoordChange 𝓘(ℝ, ℂ) (e (q k)) (e w) (e w) 1 := fun k w hw => by
    have hy : ∃ l, e.symm (e w) ∈ U l := ⟨k, by simpa using hw⟩
    have hcast : ∀ l, e.symm (e w) ∈ U l → w ∈ U l := fun l hl => by simpa using hl
    simp only [ξ', dif_pos hy, hUd (hcast _ hy.choose_spec) hw]
  -- the field of `x`
  obtain ⟨u, hu, hgs, huZ, huU, huO⟩ := hmk U b ξ a hb (fun k w hw => hw.1.1)
    (fun w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      refine (((continuousOn_constField (q k)).1.mono fun y (hy : y ∈ U k) => hy.2.1).congr
        fun y hy => ?_).continuousAt ((hUo k).mem_nhds hk) |>.continuousWithinAt
      show (⟨y, ξ y⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface) = _
      rw [hξ k y hy])
    (fun w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      rw [hξ k w hk]
      exact (continuousOn_constField (q k)).2.1 w hk.2.1)
    (fun k => ((((chartAt ℂ (q k)).continuousOn.mono fun y (hy : y ∈ U k) => hy.2.1).comp
      continuous_snd.continuousOn fun y hy => hy.2).sub continuousOn_const).congr
        fun y hy => ha k y.1 y.2 hy.2)
    (fun k t w hw h0 => by
      rw [ha k t w hw, sub_eq_zero] at h0
      exact (chartAt ℂ (q k)).injOn hw.2.1 (mem_chart_source ℂ _) h0)
    (fun k t _ => by
      refine ⟨by rw [ha k t _ (hUq k), sub_self], ContinuousLinearMap.id ℝ ℂ, ?_, ?_⟩
      · exact one_pos.trans_eq LinearMap.det_id.symm
      set φ := chartAt ℂ (q k)
      have hev : (fun u : ℝ × ℂ => a (u.1, φ.symm u.2)) =ᶠ[𝓝 (t, φ (q k))]
          fun u : ℝ × ℂ => u.2 - φ (q k) := by
        filter_upwards [(continuous_snd.tendsto (t, φ (q k))).eventually
          ((φ.isOpen_image_of_subset_source (hUo k) fun y hy => hy.2.1).mem_nhds
            (mem_image_of_mem φ (hUq k)))] with u hu
        obtain ⟨y, hy, hyu⟩ := hu
        rw [← hyu, φ.left_inv hy.2.1, ha k u.1 y hy]
      exact (hasFDerivAt_snd.sub_const _).congr_of_eventuallyEq hev)
  -- the field of `x'`
  obtain ⟨u', hu', hgs', huZ', huU', huO'⟩ := hmk' U' (fun l => b (π.symm l) ∘ e.symm) ξ' a'
    (fun l => by
      have hk := hb (π.symm l)
      refine ⟨e.toHomeomorph.isOpenMap _ hk.isOpen, ⟨_, hk.mem, (hq'e l).symm⟩, ?_,
        hk.continuous.comp e.symm.continuous, ?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [hq'e l]
        exact hw.2.2
      · rw [hq'e l]
        have ht : Tendsto e.symm (𝓝 (e (q (π.symm l)))) (𝓝 (q (π.symm l))) := by
          simpa using e.symm.continuous.tendsto (e (q (π.symm l)))
        exact ht.eventually hk.eventually_one
      · intro y hy
        refine ⟨e.symm y, hk.tsupport_subset ?_, e.apply_symm_apply y⟩
        exact (tsupport_comp_subset_preimage _ e.symm.continuous) hy
      · exact hk.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph)
    (fun l => by
      rintro _ ⟨w, hw, rfl⟩
      simpa using hw.1.2)
    (fun w hw => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hw
      have hsub : ∀ y ∈ U' l, y ∈ (chartAt ℂ (e (q (π.symm l)))).source := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz.2.2
      refine (((continuousOn_constField (e (q (π.symm l)))).1.mono hsub).congr
        fun y hy => ?_).continuousAt ((e.toHomeomorph.isOpenMap _ (hUo _)).mem_nhds hl)
        |>.continuousWithinAt
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hξ' _ z hz])
    (fun w hw => by
      obtain ⟨l, ⟨z, hz, rfl⟩⟩ := mem_iUnion.1 hw
      rw [hξ' _ z hz]
      exact (continuousOn_constField _).2.1 _ hz.2.2)
    (fun l => ((hAc (π.symm l)).mono (prod_mono subset_rfl
      (image_mono fun y (hy : y ∈ U (π.symm l)) => hy.2))).congr (by
        rintro ⟨t, _⟩ ⟨-, w, hw, rfl⟩
        exact ha' _ t w hw))
    (fun l t => by
      rintro _ ⟨w, hw, rfl⟩ h0
      rw [ha' _ t w hw] at h0
      rw [hA0 _ t w hw.2 h0, hq'e])
    (fun l t ht => by
      obtain ⟨h0, L, hL, hd⟩ := hAd (π.symm l) t ht
      rw [hq'e l]
      refine ⟨(ha' _ t _ (hUq _)).trans h0, L, hL, hd.congr_of_eventuallyEq ?_⟩
      set ψ := chartAt ℂ (e (q (π.symm l)))
      filter_upwards [(continuous_snd.tendsto (t, ψ (e (q (π.symm l))))).eventually
        ((ψ.isOpen_image_of_subset_source (e.toHomeomorph.isOpenMap _ (hUo (π.symm l))) (by
          rintro _ ⟨y, hy, rfl⟩; exact hy.2.2)).mem_nhds
          ⟨_, ⟨_, hUq _, rfl⟩, rfl⟩)] with u hu
      obtain ⟨_, ⟨y, hy, rfl⟩, hyu⟩ := hu
      rw [← hyu, show ψ.symm (ψ (e.toHomeomorph y)) = e y from ψ.left_inv hy.2.2, ha' _ _ y hy])
  refine ⟨u, u', hu, hu', hgs, hgs', huZ, huZ', fun z τ hτ h0 => ?_⟩
  -- along the surface
  set ι : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z
  set f : E3 := D.field (D.inclusion z)
  set f' : E3 := D'.field (D.inclusion z)
  set l : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D.inclusion z)
  have hlf : 0 < l f := by
    have := BalancedDiagram.mfderiv_height_map_field_pos (D := D) (D' := D')
      (Diffeomorph.refl _ M ∞) (by simp) (fun i => by simp) e he z
    exact this
  have hlf' : 0 < l f' := by
    have := D'.mfderiv_height_field_pos (e z)
    rw [he' z] at this
    exact this
  have hlι : ∀ v, l (ι v) = 0 := fun v => by
    have h0' : D'.height ∘ D.inclusion = fun _ => (0 : ℝ) := funext fun y =>
      (D'.range_inclusion.subset (h.range_inclusion.symm.subset (mem_range_self y))).2
    have h1 := mfderiv_comp_apply z ((D'.isGradientLike.2.1 _).mdifferentiableAt (by simp))
      ((D.contMDiff z).mdifferentiableAt (by simp)) v
    rw [h0', mfderiv_const] at h1
    exact h1.symm
  have hcomb : 0 < (1 - τ) * l f + τ * l f' := by
    rcases hτ.1.lt_or_eq with h1 | h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hτ.2]) hlf.le) (mul_pos h1 hlf')
    · rw [← h1]; simpa using hlf
  by_cases hz : ∃ k, z ∈ U k
  · obtain ⟨k, hk⟩ := hz
    obtain ⟨hn, μ, hμ, hAv⟩ := hA1 k z hk.2
    obtain ⟨r, c, hb1, hb2, hr⟩ := exists_bubble_coefficients (a := a (0, z)) (a' := a' (0, e z))
      (by rw [ha k 0 z hk, ha' k 0 z hk, hn]) (b k z)
    have hu1 := huU k z hk
    have hu2 := huU' (π k) (e z) ⟨z, by simpa using hk, rfl⟩
    simp only [comp_apply, e.symm_apply_apply, π.symm_apply_apply, hb2] at hu2
    simp only [hb1] at hu1
    set w₀ : ℂ := tangentCoordChange 𝓘(ℝ, ℂ) (q k) z z
      (conj (chartAt ℂ (q k) z - chartAt ℂ (q k) (q k))) with hw₀
    have e1 : ((c : ℂ) * conj (a (0, z))) * ξ z = c • w₀ := by
      rw [ha k 0 z hk, hξ k z hk, mul_assoc, (continuousOn_constField (q k)).2.2 z hk.2.1,
        Complex.real_smul]
    have e2 : ((c : ℂ) * conj (a' (0, e z))) * ξ' (e z) =
        (c * μ) • (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z w₀ : ℂ) := by
      rw [ha' k 0 z hk, hξ' k z hk, mul_assoc,
        (continuousOn_constField (e (q k))).2.2 (e z) hk.2.2, hAv]
      exact (show ∀ X : ℂ, (c : ℂ) * (μ • X) = (c * μ) • X from fun X => by
        simp only [Complex.real_smul]; push_cast; ring) _
    have e3 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion (e z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z v) : E3) = ι v := fun v => by
      have h1 := mfderiv_comp_apply z ((D'.contMDiff (e z)).mdifferentiableAt (by simp))
        ((e.contMDiff z).mdifferentiableAt (by simp)) v
      rw [show D'.inclusion ∘ e = D.inclusion from funext he'] at h1
      exact h1.symm
    have hU1 : (u (D.inclusion z) : E3) = r • f + c • ι w₀ := by
      rw [hu1, e1]; exact congrArg _ (ι.map_smul c w₀)
    have hU2 : (u' (D.inclusion z) : E3) = r • f' + (c * μ) • ι w₀ := by
      have hfe : (D'.field (D'.inclusion (e z)) : E3) = f' ∧
          (u' (D'.inclusion (e z)) : E3) = (u' (D.inclusion z) : E3) := by
            rw [he' z]; exact ⟨rfl, rfl⟩
      rw [← hfe.2, hu2, hfe.1, e2, ← e3]
      exact congrArg _ ((mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion (e z)).map_smul _ _)
    have hsum : ((1 - τ) * r) • f + (τ * r) • f' + ((1 - τ) * c + τ * (c * μ)) • ι w₀ =
        (0 : E3) := by
      have h1 : (1 - τ) • (r • f + c • ι w₀) + τ • (r • f' + (c * μ) • ι w₀) = (0 : E3) :=
        (congrArg₂ (fun A B : E3 => (1 - τ) • A + τ • B) hU1 hU2).symm.trans h0
      refine Eq.trans ?_ h1
      module
    have hl := congrArg l hsum
    simp only [map_add, map_smul, hlι, smul_eq_mul, mul_zero, add_zero, map_zero] at hl
    have hr0 : r = 0 := (mul_eq_zero.1 (show r * ((1 - τ) * l f + τ * l f') = 0 by
      rw [← hl]; ring)).resolve_right hcomb.ne'
    obtain ⟨hc, haz⟩ := hr hr0
    rw [hr0, mul_zero, mul_zero, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at hsum
    refine hsum.elim (fun h1 => hc ((mul_eq_zero.1 (show c * ((1 - τ) + τ * μ) = 0 by
      rw [← h1]; ring)).resolve_right ?_)) fun h1 => haz ?_
    · rcases hτ.1.lt_or_eq with h2 | h2
      · exact (add_pos_of_nonneg_of_pos (by linarith [hτ.2]) (mul_pos h2 hμ)).ne'
      · rw [← h2]; norm_num
    · have hw0 : w₀ = 0 := D.injective_mfderiv z (h1.trans (map_zero ι).symm)
      rw [ha k 0 z hk]
      exact (map_eq_zero (starRingEnd ℂ)).1
        (injective_tangentCoordChange (q k) hk.2.1 (hw0.trans (map_zero _).symm))
  · have hz' : z ∉ ⋃ k, U k := fun hm => hz (mem_iUnion.1 hm)
    have hez : e z ∉ ⋃ l, U' l := fun hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hz ⟨_, e.symm_apply_apply z ▸ hmem' hl⟩
    have hU1 : (u (D.inclusion z) : E3) = f := huO z hz'
    have hU2 : (u' (D.inclusion z) : E3) = f' := by
      have := huO' (e z) hez
      rwa [he' z] at this
    have h1 : (1 - τ) • f + τ • f' = (0 : E3) :=
      (congrArg₂ (fun A B : E3 => (1 - τ) • A + τ • B) hU1 hU2).symm.trans h0
    have hl := congrArg l h1
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at hl
    exact hcomb.ne' hl

end FarFloer.Sutured
