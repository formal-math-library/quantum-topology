/-
Bounds for a curve with a transverse frame near the points of the surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.MovedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalQuotients
import Canon.Lemmas.FloerApplications.Taubes.Surface.SmoothField

/-!
# Bounds near a point of the surface

Near each point of the punctured surface a holomorphic curve with a transverse frame is bounded in a
chart, with its derivatives.  The bounds are uniform, also near the critical points of the curve.

## Main results

* `FarFloer.Taubes.exists_eventually_hasMFDerivAt_le`: derivatives near an immersion.
* `FarFloer.Taubes.exists_eventually_isBoundedAt`: sections near a point.
* `FarFloer.Taubes.IsTransverseFrame.exists_eventually_isBoundedFrameAt`: the bounds.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Ratio

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : S → F} {g : S → G} {z₀ : S}

private theorem exists_eventually_mfderiv_eq (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f z₀) :
    ∃ L : S → ℂ →L[ℝ] F, ContinuousAt L z₀ ∧ ∀ᶠ z in 𝓝 z₀, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f z
      ((L z).comp (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z)) := by
  set φ := chartAt ℂ z₀
  have hs := mem_chart_source ℂ z₀
  have h0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f (φ.symm (φ z₀)) := by rwa [φ.left_inv hs]
  have h1 : ContDiffAt ℝ ∞ (fun w => f (φ.symm w)) (φ z₀) :=
    (h0.comp (φ z₀) ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hs)))).contDiffAt
  have hφ := φ.continuousAt hs
  refine ⟨fun z => fderiv ℝ (fun w => f (φ.symm w)) (φ z),
    ContinuousAt.comp (f := φ) ((h1.fderiv_right (m := 0) (by simp)).continuousAt) hφ, ?_⟩
  filter_upwards [hφ.eventually ((h1.of_le (m := 1) (by simp)).eventually (by simp)),
    φ.open_source.mem_nhds hs] with z hz hzs
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) :=
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ z₀) hzs).hasMFDerivAt
  refine ((hz.differentiableAt one_ne_zero).hasFDerivAt.hasMFDerivAt.comp z
    h2).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hzs] with y hy
  exact congrArg f (φ.left_inv hy).symm

/-- **Derivatives near an immersion** are bounded by that of the immersion. -/
theorem exists_eventually_hasMFDerivAt_le (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f z₀)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) ∞ g z₀)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) g z₀)) : ∃ C, ∀ᶠ z in 𝓝 z₀,
      ∃ (D : ℂ →L[ℝ] F) (D' : ℂ →L[ℝ] G), HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f z D ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) g z D' ∧ ∀ a, ‖D a‖ ≤ C * ‖D' a‖ := by
  obtain ⟨L, hL, hf⟩ := exists_eventually_mfderiv_eq hf
  obtain ⟨L', hL', hg⟩ := exists_eventually_mfderiv_eq hg
  have h1 : Function.Injective (L' z₀) := by
    have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z₀ = ContinuousLinearMap.id ℝ ℂ :=
      (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ z₀)).trans
        (ContinuousLinearMap.ext fun w => tangentCoordChange_self (mem_extChartAt_source z₀))
    have h2 := hg.self_of_nhds.mfderiv
    rw [h1] at h2
    rw [h2] at hi
    exact hi
  obtain ⟨c, hc, h3⟩ : ∃ c : ℝ, 0 < c ∧ ∀ b, ‖b‖ ≤ c * ‖L' z₀ b‖ := by
    obtain ⟨c, hc, h2⟩ := (L' z₀ : ℂ →ₗ[ℝ] G).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h1)
    exact ⟨c, hc, fun b => by simpa using h2.le_mul_dist b 0⟩
  refine ⟨(‖L z₀‖ + 1) * (2 * c), ?_⟩
  filter_upwards [hf, hg, hL.norm.eventually_lt continuousAt_const (lt_add_one _),
    hL'.eventually (ball_mem_nhds (L' z₀) (show 0 < (2 * c)⁻¹ by positivity))]
    with z hf hg h4 h5
  refine ⟨_, _, hf, hg, fun a => ?_⟩
  set b := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) a
  change ‖L z b‖ ≤ _ * ‖L' z b‖
  have h6 : ‖b‖ ≤ 2 * c * ‖L' z b‖ := by
    have h7 := ((L' z - L' z₀).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.1 h5).le (norm_nonneg _))
    have h8 := norm_sub_norm_le (L' z₀ b) (L' z b)
    rw [norm_sub_rev] at h8
    rw [sub_apply] at h7
    have h9 := mul_le_mul_of_nonneg_left (h8.trans h7) hc.le
    have h10 : c * ((2 * c)⁻¹ * ‖b‖) = ‖b‖ / 2 := by field_simp
    linarith [h3 b]
  refine ((L z).le_opNorm b).trans ((mul_le_mul h4.le h6 (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

end Ratio

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {v : Parametrisation M} {z₀ : v.Domain}
  {η : v.Domain → ℝ × Space}

theorem contMDiffAt_chart {z : v.Domain}
    (hv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞
      (fun y => ((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2)) z := by
  rw [extChartAt_source] at hx
  exact hv.fst.prodMk_space ((contMDiffAt_extChartAt' hx).comp z hv.snd)

theorem IsSmoothAlong.contMDiffAt_chartSection {U : Set v.Domain} (hη : IsSmoothAlong v η U)
    {z : v.Domain} (hU : U ∈ 𝓝 z) (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ (chartSection x₀ v η) z := by
  have h1 := hη.2.contMDiffAt hU
  rw [(trivializationAt Space (TangentSpace (𝓡 3)) x₀).contMDiffAt_iff (by
    rw [extChartAt_source] at hx
    simpa using hx)] at h1
  exact (hη.1.contMDiffAt hU).prodMk_space h1.2

/-- **Sections near a point** at which the curve is an immersion or the section comes from a vector
field. -/
theorem exists_eventually_isBoundedAt [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] {U : Set v.Domain}
    (hU : IsOpen U) (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map U)
    (hη : IsSmoothAlong v η U) (hz₀ : z₀ ∈ U) (hx : (v.map z₀).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (h : Function.Injective (curveDeriv v z₀) ∨ IsPullbackAt v η z₀) :
    ∃ C, ∀ᶠ z in 𝓝 z₀, IsBoundedAt x₀ v η C z := by
  have h0 := hv.contMDiffAt (hU.mem_nhds hz₀)
  have h1 := hη.contMDiffAt_chartSection (hU.mem_nhds hz₀) hx
  have h2 := contMDiffAt_chart h0 hx
  have h3 : ∀ᶠ z in 𝓝 z₀, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (fun y => ((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2)) z (chartVelocity x₀ v z) := by
    filter_upwards [hU.mem_nhds hz₀, h0.snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds hx)] with z hz hzx
    exact hasMFDerivAt_chart ((hv.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)) hzx
  have h4 : ∃ C, ∀ᶠ z in 𝓝 z₀, ∃ D : ℂ →L[ℝ] ℝ × Space,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v η) z D ∧
        ∀ a, ‖D a‖ ≤ C * ‖chartVelocity x₀ v z a‖ := by
    obtain hi | ⟨c, V, hV, hVη⟩ := h
    · obtain ⟨C, hC⟩ := exists_eventually_hasMFDerivAt_le h1 h2 (by
        rw [h3.self_of_nhds.mfderiv]
        refine (injective_iff_map_eq_zero (chartVelocity x₀ v z₀)).2 fun a ha => ?_
        by_contra h4
        exact lineChange_ne_zero (mem_extChartAt_source _) hx (fun h5 => h4 (hi (h5.trans
          (map_zero _).symm))) ha)
      refine ⟨C, ?_⟩
      filter_upwards [hC, h3] with z ⟨D, D', hD, hD', h4⟩ h5
      exact ⟨D, hD, hasMFDerivAt_unique h5 hD' ▸ h4⟩
    · let W (y : Space) : Space :=
        let x := (extChartAt (𝓡 3) x₀).symm y
        tangentCoordChange (𝓡 3) x x₀ x (V x)
      have hO := isOpen_extChartAt_target (I := 𝓡 3) x₀
      have hW : ContDiffOn ℝ ∞ W (extChartAt (𝓡 3) x₀).target := by
        have h4 := hV.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀)
        rw [(trivializationAt Space (TangentSpace (𝓡 3)) x₀).contMDiffOn_iff fun y hy => by
          have h5 := (extChartAt (𝓡 3) x₀).map_target hy
          rw [extChartAt_source] at h5
          simpa using h5] at h4
        exact h4.2.contDiffOn
      have hy := (extChartAt (𝓡 3) x₀).map_source hx
      refine ⟨‖fderiv ℝ W (extChartAt (𝓡 3) x₀ (v.map z₀).2)‖ + 1, ?_⟩
      filter_upwards [h3, h2.continuousAt.snd.eventually (((hW.continuousOn_fderiv_of_isOpen hO
        (by simp)).continuousAt (hO.mem_nhds hy)).norm.eventually_lt continuousAt_const
          (lt_add_one _)), h2.continuousAt.snd.preimage_mem_nhds (hO.mem_nhds hy),
            hVη.eventually_nhds, hU.mem_nhds hz₀, h0.snd.continuousAt.preimage_mem_nhds
              ((isOpen_extChartAt_source x₀).mem_nhds hx)] with z h4 h5 h6 h7 h8 h8'
      have h9 : HasFDerivAt (fun p : ℝ × Space => W p.2)
          ((fderiv ℝ W (extChartAt (𝓡 3) x₀ (v.map z).2)).comp (.snd ℝ ℝ Space))
          ((v.map z).1, extChartAt (𝓡 3) x₀ (v.map z).2) :=
        HasFDerivAt.comp (g := W) (f := Prod.snd) _ ((hW.contDiffAt (hO.mem_nhds
          h6)).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
      refine ⟨_, (((hasFDerivAt_const c _).prodMk h9).hasMFDerivAt.comp z
        h4).congr_of_eventuallyEq ?_, fun a => ?_⟩
      · filter_upwards [h7, (hv.contMDiffAt (hU.mem_nhds h8)).snd.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source x₀).mem_nhds h8')] with y hy hyx
        change lineChange _ _ _ (η y) = (c, W (extChartAt (𝓡 3) x₀ (v.map y).2))
        rw [hy]
        refine Prod.ext rfl ?_
        dsimp only [W]
        rw [(extChartAt (𝓡 3) x₀).left_inv hyx]
        rfl
      · change ‖((0 : ℝ), fderiv ℝ W (extChartAt (𝓡 3) x₀ (v.map z).2)
          (chartVelocity x₀ v z a).2)‖ ≤ _
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul h5.le (norm_snd_le _) (norm_nonneg _) (by positivity))
  obtain ⟨C, hC⟩ := h4
  refine ⟨max C (‖chartSection x₀ v η z₀‖ + 1), ?_⟩
  filter_upwards [hC, h1.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)]
    with z ⟨D, hD, h4⟩ h5
  exact ⟨h5.le.trans (le_max_right _ _), D, hD, fun a => (h4 a).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

/-- A vector that is constant in a chart is smooth along the curve. -/
theorem isSmoothAlong_lineChange {U : Set v.Domain}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map U)
    (hx : ∀ z ∈ U, (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (w : ℝ × Space) :
    IsSmoothAlong v (fun z => lineChange x₀ (v.map z).2 (v.map z).2 w) U := by
  refine ⟨contMDiffOn_const, ?_⟩
  rw [(trivializationAt Space (TangentSpace (𝓡 3)) x₀).contMDiffOn_iff fun z hz => by
    have h1 := hx z hz
    rw [extChartAt_source] at h1
    simpa using h1]
  refine ⟨contMDiff_snd.comp_contMDiffOn hv, (contMDiffOn_const (c := w.2)).congr fun z hz => ?_⟩
  exact (tangentCoordChange_comp ⟨⟨hx z hz, mem_extChartAt_source _⟩, hx z hz⟩).trans
    (tangentCoordChange_self (hx z hz))

variable {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The quotients by the tangent planes are bounded, also near the critical points. -/
theorem IsTransverseFrame.exists_eventually_norm_normalQuotient_le (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hz₀ : z₀ ∈ v.interior) (hx : (v.map z₀).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    ∃ C, ∀ᶠ z in 𝓝 z₀, z ∈ immersedPart v → ∀ w,
      ‖normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2 w)‖ ≤ C * ‖w‖ := by
  have := hv.isCurve.2.1
  have hvs := hv.isCurve.2.2.2.2.1
  obtain ⟨U, hU, hzU, hUi, -, hq⟩ := hv.exists_quotient hα hJ hz₀
  have hW := (contMDiff_snd.comp_contMDiffOn (hvs.mono hUi)).continuousOn.isOpen_inter_preimage hU
    (isOpen_extChartAt_source (I := 𝓡 3) x₀)
  set W := U ∩ (fun z => (v.map z).2) ⁻¹' (extChartAt (𝓡 3) x₀).source
  let b := Module.finBasis ℝ (ℝ × Space)
  choose g hg hgi _ using fun i => hq _ W hW inter_subset_left (isSmoothAlong_lineChange (x₀ := x₀)
    (hvs.mono (inter_subset_left.trans hUi)) (fun z hz => hz.2) (b i))
  obtain ⟨C, hC, hb⟩ := b.exists_opNorm_le (F := ℂ)
  refine ⟨C * ∑ i, (‖g i z₀‖ + 1), ?_⟩
  filter_upwards [hW.mem_nhds ⟨hzU, hx⟩, eventually_all.2 fun i => ((hg i).continuousOn.continuousAt
    (hW.mem_nhds ⟨hzU, hx⟩)).norm.eventually_lt continuousAt_const (lt_add_one _)]
    with z hz h1 hzi w
  have hhz := hv.isCurve.2.2.2.2.2.1 z hzi.1
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hzi.2 (h.trans (map_zero _).symm))
  let L : ℝ × Space →L[ℝ] ℂ := (quotientMap α J (v.map z).2 (normalPart α J v z (e z))).comp
    (lineChange x₀ (v.map z).2 (v.map z).2)
  have hL (w : ℝ × Space) :
      normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2 w) = L w :=
    normalQuotient_eq_quotientMap hα hJ hhz h0 _
  rw [hL]
  refine (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right (hb (by positivity) fun i => ?_)
    (norm_nonneg _))
  rw [← hL, ← hgi i z ⟨hz, hzi⟩]
  exact (h1 i).le.trans (Finset.single_le_sum (f := fun i => ‖g i z₀‖ + 1)
    (fun i _ => by positivity) (Finset.mem_univ i))

theorem IsBoundedFrameAt.mono {K : Set Space} {C C' g g' : ℝ} {z : v.Domain}
    (h : IsBoundedFrameAt α J x₀ K v e X τ C g z) (hC : C ≤ C') (hg : C * g ≤ C' * g') :
    IsBoundedFrameAt α J x₀ K v e X τ C' g' z where
  mem_source := h.mem_source
  mem := h.mem
  isBoundedAt := h.isBoundedAt.mono hC
  isBoundedAt_family i := (h.isBoundedAt_family i).mono hg
  norm_normalQuotient_le w := (h.norm_normalQuotient_le w).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  norm_chartVelocity_le := h.norm_chartVelocity_le.trans hC
  norm_chartEndomorphism_le := h.norm_chartEndomorphism_le.trans hg

/-- **Bounds near a point of the surface.** -/
theorem IsTransverseFrame.exists_eventually_isBoundedFrameAt (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hτ : IsCriticalFamily α J v e X τ) (hz₀ : z₀ ∈ v.interior) (δ : ℝ) :
    ∃ (K : Set Space) (C : ℝ), IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) (v.map z₀).2).target ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ immersedPart v →
        IsBoundedFrameAt α J (v.map z₀).2 K v e X τ C (heightWeight v δ z) z := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := SmoothEmbedding.isManifold_real v.Domain
  have hvs := hv.isCurve.2.2.2.2.1
  have hx := mem_extChartAt_source (I := 𝓡 3) (v.map z₀).2
  have h0 := hvs.contMDiffAt (isOpen_punctured.mem_nhds hz₀)
  obtain ⟨r, hr, hrK⟩ := nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓡 3) (v.map z₀).2).mem_nhds (mem_extChartAt_target _))
  have hb {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior)
      (h : z₀ ∈ v.interior \ immersedPart v → IsPullbackAt v η z₀) :=
    exists_eventually_isBoundedAt isOpen_punctured hvs hη hz₀ hx (or_iff_not_imp_left.2 fun h1 =>
      h ⟨hz₀, fun h2 => h1 h2.2⟩)
  obtain ⟨C₁, h1⟩ := hb hv.isSmoothAlong fun h => (hv.isPullbackAt z₀ h).1
  choose C₂ h2 using fun i => hb (hτ.isSmoothAlong i) (hτ.isPullbackAt i z₀)
  obtain ⟨C₃, h3⟩ := hv.exists_eventually_norm_normalQuotient_le hα hJ hz₀ hx
  have h4 := ((isSmoothAlong_curveDeriv isOpen_punctured hvs
    hv.isSurfaceField.contMDiffOn).contMDiffAt_chartSection (isOpen_punctured.mem_nhds hz₀)
      hx).continuousAt
  obtain ⟨C₄, h5⟩ := (isCompact_closedBall _ r).exists_bound_of_continuousOn
    ((hJ.1 (v.map z₀).2).continuousOn.mono hrK)
  have h6 : ContinuousAt (heightWeight v δ) z₀ :=
    ((continuousAt_const (y := -δ)).mul h0.continuousAt.fst.abs).rexp
  have h7 : 0 < heightWeight v δ z₀ := Real.exp_pos _
  set b := ‖chartSection (v.map z₀).2 v (fun z => curveDeriv v z (X z)) z₀‖ + 1
  set B := |C₁| + ∑ i, |C₂ i| + |C₃| + b + |C₄| * b
  have hB : 0 ≤ B := by positivity
  have hB₂ : 0 ≤ ∑ i, |C₂ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB₄ : 0 ≤ |C₄| * b := by positivity
  have hb : 0 ≤ b := by positivity
  refine ⟨_, max B (B / (heightWeight v δ z₀ / 2)), isCompact_closedBall _ r, hrK, ?_⟩
  have h8 := (contMDiffAt_chart h0 hx).continuousAt.snd
  filter_upwards [h1, eventually_all.2 h2, h3, h4.norm.eventually_lt continuousAt_const
    (lt_add_one _), h8.eventually (closedBall_mem_nhds _ hr), continuousAt_const.eventually_lt h6
      (half_lt_self h7), h0.snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds hx)]
    with z h1 h2 h3 h4 h8 h9 h10 hz
  have h11 : IsBoundedFrameAt α J (v.map z₀).2 (closedBall _ r) v e X τ B 1 z :=
    { mem_source := h10
      mem := h8
      isBoundedAt := h1.mono (by linarith [le_abs_self C₁, abs_nonneg C₃])
      isBoundedAt_family i := (h2 i).mono (by
        have h12 := Finset.single_le_sum (f := fun i => |C₂ i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
        linarith [le_abs_self (C₂ i), abs_nonneg C₃, abs_nonneg C₁])
      norm_normalQuotient_le w := (h3 hz w).trans (mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self C₃, abs_nonneg C₁]) (norm_nonneg _))
      norm_chartVelocity_le := h4.le.trans (by linarith [abs_nonneg C₃, abs_nonneg C₁])
      norm_chartEndomorphism_le := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul ((h5 _ h8).trans
          (le_abs_self C₄)) ((norm_snd_le _).trans h4.le) (norm_nonneg _) (abs_nonneg _)).trans ?_)
        linarith [abs_nonneg C₃, abs_nonneg C₁] }
  refine h11.mono (le_max_left _ _) ?_
  refine ((mul_one B).trans (div_mul_cancel₀ B (half_pos h7).ne').symm).trans_le ?_
  exact mul_le_mul (le_max_right _ _) h9.le (half_pos h7).le (hB.trans (le_max_left _ _))

end FarFloer.Taubes
