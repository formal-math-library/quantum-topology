/-
Compact families of complex structures of the torus tame its area form uniformly.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusTarget

/-!
# Uniform taming on the torus

A tangent vector of the torus has the same coordinate in all charts, so a continuous family of
complex structures is a family of matrices that depend continuously on the member and the point.
If the family is compact and compatible with the orientation, then the area form is bounded below
on all vectors and their images.

## Main results

* `FurtherProofs.FloerNaturality.continuous_torusField`: joint continuity of the matrices.
* `FurtherProofs.FloerNaturality.exists_forall_le_im`: the bound.
-/

open Set Metric Filter FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {κ : Type*} [TopologicalSpace κ] {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}

/-- **A continuous family of complex structures of the torus** is a family of matrices that depend
continuously on the member and the point. -/
theorem continuous_torusField (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) fun _ => P i) :
    Continuous fun q : κ × AngleTorus => (show ℂ →L[ℝ] ℂ from P q.1 q.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨i₀, y₀⟩ => ?_
  let P' : κ → EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus := fun i _ => P i
  have hP' : Continuous P' := continuous_induced_rng.1 hP
  set φ := chartAt ℂ y₀
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ AngleTorus :=
    IsManifold.chart_mem_maximalAtlas y₀
  have h := continuousOn_chartCoeff_pathFamily hP' hac hφ 0
  have hy₀ : y₀ ∈ φ.source := mem_chart_source ℂ y₀
  have hc : ∀ i, ∀ y ∈ φ.source, chartCoeff φ (pathFamily P' i) ((0, 0), φ y) =
      (show ℂ →L[ℝ] ℂ from P i y) := fun i y hy => by
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 := DFunLike.congr_fun ((mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, ℂ))
      (chart_mem_atlas ℂ y₀)).symm_comp_deriv hy) u
    simp only [chartCoeff]
    rw [φ.left_inv hy]
    exact (mfderiv_chartAt_torus hy _).trans (congrArg (P i y)
      ((congrArg _ (mfderiv_chartAt_torus hy u)).symm.trans h1))
  have hO : IsOpen ((univ : Set κ) ×ˢ φ.source) := isOpen_univ.prod φ.open_source
  have h1 := h.comp (f := fun q : κ × AngleTorus => (q.1, ((0 : ℝ), φ q.2)))
    (s := univ ×ˢ φ.source) (continuousOn_fst.prodMk (continuousOn_const.prodMk
      (φ.continuousOn.comp continuousOn_snd fun q hq => hq.2)))
    fun q hq => ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, φ.map_source hq.2⟩
  refine (h1.continuousAt (hO.mem_nhds ⟨mem_univ _, hy₀⟩)).congr ?_
  filter_upwards [hO.mem_nhds (⟨mem_univ _, hy₀⟩ : (i₀, y₀) ∈ univ ×ˢ φ.source)] with q hq
  exact hc _ _ hq.2

/-- **Uniform taming**: a compact family of complex structures of the torus that are compatible with
the orientation bounds the area form below. -/
theorem exists_forall_le_im [CompactSpace κ] (hP : Continuous P)
    (hstr : ∀ i, IsTorusStructure (P i)) : ∃ c : ℝ, 0 < c ∧ ∀ i (y : AngleTorus) (u : ℂ),
      c * ‖u‖ ^ 2 ≤ ((starRingEnd ℂ) u * (show ℂ from P i y u)).im := by
  have hc := continuous_torusField hP fun i => (hstr i).isAlmostComplexPath
  let F : (κ × AngleTorus) × ℂ → ℝ := fun q =>
    ((starRingEnd ℂ) q.2 * (show ℂ →L[ℝ] ℂ from P q.1.1 q.1.2) q.2).im
  have hF : Continuous F := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp continuous_snd).mul
      ((hc.comp continuous_fst).clm_apply continuous_snd))
  obtain ⟨c, hc0, hcF⟩ : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ univ ×ˢ sphere (0 : ℂ) 1, c ≤ F q := by
    rcases (univ ×ˢ sphere (0 : ℂ) 1 : Set ((κ × AngleTorus) × ℂ)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q, hq, hmin⟩ := (isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).exists_isMinOn h
        hF.continuousOn
      refine ⟨F q, (hstr q.1.1).pos q.1.2 q.2 fun e => ?_, fun q' hq' => hmin hq'⟩
      have h1 := hq.2
      rw [e] at h1
      simp at h1
  refine ⟨c, hc0, fun i y u => ?_⟩
  let L : ℂ →L[ℝ] ℂ := P i y
  show c * ‖u‖ ^ 2 ≤ ((starRingEnd ℂ) u * L u).im
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h1 : c ≤ ((starRingEnd ℂ) (‖u‖⁻¹ • u) * L (‖u‖⁻¹ • u)).im :=
      hcF ((i, y), ‖u‖⁻¹ • u) ⟨mem_univ _, by simp [hu'.ne']⟩
    have h2 : ((starRingEnd ℂ) (‖u‖⁻¹ • u) * L (‖u‖⁻¹ • u)).im =
        ((starRingEnd ℂ) u * L u).im / ‖u‖ ^ 2 := by
      rw [map_smul L, Complex.real_smul, Complex.real_smul, map_mul (starRingEnd ℂ),
        Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
      field_simp
    rwa [h2, le_div_iff₀ (by positivity)] at h1

end FurtherProofs.FloerNaturality

end
