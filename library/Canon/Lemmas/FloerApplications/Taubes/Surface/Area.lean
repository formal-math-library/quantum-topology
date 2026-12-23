/-
The area of a punctured surface in coordinates.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSpaces
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Manifold.FrameVolumeModel

/-!
# The area in coordinates

In a holomorphic coordinate in which the vector field `X` is the function `a`, the area for which
`X` and `iX` are orthonormal has the density one over the square of the norm of `a`.  In the
coordinate of an end this is one.

## Main results

* `FarFloer.Taubes.IsCoordinate.mfderiv_apply`: the derivative of a coordinate.
* `FarFloer.Taubes.IsCoordinate.exists_measurableEmbedding`: the area in a coordinate.
* `FarFloer.Taubes.IsCoordinate.setLIntegral_image`,
  `FarFloer.Taubes.IsCoordinate.setIntegral_image`: integrals in a coordinate.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}

/-- The derivative of a coordinate. -/
theorem IsCoordinate.mfderiv_apply (h : IsCoordinate v X Ψ b Ω) (hζ : ζ ∈ Ω) (w : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ) w = w * (conj (b ζ) * X (Ψ ζ)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ ζ := ⟨_, rfl⟩
  have h1 : D 1 + I * D I = b ζ * (X (Ψ ζ) + I * (I * X (Ψ ζ))) :=
    hD ▸ h.apply_deriv hζ (.id ℝ ℂ)
  have h2 : conj (D 1) + I * conj (D I) = b ζ * (conj (X (Ψ ζ)) + I * conj (I * X (Ψ ζ))) :=
    hD ▸ h.apply_deriv hζ conjCLE
  have h3 : D I = I * D 1 := by
    linear_combination (-I) * h1 + (D I - I * b ζ * X (Ψ ζ)) * I_mul_I
  rw [h3, map_mul, map_mul, conj_I] at h2
  have h4 : D 1 = conj (b ζ) * X (Ψ ζ) := by
    have h5 : conj (D 1) = b ζ * conj (X (Ψ ζ)) := by
      linear_combination h2 / 2 + (conj (D 1) - b ζ * conj (X (Ψ ζ))) * I_mul_I / 2
    simpa using congrArg conj h5
  have h5 : w = w.re • (1 : ℂ) + w.im • I := by simp [re_add_im]
  have h6 : D w = w * (conj (b ζ) * X (Ψ ζ)) := by
    conv_lhs => rw [h5, map_add, map_smul, map_smul, h3, h4]
    simp only [real_smul]
    linear_combination (re_add_im w) * (conj (b ζ) * X (Ψ ζ))
  exact hD ▸ h6

/-- The area of the parallelogram of a number and its product with the unit. -/
private theorem volume_parallelepiped_mul (c : ℂ) :
    volume (parallelepiped fun i : Fin 2 => ![1, I] i * c) = ‖c‖ₑ ^ 2 := by
  rw [← orthonormalBasisOneI.addHaar_eq_volume, toBasis_orthonormalBasisOneI,
    Measure.addHaar_parallelepiped, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, coe_basisOneI_repr]
  simp
  rw [← normSq_apply, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- The area of a piece in the domain of a chart. -/
private theorem IsCoordinate.volume_image_of_subset (h : IsCoordinate v X Ψ b Ω) {Φ : ℂ → surface v}
    (hΦ : ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ) {s : Set ℂ} (hs : MeasurableSet s) (hsΩ : s ⊆ Ω)
    (hinj : InjOn Φ s) (c : surface v) (hc : Φ '' s ⊆ (chartAt ℂ c).source) :
    (surfaceMetric hX).volume (Φ '' s) = ∫⁻ ζ in s, ‖b ζ‖ₑ ^ 2 := by
  have h1 (ζ : ℂ) (hζ : ζ ∈ s) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ ζ := by
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hsΩ hζ))).congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds (hsΩ hζ)) hΦ)
  have h2 (ζ : ℂ) (hζ : ζ ∈ s) (w : ℂ) :
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ ζ) w = w * (conj (b ζ) * X (Φ ζ)) := by
    have k1 : (Subtype.val ∘ Φ) =ᶠ[𝓝 ζ] Ψ := eventually_of_mem (h.isOpen.mem_nhds (hsΩ hζ)) hΦ
    have k2 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) ζ
      ((contMDiff_subtype_val (n := 1) (I := 𝓘(ℝ, ℂ)) (Φ ζ)).mdifferentiableAt one_ne_zero)
      ((h1 ζ hζ).mdifferentiableAt (by simp))
    rw [mfderiv_opens_subtype_val, k1.mfderiv_eq] at k2
    have k3 := h.mfderiv_apply (hsΩ hζ) w
    rw [← hΦ ζ (hsΩ hζ)] at k3
    exact (DFunLike.congr_fun k2 w).symm.trans k3
  have h0 (ζ : ℂ) (hζ : ζ ∈ s) : conj (b ζ) ≠ 0 := (map_ne_zero conj).2 (h.ne_zero (hsΩ hζ))
  have h3 : MeasurableSet (Φ '' s) := hs.image_of_continuousOn_injOn
    (fun ζ hζ => (h1 ζ hζ).continuousAt.continuousWithinAt) hinj
  have h4 := frameVolume_image_eq_lintegral (surfaceFrame X) c hs h3 hinj hc
    fun ζ hζ => (h1 ζ hζ).mdifferentiableAt (by simp)
  refine h4.trans ?_
  have h5 := congrArg (fun μ : Measure ℂ => μ s) (withDensity_inv_parallelepiped_eq volume
    (finBasis ℝ ℂ).addHaar fun (i : Fin 2) ζ => ![1, I] i * (conj (b ζ))⁻¹)
  simp only [withDensity_apply _ hs] at h5
  refine Eq.trans (setLIntegral_congr_fun hs fun ζ hζ => ?_) (h5.trans
    (setLIntegral_congr_fun hs fun ζ hζ => ?_))
  · refine abs_det_mul_chartDensity_eq (surfaceFrame X) (hc (mem_image_of_mem _ hζ))
      ((h1 ζ hζ).mdifferentiableAt (by simp)) (fun (w w' : ℂ) hw => ?_) _ fun i => ?_
    · exact mul_right_cancel₀ (M₀ := ℂ) (mul_ne_zero (h0 ζ hζ) (hX.ne_zero _ (Φ ζ).2))
        ((h2 ζ hζ w).symm.trans (hw.trans (h2 ζ hζ w')))
    · refine Eq.trans ?_ (h2 ζ hζ _).symm
      rw [mul_assoc, inv_mul_cancel_left₀ (h0 ζ hζ)]
      rfl
  · rw [volume_parallelepiped_mul, enorm_inv (h0 ζ hζ), ← ENNReal.inv_pow, inv_inv,
      RCLike.enorm_conj]

/-- **The area in a coordinate.** -/
theorem IsCoordinate.exists_measurableEmbedding (h : IsCoordinate v X Ψ b Ω) {s : Set ℂ}
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) (hinj : InjOn Ψ s) : ∃ Φ : s → surface v,
      MeasurableEmbedding Φ ∧ (∀ ζ, (Φ ζ : v.Domain) = Ψ ζ) ∧ (surfaceMetric hX).volume.comap Φ =
        (volume.withDensity fun ζ => ‖b ζ‖ₑ ^ 2).comap ((↑) : s → ℂ) := by
  obtain rfl | ⟨ζ₀, hζ₀⟩ := s.eq_empty_or_nonempty
  · exact ⟨fun ζ => ζ.2.elim, ⟨Function.injective_of_subsingleton _, measurable_of_empty _,
      fun t _ => by simp [eq_empty_of_isEmpty t]⟩, fun ζ => ζ.2.elim, Subsingleton.elim _ _⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → surface v, ∀ ζ ∈ Ω, (Φ ζ : v.Domain) = Ψ ζ := by
    classical
    exact ⟨fun ζ => if hζ : ζ ∈ Ω then ⟨Ψ ζ, h.mem_interior hζ⟩ else
      ⟨Ψ ζ₀, h.mem_interior (hsΩ hζ₀)⟩, fun ζ hζ => by simp [hζ]⟩
  have hinj' : InjOn Φ s := fun ζ hζ ζ' hζ' e => hinj hζ hζ' <| by
    rw [← hΦ ζ (hsΩ hζ), ← hΦ ζ' (hsΩ hζ'), e]
  have hc : ContinuousOn Φ s := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (h.contMDiffOn.continuousOn.mono hsΩ).congr fun ζ hζ => hΦ ζ (hsΩ hζ)
  have he : MeasurableEmbedding (s.domRestrict Φ) := hc.measurableEmbedding hs hinj'
  have hv : MeasurableEmbedding ((↑) : s → ℂ) := .subtype_coe hs
  let U (y : s) : Set s := {z | Φ z ∈ (chartAt ℂ (Φ y)).source}
  have hU (y : s) : IsOpen (U y) :=
    (chartAt ℂ (Φ y)).open_source.preimage (continuousOn_iff_continuous_domRestrict.1 hc)
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have := ht.to_subtype
  refine ⟨_, he, fun ζ => hΦ ζ (hsΩ ζ.2), Measure.ext_of_iUnion_eq_univ (s := fun y : t => U y) ?_
    fun y => Measure.ext fun P hP => ?_⟩
  · rw [iUnion_coe_set, htU, eq_univ_iff_forall]
    exact fun y => mem_iUnion.2 ⟨y, mem_chart_source ℂ (Φ y)⟩
  · have h1 : s.domRestrict Φ '' (P ∩ U y) = Φ '' ((↑) '' (P ∩ U y)) := image_comp Φ _ _
    have h2 : ((↑) '' (P ∩ U y) : Set ℂ) ⊆ s := Subtype.coe_image_subset _ _
    have h3 := hv.measurableSet_image.2 (hP.inter (hU y).measurableSet)
    rw [Measure.restrict_apply hP, Measure.restrict_apply hP, he.comap_apply, h1,
      hv.comap_apply, withDensity_apply _ h3]
    refine h.volume_image_of_subset hX hΦ h3 (h2.trans hsΩ) (hinj'.mono h2) (Φ y) ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hz.2

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
private theorem preimage_image_eq_range [T1Space v.Domain] {s : Set ℂ} {Φ : s → surface v}
    (hΦ : ∀ ζ, (Φ ζ : v.Domain) = Ψ ζ) :
    {z : surface v | (z : v.Domain) ∈ Ψ '' s} = range Φ := by
  ext z
  exact ⟨fun ⟨ζ, hζ, e⟩ => ⟨⟨ζ, hζ⟩, Subtype.ext ((hΦ ⟨ζ, hζ⟩).trans e)⟩,
    fun ⟨ζ, e⟩ => ⟨ζ, ζ.2, (hΦ ζ).symm.trans (congrArg _ e)⟩⟩

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
private theorem IsCoordinate.aemeasurable (h : IsCoordinate v X Ψ b Ω) {s : Set ℂ}
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) :
    AEMeasurable (fun ζ => ‖b ζ‖ₑ ^ 2) (volume.restrict s) :=
  (((h.contDiffOn.continuousOn.mono hsΩ).aemeasurable hs).enorm).pow_const 2

/-- **Integrals in a coordinate** of functions with values that are not negative. -/
theorem IsCoordinate.setLIntegral_image (h : IsCoordinate v X Ψ b Ω) {s : Set ℂ}
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) (hinj : InjOn Ψ s) (g : v.Domain → ℝ≥0∞) :
    ∫⁻ z in {z : surface v | (z : v.Domain) ∈ Ψ '' s}, g z ∂(surfaceMetric hX).volume =
      ∫⁻ ζ in s, ‖b ζ‖ₑ ^ 2 * g (Ψ ζ) := by
  obtain ⟨Φ, he, hΦ, h1⟩ := h.exists_measurableEmbedding hX hs hsΩ hinj
  rw [preimage_image_eq_range hΦ, ← he.map_comap, he.lintegral_map, h1]
  simp only [hΦ]
  exact (lintegral_subtype_comap hs fun ζ => g (Ψ ζ)).trans
    (setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ (h.aemeasurable hs hsΩ) _
      hs (ae_of_all _ fun ζ => ENNReal.pow_lt_top enorm_lt_top))

/-- **Integrals in a coordinate.** -/
theorem IsCoordinate.setIntegral_image (h : IsCoordinate v X Ψ b Ω) {s : Set ℂ}
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) (hinj : InjOn Ψ s) (g : v.Domain → ℝ) :
    ∫ z in {z : surface v | (z : v.Domain) ∈ Ψ '' s}, g z ∂(surfaceMetric hX).volume =
      ∫ ζ in s, ‖b ζ‖ ^ 2 * g (Ψ ζ) := by
  obtain ⟨Φ, he, hΦ, h1⟩ := h.exists_measurableEmbedding hX hs hsΩ hinj
  rw [preimage_image_eq_range hΦ, ← he.map_comap, he.integral_map, h1]
  simp only [hΦ]
  refine (integral_subtype_comap hs fun ζ => g (Ψ ζ)).trans
    ((setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (h.aemeasurable hs hsΩ)
      (ae_of_all _ fun ζ => ENNReal.pow_lt_top enorm_lt_top) _ hs).trans ?_)
  simp

end FarFloer.Taubes
