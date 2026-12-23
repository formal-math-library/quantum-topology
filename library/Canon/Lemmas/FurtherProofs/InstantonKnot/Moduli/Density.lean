/-
Parametrised parts of a measure space.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Parametrised parts of a measure space

The volume of a space of solutions is known through parametrisations by open sets of a vector space
with their densities.

## Main definition

* `FurtherProofs.InstantonKnot.IsDensityChart`: a parametrised part and its density.

## Main results

* `FurtherProofs.InstantonKnot.IsDensityChart.setIntegral_image`: integrals over a parametrised
  part.
* `FurtherProofs.InstantonKnot.IsDensityChart.prod`: products of parametrised parts.
-/

open MeasureTheory Set

namespace FurtherProofs.InstantonKnot

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

/-- The map `φ` parametrises a part of the measure space `S` by the set `V`, with the density
`g`. -/
structure IsDensityChart (μ : Measure S) (ν : Measure E) (V : Set E) (φ : E → S) (g : E → ℝ) :
    Prop where
  measurableSet : MeasurableSet V
  measurableEmbedding : MeasurableEmbedding (V.domRestrict φ)
  nonneg {s : E} (hs : s ∈ V) : 0 ≤ g s
  aemeasurable : AEMeasurable g (ν.restrict V)
  measure_image {A : Set E} (hA : MeasurableSet A) (hAV : A ⊆ V) :
    μ (φ '' A) = ∫⁻ s in A, ENNReal.ofReal (g s) ∂ν

namespace IsDensityChart

variable {μ : Measure S} {ν : Measure E} {V A : Set E} {φ : E → S} {g : E → ℝ}

/-- The measure on a parametrised part comes from that with the density. -/
theorem restrict_image (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V) :
    μ.restrict (φ '' A) =
      (((ν.restrict A).withDensity fun s => ENNReal.ofReal (g s)).comap Subtype.val).map
        (V.domRestrict φ) := by
  ext B hB
  have h1 : V.domRestrict φ ⁻¹' B = Subtype.val ⁻¹' (φ ⁻¹' B) := rfl
  have h2 : MeasurableSet (V ∩ φ ⁻¹' B) := by
    rw [← Subtype.image_preimage_coe]
    exact h.measurableSet.subtype_image (h.measurableEmbedding.measurable hB)
  have h3 : V ∩ φ ⁻¹' B ∩ A = A ∩ φ ⁻¹' B := by
    rw [inter_right_comm, inter_eq_right.2 hAV]
  rw [Measure.restrict_apply hB, h.measurableEmbedding.map_apply,
    (MeasurableEmbedding.subtype_coe h.measurableSet).comap_apply, h1, Subtype.image_preimage_coe,
    withDensity_apply _ h2, Measure.restrict_restrict h2, h3, inter_comm, ← image_inter_preimage]
  exact h.measure_image (h3 ▸ h2.inter hA) (inter_subset_left.trans hAV)

/-- A measure on a part of the parameters is one on all of them. -/
theorem restrict_withDensity (h : IsDensityChart μ ν V φ g) (hAV : A ⊆ V) :
    ((ν.restrict A).withDensity fun s => ENNReal.ofReal (g s)).restrict V =
      (ν.restrict A).withDensity fun s => ENNReal.ofReal (g s) := by
  rw [MeasureTheory.restrict_withDensity h.measurableSet, Measure.restrict_restrict h.measurableSet,
    inter_eq_right.2 hAV]

/-- The density is measurable on each part. -/
theorem aemeasurable_ofReal (h : IsDensityChart μ ν V φ g) (hAV : A ⊆ V) :
    AEMeasurable (fun s => ENNReal.ofReal (g s)) (ν.restrict A) :=
  (h.aemeasurable.mono_measure (Measure.restrict_mono hAV le_rfl)).ennreal_ofReal

/-- An integral of a function with values in `[0, ∞]` over a parametrised part. -/
theorem setLIntegral_image (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V)
    (f : S → ENNReal) : ∫⁻ x in φ '' A, f x ∂μ = ∫⁻ s in A, ENNReal.ofReal (g s) * f (φ s) ∂ν := by
  rw [h.restrict_image hA hAV, h.measurableEmbedding.lintegral_map]
  have h1 := lintegral_subtype_comap h.measurableSet (fun s => f (φ s))
    (μ := (ν.restrict A).withDensity fun s => ENNReal.ofReal (g s))
  rw [h.restrict_withDensity hAV, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (h.aemeasurable_ofReal hAV) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  exact h1

/-- An integral over a parametrised part. -/
theorem setIntegral_image (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V)
    (f : S → ℝ) : ∫ x in φ '' A, f x ∂μ = ∫ s in A, g s * f (φ s) ∂ν := by
  rw [h.restrict_image hA hAV, h.measurableEmbedding.integral_map]
  have h1 := integral_subtype_comap h.measurableSet (fun s => f (φ s))
    (μ := (ν.restrict A).withDensity fun s => ENNReal.ofReal (g s))
  rw [h.restrict_withDensity hAV, integral_withDensity_eq_integral_toReal_smul₀
    (h.aemeasurable_ofReal hAV) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine h1.trans (setIntegral_congr_fun hA fun s hs => ?_)
  simp [ENNReal.toReal_ofReal (h.nonneg (hAV hs))]

theorem integrableOn_image_iff (h : IsDensityChart μ ν V φ g) (hA : MeasurableSet A) (hAV : A ⊆ V)
    (f : S → ℝ) : IntegrableOn f (φ '' A) μ ↔ IntegrableOn (fun s => g s * f (φ s)) A ν := by
  rw [IntegrableOn, h.restrict_image hA hAV, h.measurableEmbedding.integrable_map_iff]
  have h1 := integrableOn_iff_comap_subtypeVal (f := fun s => f (φ s)) h.measurableSet
    (μ := (ν.restrict A).withDensity fun s => ENNReal.ofReal (g s))
  refine h1.symm.trans ?_
  rw [IntegrableOn, h.restrict_withDensity hAV, integrable_withDensity_iff_integrable_smul₀'
    (h.aemeasurable_ofReal hAV) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrableOn_congr_fun (fun s hs => ?_) hA
  simp [ENNReal.toReal_ofReal (h.nonneg (hAV hs))]

/-- Products of parametrised parts. -/
theorem prod {E' S' : Type*} [MeasurableSpace E'] [MeasurableSpace S'] {μ' : Measure S'}
    {ν' : Measure E'} {V' : Set E'} {φ' : E' → S'} {g' : E' → ℝ} [SFinite μ] [SFinite μ']
    [SFinite ν] [SFinite ν'] (h : IsDensityChart μ ν V φ g) (h' : IsDensityChart μ' ν' V' φ' g') :
    IsDensityChart (μ.prod μ') (ν.prod ν') (V ×ˢ V') (Prod.map φ φ') fun s => g s.1 * g' s.2 := by
  have he : MeasurableEmbedding ((V ×ˢ V').domRestrict (Prod.map φ φ')) :=
    (h.measurableEmbedding.prodMap h'.measurableEmbedding).comp
      (MeasurableEquiv.Set.prod V V').measurableEmbedding
  have hm : AEMeasurable (fun s => g s.1 * g' s.2) ((ν.prod ν').restrict (V ×ˢ V')) := by
    rw [← Measure.prod_restrict]
    exact h.aemeasurable.comp_fst.mul h'.aemeasurable.comp_snd
  refine ⟨h.measurableSet.prod h'.measurableSet, he, fun hs => mul_nonneg (h.nonneg hs.1)
    (h'.nonneg hs.2), hm, fun {A} hA hAV => ?_⟩
  have hB : MeasurableSet (Prod.map φ φ' '' A) := by
    have h1 := he.measurableSet_image.2 (measurable_subtype_coe hA)
    rwa [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hAV] at h1
  have hφ : InjOn φ V := injOn_iff_injective.2 h.measurableEmbedding.injective
  have h1 : ∀ s ∈ V, Prod.mk (φ s) ⁻¹' (Prod.map φ φ' '' A) = φ' '' (Prod.mk s ⁻¹' A) := by
    refine fun s hs => subset_antisymm ?_ ?_
    · rintro _ ⟨⟨u, t⟩, hu, h2⟩
      obtain ⟨h3, rfl⟩ := Prod.mk.inj h2
      obtain rfl := hφ (hAV hu).1 hs h3
      exact ⟨t, hu, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(s, t), ht, rfl⟩
  rw [Measure.prod_apply hB, ← setLIntegral_eq_of_support_subset (s := φ '' V),
    h.setLIntegral_image h.measurableSet subset_rfl, ← lintegral_indicator hA, lintegral_prod]
  · refine (setLIntegral_congr_fun h.measurableSet fun s hs => ?_).trans
      (setLIntegral_eq_of_support_subset (s := V) fun s hs => by_contra fun hsV => hs ?_)
    · have h2 : MeasurableSet (Prod.mk s ⁻¹' A) := measurable_prodMk_left hA
      rw [h1 s hs, h'.measure_image h2 fun t ht => (hAV ht).2,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator h2]
      refine lintegral_congr fun t => ?_
      simp only [indicator, ENNReal.ofReal_mul (h.nonneg hs)]
      rfl
    · simp only [indicator_of_notMem fun h2 : (s, _) ∈ A => hsV (hAV h2).1, lintegral_zero]
  · exact (aemeasurable_indicator_iff hA).2
      (hm.mono_measure (Measure.restrict_mono hAV le_rfl)).ennreal_ofReal
  · intro x hx
    obtain ⟨t, s, hs, hst⟩ := nonempty_of_measure_ne_zero hx
    exact ⟨s.1, (hAV hs).1, congrArg Prod.fst hst⟩

end IsDensityChart

end FurtherProofs.InstantonKnot
