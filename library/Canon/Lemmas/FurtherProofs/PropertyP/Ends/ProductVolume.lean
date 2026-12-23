/-
Integrals over a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd

/-!
# Integrals over a product end

The volume of a product end of a framed four-manifold, or of a neck, is the product of Lebesgue
measure with the volume of the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.map_restrict`: the measures.
* `FurtherProofs.PropertyP.IsProductPart.map_prod_restrict`: parts of the end.
* `FurtherProofs.PropertyP.IsProductPart.setLIntegral_eq`,
  `FurtherProofs.PropertyP.IsProductPart.setIntegral_eq`: integrals.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {O : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductPart

variable (h : IsProductPart G f e O τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ)
include h hf he

/-- **The volume of the end** is the product measure. -/
theorem map_restrict :
    ((volume.prod (frameVolume f)).restrict (O ×ˢ univ)).map j =
      (frameVolume e).restrict {x | τ x ∈ O} := by
  rw [← h.source_eq, ← h.target_eq]
  refine map_restrict_cylinder hf he (A := fun x => R (j.symm x).2) (fun x => ?_)
    (fun p hp => ?_) fun p hp i => ?_
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2, abs_one]
  · exact (h.contMDiffAt (by rw [h.source_eq] at hp; exact hp.1)).mdifferentiableAt (by simp)
  · rw [j.left_inv hp, h.mfderiv_eq p i (by rw [h.source_eq] at hp; exact hp.1)]

/-- The volume of a part of the end. -/
theorem map_prod_restrict {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ O)
    (hτ : Measurable τ) : AEMeasurable j ((volume.restrict S).prod (frameVolume f)) ∧
      ((volume.restrict S).prod (frameVolume f)).map j = (frameVolume e).restrict (τ ⁻¹' S) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have hm : AEMeasurable j ((volume.prod (frameVolume f)).restrict (O ×ˢ univ)) := by
    rw [← h.source_eq]
    exact j.continuousOn.aemeasurable j.open_source.measurableSet
  have h1 : (volume.restrict S).prod (frameVolume f) =
      (volume.prod (frameVolume f)).restrict (S ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : S ×ˢ (univ : Set N) ⊆ O ×ˢ univ := prod_mono_left hS0
  have hm' := hm.mono_measure (Measure.restrict_mono_set (volume.prod (frameVolume f)) h2)
  refine ⟨h1 ▸ hm', ?_⟩
  ext t ht
  have hO : MeasurableSet (O ×ˢ (univ : Set N)) := h.source_eq ▸ j.open_source.measurableSet
  have h3 := congrArg (fun μ : Measure M => μ (t ∩ τ ⁻¹' S)) (h.map_restrict hf he)
  simp only [Measure.map_apply_of_aemeasurable hm (ht.inter (hτ hS)),
    Measure.restrict_apply (ht.inter (hτ hS)),
    Measure.restrict_apply' hO] at h3
  have h4 : t ∩ τ ⁻¹' S ⊆ {x | τ x ∈ O} := fun x hx => hS0 hx.2
  rw [inter_eq_left.2 h4] at h3
  rw [h1, Measure.map_apply_of_aemeasurable hm' ht, Measure.restrict_apply ht, ← h3,
    Measure.restrict_apply' (hS.prod MeasurableSet.univ)]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hpS⟩
    exact ⟨⟨hp, by rw [mem_preimage, h.height p (hS0 hpS.1)]; exact hpS.1⟩, h2 hpS⟩
  · rintro ⟨⟨hp, hpS⟩, hp'⟩
    rw [mem_preimage, h.height p hp'.1] at hpS
    exact ⟨hp, hpS, mem_univ _⟩

/-- Integrals of functions with values in `[0, ∞]`. -/
theorem setLIntegral_eq {F : M → ℝ≥0∞} {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ O)
    (hτ : Measurable τ) (hF : Measurable F) :
    ∫⁻ x in τ ⁻¹' S, F x ∂frameVolume e = ∫⁻ t in S, ∫⁻ y, F (j (t, y)) ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he hS hS0 hτ
  rw [← h1, lintegral_map' hF.aemeasurable hm]
  exact lintegral_prod _ (hF.comp_aemeasurable hm)

/-- **Integrals over a part of the end.** -/
theorem setIntegral_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
    {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ O) (hτ : Measurable τ)
    (hF : IntegrableOn F (τ ⁻¹' S) (frameVolume e)) :
    Integrable (fun p : ℝ × N => F (j p)) ((volume.restrict S).prod (frameVolume f)) ∧
      ∫ x in τ ⁻¹' S, F x ∂frameVolume e = ∫ t in S, ∫ y, F (j (t, y)) ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he hS hS0 hτ
  rw [IntegrableOn, ← h1] at hF
  have h2 := hF.comp_aemeasurable hm
  refine ⟨h2, ?_⟩
  rw [← h1, integral_map hm hF.aestronglyMeasurable]
  exact integral_prod _ h2

end IsProductPart

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ)
include h hf he

theorem map_restrict :
    ((volume.prod (frameVolume f)).restrict (Ioi 0 ×ˢ univ)).map j =
      (frameVolume e).restrict {x | 0 < τ x} :=
  h.isProductPart.map_restrict hf he

theorem map_prod_restrict {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    (hτ : Measurable τ) : AEMeasurable j ((volume.restrict S).prod (frameVolume f)) ∧
      ((volume.restrict S).prod (frameVolume f)).map j = (frameVolume e).restrict (τ ⁻¹' S) :=
  h.isProductPart.map_prod_restrict hf he hS hS0 hτ

/-- The shells of unit length have the volume of the slice. -/
theorem frameVolume_shell_le (hτ : Measurable τ) {r : ℝ} (hr : 0 < r) :
    frameVolume e {x | τ x ∈ Icc r (r + 1)} ≤ frameVolume f univ := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he measurableSet_Icc (fun t ht => hr.trans_le ht.1) hτ
  refine (Measure.restrict_apply_univ _).ge.trans ?_
  rw [← preimage, ← h1, Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.ofReal_one, one_mul]

theorem setLIntegral_eq {F : M → ℝ≥0∞} {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0)
    (hτ : Measurable τ) (hF : Measurable F) :
    ∫⁻ x in τ ⁻¹' S, F x ∂frameVolume e = ∫⁻ t in S, ∫⁻ y, F (j (t, y)) ∂frameVolume f :=
  h.isProductPart.setLIntegral_eq hf he hS hS0 hτ hF

theorem setIntegral_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
    {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) (hτ : Measurable τ)
    (hF : IntegrableOn F (τ ⁻¹' S) (frameVolume e)) :
    Integrable (fun p : ℝ × N => F (j p)) ((volume.restrict S).prod (frameVolume f)) ∧
      ∫ x in τ ⁻¹' S, F x ∂frameVolume e = ∫ t in S, ∫ y, F (j (t, y)) ∂frameVolume f :=
  h.isProductPart.setIntegral_eq hf he hS hS0 hτ hF

end IsProductEnd

end FurtherProofs.PropertyP
