/-
Functions which decay exponentially on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TimeLaw

/-!
# Exponential decay on product ends

On a product end of a framed four-manifold the time has a constant density.  So the norms of
functions which decay exponentially with the distance from two times do not depend on these times.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.map_restrict_le`: the density of the time.
* `FurtherProofs.PropertyP.IsProductEnd.exists_eLpNorm_le_of_exp`: exponential decay.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsProductEnd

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
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (hτ : Measurable τ)
include h hf he hτ

/-- **The time has a bounded density** on a product end. -/
theorem map_restrict_le : ((frameVolume e).restrict {x | 0 < τ x}).map τ ≤
    (frameVolume f univ).toNNReal • volume := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he measurableSet_Ioi Subset.rfl hτ
  have h2 : (frameVolume e).restrict {x | 0 < τ x} =
      ((volume.restrict (Ioi 0)).prod (frameVolume f)).map j := h1.symm
  have h3 : τ ∘ j =ᵐ[(volume.restrict (Ioi 0)).prod (frameVolume f)] Prod.fst := by
    have h4 : (volume.restrict (Ioi (0 : ℝ))).prod (frameVolume f) =
        (volume.prod (frameVolume f)).restrict (Ioi 0 ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h4]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact h.height p hp.1
  rw [h2, AEMeasurable.map_map_of_aemeasurable hτ.aemeasurable hm, Measure.map_congr h3,
    Measure.map_fst_prod]
  refine Measure.le_iff'.2 fun s => ?_
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.coe_toNNReal
    (measure_ne_top _ _), smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' le_rfl (Measure.restrict_le_self s)

/-- **Exponential decay** with the distance from two times. -/
theorem exists_eLpNorm_le_of_exp {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0,
    ∀ {V : Type} [NormedAddCommGroup V] (g : M → V) (T : Set ℝ) (m s s' : ℝ), MeasurableSet T →
      T ⊆ Ioi 0 → 0 ≤ m → (∀ x, τ x ∈ T →
        ‖g x‖ ≤ m * (Real.exp (-r * |τ x - s|) + Real.exp (-r * |τ x - s'|))) →
      ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm g p ((frameVolume e).restrict (τ ⁻¹' T)) ≤
        ENNReal.ofReal (m * C) := by
  have hV := h.map_restrict_le hf he hτ
  obtain ⟨K, hK⟩ := exists_eLpNorm_exp_le hτ hV hr two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨K', hK'⟩ := exists_eLpNorm_exp_le hτ hV hr four_ne_zero ENNReal.ofNat_ne_top
  have hp : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), ∀ s, eLpNorm (fun x => Real.exp (-r * |τ x - s|)) p
      ((frameVolume e).restrict {x | 0 < τ x}) ≤ (K + K' : ℝ≥0) := by
    rintro p (rfl | rfl) s
    · exact (hK s).trans (by simp)
    · exact (hK' s).trans (by simp)
  refine ⟨2 * (K + K'), fun {V} _ g T m s s' hT hT0 hm hg p hp' => ?_⟩
  have hp1 : 1 ≤ p := by rcases hp' with rfl | rfl <;> norm_num
  set u : ℝ → M → ℝ := fun s x => Real.exp (-r * |τ x - s|)
  have hu : ∀ s, AEStronglyMeasurable (u s) ((frameVolume e).restrict {x | 0 < τ x}) := fun s =>
    Measurable.aestronglyMeasurable (by fun_prop)
  calc eLpNorm g p ((frameVolume e).restrict (τ ⁻¹' T))
      ≤ eLpNorm (m • (u s + u s')) p ((frameVolume e).restrict (τ ⁻¹' T)) :=
        eLpNorm_mono_ae_real (ae_restrict_of_forall_mem (hτ hT) hg)
    _ ≤ eLpNorm (m • (u s + u s')) p ((frameVolume e).restrict {x | 0 < τ x}) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set _ fun x hx => hT0 hx)
    _ ≤ ENNReal.ofReal m * ((K + K' : ℝ≥0) + (K + K' : ℝ≥0)) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hm]
        exact mul_le_mul' le_rfl ((eLpNorm_add_le (hu s) (hu s') hp1).trans
          (add_le_add (hp p hp' s) (hp p hp' s')))
    _ = _ := by
        rw [← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hm]
        push_cast
        ring_nf

end FurtherProofs.PropertyP.IsProductEnd
