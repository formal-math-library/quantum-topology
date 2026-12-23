/-
Measures on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density

/-!
# Measures on disjoint unions

Measures on finitely many spaces give a measure on their disjoint union.  Its integrals are sums,
and parametrisations of the parts are parametrisations of the union.

## Main definition

* `FurtherProofs.InstantonKnot.sigmaMeasure μ`: the measure on the disjoint union.

## Main results

* `FurtherProofs.InstantonKnot.integral_sigmaMeasure`: its integrals.
* `FurtherProofs.InstantonKnot.IsDensityChart.sigmaMk`: parametrisations.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

namespace FurtherProofs.InstantonKnot

variable {J : Type*} {S : J → Type*} [∀ j, MeasurableSpace (S j)]

/-- The parts of a disjoint union are measurable. -/
theorem measurableEmbedding_sigmaMk (j : J) :
    MeasurableEmbedding (Sigma.mk j : S j → Σ j, S j) where
  injective := sigma_mk_injective
  measurable := fun _ h => MeasurableSpace.measurableSet_iInf.1 h j
  measurableSet_image' A hA := by
    refine MeasurableSpace.measurableSet_iInf.2 fun i => ?_
    change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk j '' A))
    by_cases h : j = i
    · subst h
      rwa [preimage_image_eq _ sigma_mk_injective]
    · rw [preimage_image_sigmaMk_of_ne (Ne.symm h)]
      exact .empty

variable [Fintype J] (μ : ∀ j, Measure (S j))

/-- The measure on a disjoint union. -/
noncomputable def sigmaMeasure : Measure (Σ j, S j) := ∑ j, (μ j).map (Sigma.mk j)

variable {μ}

/-- Functions are integrable if they are so on each part. -/
theorem integrable_sigmaMeasure {f : (Σ j, S j) → ℝ} :
    Integrable f (sigmaMeasure μ) ↔ ∀ j, Integrable (fun x => f ⟨j, x⟩) (μ j) := by
  simp [sigmaMeasure, integrable_finsetSum_measure,
    (measurableEmbedding_sigmaMk _).integrable_map_iff, Function.comp_def]

/-- **Integrals** over a disjoint union. -/
theorem integral_sigmaMeasure {f : (Σ j, S j) → ℝ} (h : ∀ j, Integrable (fun x => f ⟨j, x⟩) (μ j)) :
    ∫ x, f x ∂sigmaMeasure μ = ∑ j, ∫ x, f ⟨j, x⟩ ∂μ j := by
  rw [sigmaMeasure, integral_finsetSum_measure fun j _ =>
    (measurableEmbedding_sigmaMk j).integrable_map_iff.2 (h j)]
  exact Finset.sum_congr rfl fun j _ => (measurableEmbedding_sigmaMk j).integral_map f

/-- Parametrisations of a part. -/
theorem IsDensityChart.sigmaMk {E : Type*} [MeasurableSpace E] {ν : Measure E} {V : Set E} {j : J}
    {φ : E → S j} {g : E → ℝ} (h : IsDensityChart (μ j) ν V φ g) :
    IsDensityChart (sigmaMeasure μ) ν V (fun t => ⟨j, φ t⟩) g where
  measurableSet := h.measurableSet
  measurableEmbedding := (measurableEmbedding_sigmaMk j).comp h.measurableEmbedding
  nonneg := h.nonneg
  aemeasurable := h.aemeasurable
  measure_image {A} hA hAV := by
    have h1 : (fun t => (⟨j, φ t⟩ : Σ j, S j)) '' A = Sigma.mk j '' (φ '' A) :=
      image_comp (Sigma.mk j) φ A
    rw [← h.measure_image hA hAV, sigmaMeasure, Measure.finsetSum_apply, h1,
      Finset.sum_eq_single j (fun i _ hi => ?_) fun hj => (hj (Finset.mem_univ j)).elim,
      (measurableEmbedding_sigmaMk j).map_apply, preimage_image_eq _ sigma_mk_injective]
    rw [(measurableEmbedding_sigmaMk i).map_apply, preimage_image_sigmaMk_of_ne hi,
      measure_empty]

end FurtherProofs.InstantonKnot
