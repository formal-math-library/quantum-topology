/-
Regular values of smooth maps from a manifold to a vector space.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Regular values of maps to a vector space

By the theorem of Morse and Sard almost every value of a smooth map from a manifold to a vector
space is regular at the interior points of the manifold.

## Main results

* `FurtherProofs.OoguriVafa.exists_regularOffset`: there are regular values near zero.
-/

open Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace FurtherProofs.OoguriVafa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- A smooth map that is regular in a chart at an interior point is regular there. -/
theorem surjective_mfderiv_of_chart {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (x₀ : M) {x : M}
    (hx : x ∈ (chartAt H x₀).source) (hxi : I.IsInteriorPoint x)
    (hd : Surjective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x))) :
    Surjective (mfderiv I 𝓘(ℝ, V) f x) := by
  have hint : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hx).1 hxi
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hint)).mdifferentiableAt (by simp)
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x :=
    (extChartAt I x₀).left_inv (by rwa [extChartAt_source])
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hf.mdifferentiableAt (by simp)) hsymm, hleft] at hd
  exact Surjective.of_comp hd

/-- **Sard's theorem** for maps from a manifold to a space of the same dimension, at the interior
points. -/
theorem measure_image_isInteriorPoint_eq_zero [SigmaCompactSpace M] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (hV : finrank ℝ E = finrank ℝ V) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    μ (f '' {x | I.IsInteriorPoint x ∧ ¬ Surjective (mfderiv I 𝓘(ℝ, V) f x)}) = 0 := by
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt H x).source) fun x => chart_source_mem_nhds H x
  refine measure_mono_null (t := ⋃ x₀ ∈ s, (f ∘ (extChartAt I x₀).symm) ''
    {z | z ∈ interior (extChartAt I x₀).target ∧
      ¬ Surjective (fderiv ℝ (f ∘ (extChartAt I x₀).symm) z)}) ?_
    ((measure_biUnion_null_iff hs).2 fun x₀ _ => ?_)
  · rintro _ ⟨x, ⟨hxi, hx⟩, rfl⟩
    obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x)
    refine mem_iUnion₂.2 ⟨x₀, hx₀, extChartAt I x₀ x, ⟨?_, fun h => hx
      (surjective_mfderiv_of_chart hf x₀ hxs hxi h)⟩, congrArg f ((extChartAt I x₀).left_inv
        (by rwa [extChartAt_source]))⟩
    exact (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hxs).1 hxi
  · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (f ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀).target := hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    exact FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ le_rfl
      (by omega) isOpen_interior
      (((contMDiffOn_iff_contDiffOn.1 h1).mono interior_subset).of_le (by exact_mod_cast le_top))

/-- **There are regular values near zero.** -/
theorem exists_regularOffset [SigmaCompactSpace M] [FiniteDimensional ℝ V]
    (hV : finrank ℝ E = finrank ℝ V) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) {δ : ℝ}
    (hδ : 0 < δ) : ∃ τ : V, ‖τ‖ < δ ∧
      ∀ x, I.IsInteriorPoint x → f x = τ → Surjective (mfderiv I 𝓘(ℝ, V) f x) := by
  borelize V
  obtain ⟨τ, h1, h2⟩ := not_subset.1 fun h : Metric.ball (0 : V) δ ⊆
      f '' {x | I.IsInteriorPoint x ∧ ¬ Surjective (mfderiv I 𝓘(ℝ, V) f x)} =>
    (Metric.measure_ball_pos Measure.addHaar (0 : V) hδ).ne'
      (measure_mono_null h (measure_image_isInteriorPoint_eq_zero Measure.addHaar hV hf))
  exact ⟨τ, mem_ball_zero_iff.1 h1, fun x hx hτ => by_contra fun h => h2 ⟨x, ⟨hx, h⟩, hτ⟩⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
