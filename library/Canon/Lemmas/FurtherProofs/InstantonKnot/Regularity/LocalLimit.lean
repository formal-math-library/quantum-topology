/-
Functions which are square integrable on compact sets form a complete space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet

/-!
# Limits in square mean on compact sets

A sequence of functions whose differences tend to zero in square mean on every compact set has a
limit.

## Main result

* `FurtherProofs.InstantonKnot.exists_convergesLocally`: the limit.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter
open FurtherProofs.PropertyP (ConvergesLocally exists_tendsto_of_cauchy)

namespace FurtherProofs.InstantonKnot

/-- **Completeness** of the space of functions which are square integrable on compact sets. -/
theorem exists_convergesLocally {X V : Type*} [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure X} {u : ℕ → X → V}
    (hu : ∀ K : Set X, IsCompact K → ∀ n, MemLp (u n) 2 (μ.restrict K))
    (h : ∀ K : Set X, IsCompact K →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (u p.1 - u p.2) 2 (μ.restrict K)) atTop (𝓝 0)) :
    ∃ f, ConvergesLocally 2 μ u f := by
  let K : CompactExhaustion X := default
  choose g hg hlim using fun j =>
    exists_tendsto_of_cauchy (hu _ (K.isCompact j)) (h _ (K.isCompact j))
  have heq {i j : ℕ} (hij : i ≤ j) : g i =ᵐ[μ.restrict (K i)] g j := by
    have hm := Measure.restrict_mono (μ := μ) (K.subset hij) le_rfl
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim j)
      (fun _ => zero_le) fun n => eLpNorm_mono_measure (u n - g j) (p := 2) hm
    have h2 := hu _ (K.isCompact i)
    rw [← MemLp.toLp_eq_toLp_iff (hg i) ((hg j).mono_measure hm)]
    exact tendsto_nhds_unique ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h2 _ (hg i)).2 (hlim i))
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ h2 _ ((hg j).mono_measure hm)).2 h1)
  set f : X → V := fun x => g (K.find x) x
  have hf (j : ℕ) : f =ᵐ[μ.restrict (K j)] g j := by
    have h1 : ∀ᵐ x ∂μ, ∀ i ≤ j, x ∈ K i → g i x = g j x := ae_all_iff.2 fun i => by
      by_cases hij : i ≤ j
      · filter_upwards [(ae_restrict_iff' (K.isCompact i).measurableSet).1 (heq hij)] with x hx _
        exact hx
      · exact ae_of_all _ fun x hx => absurd hx hij
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (K.isCompact j).measurableSet]
      with x hx hxj
    exact hx _ (K.mem_iff_find_le.1 hxj) (K.mem_find x)
  refine ⟨f, fun L hL => ?_⟩
  obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hL
  have hm := Measure.restrict_mono (μ := μ) hj le_rfl
  refine ⟨hu L hL, (((memLp_congr_ae (hf j)).2 (hg j)).mono_measure hm),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim j) (fun _ => zero_le)
      fun n => (eLpNorm_mono_measure _ hm).trans_eq (eLpNorm_congr_ae ?_)⟩
  exact (ae_eq_refl (u n)).sub (hf j)

end FurtherProofs.InstantonKnot
