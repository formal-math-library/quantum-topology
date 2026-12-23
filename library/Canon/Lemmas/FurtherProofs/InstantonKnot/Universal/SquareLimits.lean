/-
Sections with bounded derivatives which converge in the mean converge with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SmoothCompactness

/-!
# Limits in the mean square

Sections of a bundle whose derivatives of each order are bounded on compact sets converge with all
derivatives if they converge in `L²` on compact sets.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothLimit.congr`: sections which agree near compact
  sets have the same limits.
* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothLimit_of_eLpNorm`: limits in the mean square.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {ι : Type*} {l : Filter ι} {u u' : ι → M → V} {v : M → V}

/-- **Sections which agree near compact sets** have the same limits. -/
theorem IsSmoothLimit.congr (h : F.IsSmoothLimit l u v)
    (h' : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, u' i =ᶠ[𝓝 x] u i) : F.IsSmoothLimit l u' v :=
  fun K hK m ε hε => by
    filter_upwards [h K hK m ε hε, h' K hK] with i h1 h2 x hx
    rw [orderSize_congr_of_eventuallyEq m ((h2 x hx).sub (.refl _ v))]
    exact h1 x hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Limits in the mean square** of sections with bounded derivatives. -/
theorem isSmoothLimit_of_eLpNorm (hu : ∀ i, F.IsSmooth (u i)) (hv : F.IsSmooth v)
    (hb : ∀ m K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K, F.orderSize m (u i) x ≤ C)
    (h : ∀ K, IsCompact K →
      Tendsto (fun i => eLpNorm (u i - v) 2 (T.volume.restrict K)) l (𝓝 0)) :
    F.IsSmoothLimit l u v := fun K hK m ε hε => mem_iff_ultrafilter.2 fun g hg => by
  obtain ⟨w, hw, hlim⟩ := exists_isSmoothLimit (l := g) hu fun m K hK =>
    (hb m K hK).imp fun C hC => hC.filter_mono hg
  obtain rfl : w = v := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    funext x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    have := isFiniteMeasure_restrict.2 (hK.measure_ne_top (μ := T.volume))
    have hs {f : M → V} (hf : F.IsSmooth f) :=
      hf.stronglyMeasurable.aestronglyMeasurable (μ := T.volume.restrict K)
    have h1 : Tendsto (fun i => ⨆ y ∈ K, ‖u i y - w y‖ₑ) g (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.2 fun δ hδ =>
        (hlim K hK 0 δ hδ).mono fun i hi => iSup₂_le fun y hy => hi y hy
    have h2 := ENNReal.Tendsto.mul_const h1 (.inr (ENNReal.rpow_ne_top_of_nonneg
      (y := (2 : ℝ≥0∞).toReal⁻¹) (by positivity) (measure_ne_top (T.volume.restrict K) univ)))
    rw [zero_mul] at h2
    have h3 : eLpNorm (w - v) 2 (T.volume.restrict K) = 0 := by
      refine le_antisymm (ge_of_tendsto (add_zero (0 : ℝ≥0∞) ▸ h2.add ((h K hK).mono_left hg))
        (.of_forall fun i => ?_)) zero_le
      have h4 : w - v = (u i - v) - (u i - w) := by abel
      rw [h4, add_comm]
      refine (eLpNorm_sub_le (hs ((hu i).sub hv)) (hs ((hu i).sub hw)) one_le_two).trans
        (add_le_add le_rfl (eLpNorm_le_of_ae_enorm_bound (ae_restrict_of_forall_mem
          hK.measurableSet fun y hy => ?_)))
      exact le_iSup₂ (f := fun y _ => ‖u i y - w y‖ₑ) y hy
    have h5 := (ae_restrict_iff' hK.measurableSet).1
      ((eLpNorm_eq_zero_iff (hs (hw.sub hv)) two_ne_zero).1 h3)
    exact eqOn_of_ae_eq isOpen_interior (fun x _ => hw.isSmoothAt x) (fun x _ => hv.isSmoothAt x)
      (h5.mono fun y hy hyK => sub_eq_zero.1 (hy (interior_subset hyK)))
      (mem_interior_iff_mem_nhds.2 hx)
  exact hlim K hK m ε hε

end FurtherProofs.InstantonKnot.MetricBundle
