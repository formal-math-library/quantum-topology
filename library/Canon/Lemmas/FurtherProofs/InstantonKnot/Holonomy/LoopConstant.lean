/-
Constants of the loops of an immersed solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FrameCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopVolume

/-!
# Constants of solid tori

The averages over the loops of an immersed solid torus in a Riemannian manifold of dimension three
satisfy estimates whose constants depend only on two properties of the immersion: it carries the
measure to at most a multiple of the volume, and its differential is bounded.

## Main definition

* `FurtherProofs.InstantonKnot.HasLoopBound T q c C`: these bounds up to the time `c`.

## Main result

* `FurtherProofs.InstantonKnot.exists_hasLoopBound`: finitely many immersed solid tori.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- The loops `q (·, y)` with `|y| ≤ 1` carry the measure up to the time `c` to at most `C` times
the volume, and the components of their differential in the frame are at most `C`. -/
structure HasLoopBound (T : MetricFrame I N 3) (q : ℝ × EuclideanSpace ℝ (Fin 2) → N) (c : ℝ)
    (C : ℝ≥0) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞ q
  one_le : 1 ≤ C
  map_le : (volume.restrict (Icc 0 c ×ˢ Metric.closedBall 0 1)).map q ≤ (C : ℝ≥0∞) • T.volume
  exists_mfderiv_eq (p : ℝ × EuclideanSpace ℝ (Fin 2)) : p ∈ Icc 0 c ×ˢ Metric.closedBall 0 1 →
    ∀ v : ℝ × EuclideanSpace ℝ (Fin 2), ∃ a : Fin 3 → ℝ,
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I q p v = ∑ i, a i • T.frame i (q p) ∧
        ∀ i, |a i| ≤ C * ‖v‖

variable {T : MetricFrame I N 3}

/-- Larger constants. -/
theorem HasLoopBound.mono {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {c : ℝ} {C C' : ℝ≥0}
    (h : HasLoopBound T q c C) (hC : C ≤ C') : HasLoopBound T q c C' where
  contMDiff := h.contMDiff
  one_le := h.one_le.trans hC
  map_le := h.map_le.trans (by gcongr)
  exists_mfderiv_eq p hp v := by
    obtain ⟨a, ha, haC⟩ := h.exists_mfderiv_eq p hp v
    exact ⟨a, ha, fun i => (haC i).trans (by gcongr)⟩

/-- Shorter loops. -/
theorem HasLoopBound.mono_time {q : ℝ × EuclideanSpace ℝ (Fin 2) → N} {c c' : ℝ} {C : ℝ≥0}
    (h : HasLoopBound T q c C) (hc : c' ≤ c) : HasLoopBound T q c' C where
  contMDiff := h.contMDiff
  one_le := h.one_le
  map_le := (Measure.map_mono (Measure.restrict_mono (prod_mono_left (Icc_subset_Icc_right hc))
    le_rfl) h.contMDiff.continuous.measurable).trans h.map_le
  exists_mfderiv_eq p hp := h.exists_mfderiv_eq p (prod_mono_left (Icc_subset_Icc_right hc) hp)

/-- **Immersed solid tori have constants.** -/
theorem exists_hasLoopBound [T2Space N] [BoundarylessManifold I N] (T : MetricFrame I N 3)
    {ι : Type*} [Fintype ι] {q : ι → ℝ × EuclideanSpace ℝ (Fin 2) → N}
    (hq : ∀ j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞ (q j))
    (hq' : ∀ j p, ‖p.2‖ ≤ 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I (q j) p)) (c : ℝ) :
    ∃ C : ℝ≥0, ∀ j, HasLoopBound T (q j) c C := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have hL : IsCompact (Icc 0 c ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  have h (j : ι) : ∃ C : ℝ≥0, HasLoopBound T (q j) c C := by
    have hd : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = finrank ℝ E := by
      have h1 := finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index (q j 0)))
      rw [show finrank ℝ E = _ from h1]
      simp
    obtain ⟨C₂, hC₂, hmap⟩ := exists_map_restrict_le T (hq j) hd hL fun p hp =>
      hq' j p (mem_closedBall_zero_iff.1 hp.2)
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_mfderiv_eq_sum T (hq j) hL
    refine ⟨C₂ + C₁.toNNReal, hq j, hC₂.trans le_self_add, hmap.trans ?_, fun p hp v => ?_⟩
    · gcongr
      exact le_self_add
    · obtain ⟨a, ha, haC⟩ := hC₁ p hp v
      refine ⟨a, ha, fun i => (haC i).trans ?_⟩
      gcongr
      rw [NNReal.coe_add, Real.coe_toNNReal _ hC₁0]
      exact le_add_of_nonneg_left C₂.2
  choose C hC using h
  exact ⟨∑ j, C j, fun j => (hC j).mono
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))⟩

end FurtherProofs.InstantonKnot
