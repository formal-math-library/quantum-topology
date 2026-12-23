/-
The volume of the ends of an orbifold between two times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End

/-!
# The volume of the ends between two times

On the ends of an orbifold the time has a bounded density: the volume between two times is at most a
multiple of the difference of the times.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.exists_map_restrict_le`: the density of the time.
* `FurtherProofs.Orbifold.IsEndSystem.exists_volume_Icc_le`: the volume between two times.
-/

open scoped ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}

/-- **The time has a bounded density** on the ends. -/
theorem IsEndSystem.exists_map_restrict_le {n : ℕ} {T : MetricFrame I M (n + 1)}
    {Φ : κ → T.End J} (h : IsEndSystem τ Φ) :
    ∃ V : ℝ≥0, (T.volume.restrict {x | 0 < τ x}).map τ ≤ V • volume := by
  have := Fintype.ofFinite κ
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  have hfin (k : κ) : (Φ k).frame.volume univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hk (k : κ) {s : Set ℝ} (hs : MeasurableSet s) :
      T.volume (τ ⁻¹' s ∩ (Φ k).map.target) ≤ (Φ k).frame.volume univ * volume s := by
    have h1 : MeasurableSet (τ ⁻¹' s) := hτ hs
    rw [← Measure.restrict_apply h1, ← (Φ k).isIdentification.map_restrict,
      Measure.map_apply_of_aemeasurable (Φ k).isIdentification.aemeasurable h1,
      Measure.restrict_apply' (Φ k).map.open_source.measurableSet, MetricFrame.volume_cylinder]
    have h2 : (Φ k).map ⁻¹' (τ ⁻¹' s) ∩ (Φ k).map.source ⊆
        ((fun t => (Φ k).sign * t) ⁻¹' s) ×ˢ univ := fun p hp => by
      refine ⟨?_, mem_univ _⟩
      rw [mem_preimage, ← h.apply_map k p hp.2]
      exact hp.1
    refine (measure_mono h2).trans_eq ?_
    rw [Measure.prod_prod, mul_comm]
    congr 1
    rcases mul_self_eq_one_iff.1 (Φ k).sign_mul_self with h3 | h3 <;> rw [h3]
    · simp
    · simp
  refine ⟨∑ k, ((Φ k).frame.volume univ).toNNReal, Measure.le_iff.2 fun s hs => ?_⟩
  rw [Measure.map_apply hτ hs, Measure.restrict_apply (hτ hs), ← h.iUnion_target, inter_iUnion,
    Measure.smul_apply, ENNReal.smul_def, ENNReal.ofNNReal_finsetSum, smul_eq_mul, Finset.sum_mul]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ENNReal.coe_toNNReal (hfin k)]
  exact hk k hs

/-- **The volume of the ends between two times.** -/
theorem IsEndSystem.exists_volume_Icc_le {n : ℕ} {T : MetricFrame I M (n + 1)} {Φ : κ → T.End J}
    (h : IsEndSystem τ Φ) : ∃ C : ℝ≥0, ∀ a b : ℝ,
      T.volume {x | 0 < τ x ∧ τ x ∈ Icc a b} ≤ C * ENNReal.ofReal (b - a) := by
  obtain ⟨V, hV⟩ := h.exists_map_restrict_le
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  refine ⟨V, fun a b => ?_⟩
  have h1 := hV (Icc a b)
  rw [Measure.map_apply hτ measurableSet_Icc, Measure.restrict_apply (hτ measurableSet_Icc),
    inter_comm, Measure.smul_apply, Real.volume_Icc] at h1
  exact h1

end FurtherProofs.Orbifold
