/-
The law of the time on the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The law of the time

On the torus ends of a framed four-manifold the time has a constant density.  So the norms of
functions which decay exponentially with the distance from a time do not depend on this time.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_exp_le`: functions which decay exponentially.
* `FurtherProofs.PropertyP.IsTorusTime.exists_map_restrict_le`: the density of the time.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- Functions on the line which decay exponentially. -/
theorem memLp_exp_neg_mul_abs {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    MemLp (fun s : ℝ => Real.exp (-r * |s|)) p := by
  have hc : Continuous fun s : ℝ => Real.exp (-r * |s|) := by fun_prop
  have hb : -r * p.toReal < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.2 hr) (ENNReal.toReal_pos hp0 hp)
  refine (integrable_norm_rpow_iff hc.aestronglyMeasurable hp0 hp).1 (.of_integral_ne_zero ?_)
  have h1 := integral_comp_abs (f := fun s => Real.exp (-r * p.toReal * s))
  rw [integral_exp_mul_Ioi hb, mul_zero, Real.exp_zero] at h1
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, mul_right_comm _ |_| _, h1]
  exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.2 one_ne_zero) hb.ne)

/-- **Exponential decay** with the distance from a time, if the times have a bounded density. -/
theorem exists_eLpNorm_exp_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {τ : X → ℝ}
    (hτ : Measurable τ) {V : ℝ≥0} (hV : μ.map τ ≤ V • volume) {r : ℝ} (hr : 0 < r) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ s, eLpNorm (fun x => Real.exp (-r * |τ x - s|)) p μ ≤ C := by
  have h := (memLp_exp_neg_mul_abs hr hp0 hp).smul_measure (c := (V : ℝ≥0∞)) ENNReal.coe_ne_top
  refine ⟨(eLpNorm (fun s : ℝ => Real.exp (-r * |s|)) p ((V : ℝ≥0∞) • volume)).toNNReal,
    fun s => ?_⟩
  rw [ENNReal.coe_toNNReal h.2.ne]
  have hs : MeasurePreserving (fun t : ℝ => t - s) ((V : ℝ≥0∞) • volume) ((V : ℝ≥0∞) • volume) :=
    (measurePreserving_sub_right volume s).smul_measure _
  have hc : Continuous fun t : ℝ => Real.exp (-r * |t - s|) := by fun_prop
  calc eLpNorm (fun x => Real.exp (-r * |τ x - s|)) p μ
      = eLpNorm (fun t => Real.exp (-r * |t - s|)) p (μ.map τ) :=
        (eLpNorm_map_measure hc.aestronglyMeasurable hτ.aemeasurable).symm
    _ ≤ eLpNorm (fun t => Real.exp (-r * |t - s|)) p ((V : ℝ≥0∞) • volume) :=
        eLpNorm_mono_measure _ hV
    _ = _ := eLpNorm_comp_measurePreserving (g := fun s : ℝ => Real.exp (-r * |s|)) h.1 hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **The time has a bounded density** on torus ends. -/
theorem IsTorusTime.exists_map_restrict_le [Finite κ] (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ V : ℝ≥0, ((frameVolume e).restrict {x | 0 < τ x}).map τ ≤ V • volume := by
  cases nonempty_fintype κ
  have hτ : Measurable τ := h.contMDiff.continuous.measurable
  have h1 : ∀ k, ((frameVolume e).restrict (Φ k).region).map τ ≤
      (∏ i, (Φ k).length i).toNNReal • volume := fun k => by
    have h2 : τ ∘ (Φ k).toFun =ᵐ[volume.restrict endCube] Prod.fst := by
      filter_upwards [ae_restrict_mem measurableSet_endCube] with p hp
      exact h.height k p.1 p.2 hp.1
    rw [← (Φ k).smul_map_restrict he, Measure.map_smul,
      AEMeasurable.map_map_of_aemeasurable hτ.aemeasurable (Φ k).aemeasurable_toFun,
      Measure.map_congr h2, endCube, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.map_fst_prod, Measure.restrict_apply_univ, volume_pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, one_smul]
    exact Measure.le_iff'.2 fun s => mul_le_mul' le_rfl (Measure.restrict_le_self s)
  refine ⟨∑ k, (∏ i, (Φ k).length i).toNNReal, ?_⟩
  have h3 : {x | 0 < τ x} ⊆ ⋃ k, (Φ k).region := fun x hx => by
    obtain ⟨k, y, hy⟩ := h.exists_eq x hx
    exact mem_iUnion.2 ⟨k, (τ x, y), hx, hy⟩
  calc ((frameVolume e).restrict {x | 0 < τ x}).map τ
      ≤ (Measure.sum fun k => (frameVolume e).restrict (Φ k).region).map τ :=
        Measure.map_mono ((Measure.restrict_mono_set _ h3).trans Measure.restrict_iUnion_le) hτ
    _ = ∑ k, ((frameVolume e).restrict (Φ k).region).map τ := by
        rw [Measure.map_sum hτ.aemeasurable, Measure.sum_fintype]
    _ ≤ _ := (Finset.sum_le_sum fun k _ => h1 k).trans_eq (Finset.sum_smul ..).symm

end FurtherProofs.PropertyP
