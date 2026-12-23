/-
Integrals over the necks and the ends of four-manifolds with spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Integrals over necks and ends

An integral over a neck of a four-manifold is an integral over the times and the slices.  On an end
the times are counted from the inside to the outside.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.setIntegral_target`: necks.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.setIntegral_target`: ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.setIntegral_ends`: all ends of a four-manifold.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {f : M → ℝ}

/-- **Integrals over a neck** are integrals over the times and the slices. -/
theorem Neck.setIntegral_target (N : S.Neck) (hf : Integrable f T.volume) :
    IntegrableOn (fun t => ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame) N.times ∧
      ∫ t in N.times, ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame =
        ∫ x in N.map.target, f x ∂T.volume := by
  have hj := N.isIdentification_plus.toIsIdentification
  have : SecondCountableTopology N.datum.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.datum.Slice
  have := SeibergWitten.isFiniteMeasure_frameVolume N.datum.isLocalFrameOn
  set ν := frameVolume N.datum.frame
  have hμ : N.datum.metric.cylinder.volume.restrict N.map.source =
      (volume.restrict N.times).prod ν := by
    rw [N.source_map, MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
    rfl
  have h1 : Integrable (fun p => f (N.map p)) ((volume.restrict N.times).prod ν) := by
    rw [← hμ]
    refine (integrable_map_measure ?_ hj.aemeasurable).1 ?_ <;> rw [hj.map_restrict]
    exacts [hf.1.restrict, hf.restrict]
  refine ⟨h1.integral_prod_left, ?_⟩
  rw [← integral_prod _ h1, ← hμ, hj.integral_comp hf.1]

/-- **Integrals over an end** are integrals over the times, counted from the inside, and the
slices. -/
theorem End.setIntegral_target (e : S.End) (hf : Integrable f T.volume) :
    IntegrableOn (fun s => ∫ y, f (e.map (e.sign * s, y)) ∂frameVolume e.datum.frame) (Ioi 0) ∧
      ∫ s in Ioi 0, ∫ y, f (e.map (e.sign * s, y)) ∂frameVolume e.datum.frame =
        ∫ x in e.map.target, f x ∂T.volume := by
  have h0 : e.sign ≠ 0 := fun h => by simpa [h] using e.sign_mul_self
  have h1 : MeasurePreserving (e.sign * ·) := by
    refine ⟨measurable_const_mul _, ?_⟩
    have h : |e.sign| = 1 := e.toMetricEnd.abs_sign
    rw [Real.map_volume_mul_left h0, abs_inv, h]
    simp
  have h2 : (e.sign * ·) ⁻¹' e.times = Ioi (0 : ℝ) := by
    ext s
    rw [mem_preimage, e.mem_times, ← mul_assoc, e.sign_mul_self, one_mul, mem_Ioi]
  have h3 := (Homeomorph.mulLeft₀ e.sign h0).measurableEmbedding
  obtain ⟨h4, h5⟩ := e.toNeck.setIntegral_target hf
  rw [← h2, ← h5]
  exact ⟨(h1.integrableOn_comp_preimage h3).2 h4, h1.setIntegral_preimage_emb h3
    (fun t => ∫ y, f (e.map (t, y)) ∂frameVolume e.datum.frame) e.times⟩

/-- **Integrals over all ends.** -/
theorem setIntegral_ends {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hf : Integrable f T.volume) :
    ∫ x in {x | 0 < τ x}, f x ∂T.volume = ∑ k, ∫ s in Ioi 0,
      ∫ y, f ((Φ k).map ((Φ k).sign * s, y)) ∂frameVolume (Φ k).datum.frame := by
  rw [← h.iUnion_target]
  refine (integral_iUnion_fintype (fun k => (Φ k).map.open_target.measurableSet) h.disjoint
    fun k => hf.integrableOn).trans ?_
  exact Finset.sum_congr rfl fun k _ => ((Φ k).setIntegral_target hf).2.symm

end FurtherProofs.MonopoleKnot.SpincBundle
