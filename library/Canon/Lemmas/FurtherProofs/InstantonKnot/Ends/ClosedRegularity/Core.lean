/-
Regularity of solutions over closed three-manifolds.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation

/-!
# Functions which do not depend on the time

* `FurtherProofs.InstantonKnot.convergesLocally_comp_snd`: functions which do not depend on the
  time converge on compact sets.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (ConvergesLocally)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

omit [T2Space N] in
/-- Functions which do not depend on the time converge on compact sets. -/
theorem convergesLocally_comp_snd {n : ℕ} (T : MetricFrame I N n) {V : Type*}
    [NormedAddCommGroup V] {u : ℕ → N → V} {f : N → V} (h : ConvergesInMean 2 T.volume u f) :
    ConvergesLocally 2 T.cylinder.volume (fun k p => u k p.2) fun p => f p.2 := fun K hK => by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  set ν := (volume : Measure ℝ).restrict (Prod.fst '' K)
  have hν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hK.image continuous_fst).measure_lt_top⟩
  have h1 : T.cylinder.volume.restrict K ≤ ν.prod T.volume := by
    rw [T.volume_cylinder, ← Measure.restrict_univ (μ := T.volume), Measure.prod_restrict,
      Measure.restrict_univ]
    have h2 : K ⊆ (Prod.fst '' K) ×ˢ univ := fun p hp => ⟨mem_image_of_mem _ hp, mem_univ _⟩
    exact Measure.restrict_mono h2 le_rfl
  refine ⟨fun k => ((h.1 k).comp_snd ν).mono_measure h1, (h.2.1.comp_snd ν).mono_measure h1, ?_⟩
  have h2 : Tendsto (fun k => (ν univ) ^ (1 / (2 : ℝ≥0∞)).toReal •
      eLpNorm (u k - f) 2 T.volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h.2.2 (Or.inr (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => (eLpNorm_mono_measure _ h1).trans_eq ?_
  have h3 : AEStronglyMeasurable (u k - f) (Measure.map Prod.snd (ν.prod T.volume)) := by
    rw [Measure.map_snd_prod]
    exact (((h.1 k).sub h.2.1).1).smul_measure _
  rw [← eLpNorm_smul_measure_of_ne_top (by simp), ← Measure.map_snd_prod,
    eLpNorm_map_measure h3 measurable_snd.aemeasurable]
  rfl

end FurtherProofs.InstantonKnot
