/-
Compact sets of orbits of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrbitSpace

/-!
# Compact sets of orbits

A set of solutions whose sequences have subsequences with fields that come close to a solution after
gauge transformations belongs to a compact set of orbits.

## Main result

* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.isCompact_closure`
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

namespace FurtherProofs.InstantonKnot.Problem.SolutionSpace

/-- Relatively compact sets, by sequences. -/
private theorem isCompact_closure_of_seq {X : Type*} [PseudoEMetricSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)) : IsCompact (closure s) := by
  refine IsSeqCompact.isCompact fun v hv => ?_
  choose u hu huv using fun n => EMetric.mem_closure_iff.1 (hv n) ((n : ℝ≥0∞) + 1)⁻¹ (by simp)
  obtain ⟨a, φ, hφ, ha⟩ := h u hu
  refine ⟨a, mem_closure_of_tendsto ha (.of_forall fun n => hu _), φ, hφ,
    ha.congr_uniformity (uniformity_basis_edist_inv_nat.tendsto_right_iff.2 fun i _ => ?_)⟩
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [edist_comm]
  refine (huv _).trans_le (ENNReal.inv_le_inv.2 ?_)
  exact le_self_add.trans (add_le_add_left (Nat.cast_le.2 (hn.trans (hφ.id_le n))) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [Zero Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- **Compact sets of orbits** of solutions. -/
theorem isCompact_closure {S : Set (P.SolutionSpace K)}
    (h : ∀ z : ℕ → P.SolutionSpace K, (∀ n, z n ∈ S) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ z' : P.SolutionSpace K, Tendsto (fun n => (z (φ n)).parameter) atTop (𝓝 z'.parameter) ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
          T.IsClose ∅ (F.gaugeTransform g (z (φ n)).field) z'.field δ) :
    IsCompact (closure (OrbitSpace.mk '' S : Set (OrbitSpace F.boundedGaugeGroup _))) := by
  refine isCompact_closure_of_seq fun u hu => ?_
  choose z hz hzu using hu
  obtain ⟨φ, hφ, z', h1, h2⟩ := h z hz
  obtain ⟨g, hg⟩ := exists_tendsto_smul h1 h2
  refine ⟨.mk z', φ, hφ, ((OrbitSpace.continuous_mk.tendsto z').comp hg).congr fun n => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hzu]
  exact (OrbitSpace.mk_eq_iff.2 ⟨g n, rfl⟩).symm

end FurtherProofs.InstantonKnot.Problem.SolutionSpace
