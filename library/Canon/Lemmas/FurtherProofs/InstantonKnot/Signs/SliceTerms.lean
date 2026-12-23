/-
Terms of order zero over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ShiftFlow

/-!
# Terms of order zero over a closed manifold

## Main results

* `FurtherProofs.InstantonKnot.IsExtension.exists_term`: the part of order zero of an operator
  acts on the square integrable sections.
* `FurtherProofs.InstantonKnot.isHyperbolic_of_isSymmetric`: terms with which a symmetric operator
  is bounded below.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (perturbed_apply)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Symmetric terms with which an operator is bounded below on paths. -/
theorem isHyperbolic_of_isSymmetric {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D Q : End ℝ S} {B : Completion S →L[ℝ] Completion S} (hB : ∀ v : S, B v = Q v)
    (hQ : Q.IsSymmetric) {c : ℝ} (h : IsPathBounded (D + Q) (D + Q) c) : IsHyperbolic D B c := by
  refine ⟨Q, Q, hB, fun v => ?_, h⟩
  refine Completion.denseRange_coe.eq_of_inner_left ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hB, Completion.inner_coe, Completion.inner_coe, hQ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D : End ℝ (SmoothSection F)}

/-- The part of order zero on the square integrable sections. -/
theorem IsExtension.exists_term (hβ : IsParallelSymbol F F β) (h : IsExtension β K D) :
    ∃ B : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F), ∀ v : SmoothSection F,
      B v = ((D v - hβ.operator v : SmoothSection F) : Completion (SmoothSection F)) := by
  refine ⟨((D - hβ.operator).mkContinuous ‖K‖ fun v => ?_).completion, fun v =>
    ContinuousLinearMap.completion_apply_coe _ v⟩
  have h1 := (hβ.isExtension_add_smul 0).perturbed_jet v
  rw [zero_smul, zero_smul, add_zero] at h1
  have h2 : SmoothSection.toLp F (D v - hβ.operator v) = K (SmoothSection.toLp F v) := by
    rw [map_sub, ← h.perturbed_jet v, ← h1, perturbed_apply, perturbed_apply,
      SmoothSection.jetValue_jet]
    simp
  rw [LinearMap.sub_apply, ← (SmoothSection.toLp F).norm_map, ← (SmoothSection.toLp F).norm_map v,
    h2]
  exact K.le_opNorm _

end FurtherProofs.InstantonKnot
