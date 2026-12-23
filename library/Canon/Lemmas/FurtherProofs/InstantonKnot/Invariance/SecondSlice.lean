/-
Slices on variations of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SignedCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Slices on sections of class `L²_2`

Some equations of gauge theory are differentiable on the variations of class `L²_2` only.  This file
collects what the analysis has to show about the equation with gauge fixing near one solution.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.IsSecondSlice F' K z Ψ`: the small zeros of `Ψ` are bounded
  fields in `K`, and the linearised problems are continuous along them.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Slices on variations of class `L²_2`.**  The map `Ψ` is the equation with gauge fixing near
the solution `z`.  Its small zeros are bounded with their derivatives and give fields in `K`, and
the linearised problems are continuous along them. -/
structure IsSecondSlice (P : Problem 𝒯 Λ Φ) (F' : MetricBundle T D) (K : Set (Λ × (M → V)))
    (z : Λ × (M → V)) (Ψ : Λ × 𝒯.bundle.secondJets → F'.jets × Φ) : Prop extends
    P.IsSecondSliceMap F' z Ψ where
  contDiff : ContDiff ℝ 1 Ψ
  isLinearization : P.IsLinearization z (P.linearization z)
  isPart : IsPart ((ContinuousLinearMap.id ℝ Λ).prodMap 𝒯.bundle.toJet)
    (F'.jetValue.prodMap (ContinuousLinearMap.id ℝ Φ)) (fderiv ℝ Ψ 0) (P.linearization z)
  eventually_exists : ∀ᶠ y in 𝓝 0, Ψ y = 0 → ∃ w, 𝒯.bundle.IsSecondJet y.2.1 w ∧
    𝒯.bundle.IsBounded w ∧ z + (y.1, fun x => 𝒯.inclusion (w x)) ∈ K
  eventually_linearization_mem : ∀ N ∈ 𝓝 (P.linearization z), ∀ᶠ y in 𝓝 0, Ψ y = 0 →
    ∀ w, 𝒯.bundle.IsSecondJet y.2.1 w →
      P.linearization (z + (y.1, fun x => 𝒯.inclusion (w x))) ∈ N

end FurtherProofs.InstantonKnot.Problem
