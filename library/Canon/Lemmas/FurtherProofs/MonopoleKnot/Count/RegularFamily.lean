/-
Families of Seiberg-Witten equations whose solutions can be counted.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Regular families of Seiberg-Witten equations

The monopoles on a four-manifold with ends can be counted if those of small dimension are regular.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsRegularOver P W c U k`: families which are
  regular over an open set `U` of parameters.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

/-- The monopoles with the condition `c` and with parameters in `U` are regular up to the dimension
`k`.  The parameters of those of dimension zero do not come near the boundary of `U`. -/
structure IsRegularOver (P : S.Family Λ) (W : S.Ends N ε) (c : Λ → (M → PairSpace) → Φ) (U : Set Λ)
    (k : ℤ) : Prop where
  hasRegularEnds : P.HasRegularEnds W c
  isOpen : IsOpen U
  isCompact_closure : IsCompact (closure U)
  isRegularTo (x : ∀ k, (N k).CriticalClass) :
    (P.problem c).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} k
  notMem_frontier (x : ∀ k, (N k).CriticalClass) :
    ∀ z ∈ (P.problem c).solutions (W.ofDimension (P.problem c) x 0), z.1 ∉ frontier U

end FurtherProofs.MonopoleKnot.SpincBundle.Family
