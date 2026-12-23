/-
Subsets of a space which do not separate it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Connected
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# Sets which do not separate

Thin subsets of closed manifolds of dimension three, and closed subsets of codimension two of all
manifolds, have dense complements and do not separate connected open sets.

## Main definition

* `FurtherProofs.Orbifold.IsNonseparating S`: such sets.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.isNonseparating`: thin sets.
* `FurtherProofs.Orbifold.IsSlight.isNonseparating`: sets of codimension two.
-/

open scoped Manifold ContDiff

namespace FurtherProofs

/-- The complement of the set `S` is dense, and `S` does not separate connected open sets. -/
structure Orbifold.IsNonseparating {M : Type*} [TopologicalSpace M] (S : Set M) : Prop where
  dense_compl : Dense Sᶜ
  isPreconnected_diff {O : Set M} : IsOpen O → IsPreconnected O → IsPreconnected (O \ S)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

theorem Orbifold.IsSlight.isNonseparating (h : IsSlight I S) : IsNonseparating S :=
  ⟨h.dense_compl, h.isPreconnected_diff⟩

theorem InstantonKnot.IsThin.isNonseparating [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 3}
    (h : IsThin T S) : Orbifold.IsNonseparating S :=
  ⟨h.dense_compl, h.isPreconnected_diff⟩

end FurtherProofs
