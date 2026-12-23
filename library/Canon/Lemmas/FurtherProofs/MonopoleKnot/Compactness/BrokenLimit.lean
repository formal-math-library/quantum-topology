/-
Limits of monopoles on a four-manifold with ends, where trajectories are lost.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.EndLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism

/-!
# Broken limits

A sequence of monopoles with bounded energy on a four-manifold with ends converges on compact sets,
after gauge transformations and for a subsequence.  At each end finitely many trajectories are lost.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsBrokenLimit`: such limits.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ}

/-- The pairs `u n` tend to `a` on compact sets.  On the ends they are trajectories from the time
`t₀` on, and the end `k` loses `m k` trajectories. -/
structure SpincBundle.Ends.IsBrokenLimit (W : S.Ends N ε) (t₀ : ℝ) (u : ℕ → M → PairSpace)
    (a : M → PairSpace) (m : κ → ℕ) : Prop where
  pos : 0 < t₀
  isSmooth : S.pairs.IsSmooth a
  convergesSmoothly : S.pairs.ConvergesSmoothly univ u a
  isBrokenLimit (k : κ) : ∃ z τ w x,
    (W.toEnd k).IsBrokenLimit t₀ (fun _ => ⊤) u z (m := m k) τ w x

end FurtherProofs.MonopoleKnot
