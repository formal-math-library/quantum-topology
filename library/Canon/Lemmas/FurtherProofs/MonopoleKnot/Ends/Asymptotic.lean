/-
Fields on the ends of four-manifolds which tend exponentially to their limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Exponential convergence at an end

A field in temporal gauge on an end is a path of pairs on the slice.  For monopoles it tends to a
critical point exponentially, with all derivatives.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic v x r δ`: the field `v` tends to the
  pair `x`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.End

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- On the end the field `v` is in temporal gauge from the time `r` on, and it tends to the pair `x`
with all derivatives, exponentially with the rate `δ`. -/
structure IsAsymptotic (e : S.End) (v : M → PairSpace) (x : MonopoleFloer.Field e.datum.Slice)
    (r δ : ℝ) : Prop where
  time_eq_zero (t : ℝ) : r < e.sign * t → e.time v t = 0
  pathNorm_le (k : ℕ) : ∃ C, ∀ s > r, pathNormNat e.datum.frame k
    (fun t => e.slice v (e.sign * (s + t)) - x) ≤ C * Real.exp (-δ * s)

end FurtherProofs.MonopoleKnot.SpincBundle.End
