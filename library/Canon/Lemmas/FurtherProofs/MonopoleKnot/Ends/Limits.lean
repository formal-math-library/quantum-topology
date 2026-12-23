/-
Fields on four-manifolds with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation

/-!
# Limits at the ends

The limits of monopoles at an end are classes of critical points on the slice.  A field has given
limits if it is near, after a gauge transformation, one which is constant far out on each end.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsConstantAfter`: the field is constant far out on
  an end.
* `FurtherProofs.MonopoleKnot.withLimits Φ a`: the fields with the limits `a` at the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T}

/-- On the end the field `v` is constant from the time `R` on, and a critical point of the
class `a`. -/
def SpincBundle.End.IsConstantAfter (e : S.End) (v : M → PairSpace) (a : e.datum.CriticalClass)
    (R : ℝ) : Prop :=
  ∃ x, a.IsRepresentedBy x ∧
    ∀ t, R < e.sign * t → e.time v t = 0 ∧ e.slice v t = x

/-- The fields with the limits `a` at the ends. -/
def withLimits [MeasurableSpace M] [BorelSpace M] {κ : Type*} (Φ : κ → S.End)
    (a : ∀ k, (Φ k).datum.CriticalClass) : Set (M → PairSpace) :=
  {v | ∃ v₀ w R, S.pairs.IsSmooth v₀ ∧ IsGaugeEquivalent T v w ∧ T.IsNear w v₀ ∧
    ∀ k, (Φ k).IsConstantAfter v₀ (a k) R}

end FurtherProofs.MonopoleKnot
