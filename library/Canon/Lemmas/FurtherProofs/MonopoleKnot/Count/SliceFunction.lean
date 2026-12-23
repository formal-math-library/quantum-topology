/-
Invariant functions of the pairs on the slices of an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs

/-!
# Functions of the slices

A function of the pairs on a slice which is invariant under gauge transformations and smooth enough
in the norm of `L²` tells the classes of critical points apart.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsInvariantFunction f`: such functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNear`: pairs near a class of critical points.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClock f s`: the function `f` is zero near the class `s`
  and one near all others.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The function `f` of the smooth pairs is invariant under gauge transformations and of class `C²`
in the norm of `L²`. -/
structure IsInvariantFunction (f : MonopoleFloer.Field D.Slice → ℝ) : Prop where
  apply_gaugeField {x : MonopoleFloer.Field D.Slice} {g : D.Slice → ℂ} : IsSmoothField x →
    g ∈ gaugeGroup D.Slice → f (gaugeField D.isLocalFrameOn D.field g x) = f x
  exists_contDiff : ∃ c : Lp SlicePair 2 D.metric.volume → ℝ, ContDiff ℝ 2 c ∧
    ∀ x, IsSmoothField x → ∀ w : Lp SlicePair 2 D.metric.volume,
      w =ᵐ[D.metric.volume] D.toSection (0, x) → f x = c w

/-- The pair `x` has a transform within `δ` of a critical point of the class `s`. -/
def IsNear (δ : ℝ) (x : MonopoleFloer.Field D.Slice) (s : D.CriticalClass) : Prop :=
  ∃ y, s.IsRepresentedBy y ∧ ∃ g ∈ gaugeGroup D.Slice,
    fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x - y) ≤ δ

/-- The function `f` is zero near the class `s` and one near all others. -/
def IsClock (f : MonopoleFloer.Field D.Slice → ℝ) (s : D.CriticalClass) : Prop :=
  ∃ δ > 0, ∀ x, IsSmoothField x →
    (D.IsNear δ x s → f x = 0) ∧ ∀ s' ≠ s, D.IsNear δ x s' → f x = 1

end FurtherProofs.MonopoleKnot.SliceDatum
