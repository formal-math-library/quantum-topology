/-
Bifolds of dimension four with cylindrical ends as orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Slice

/-!
# Bifolds with cylindrical ends

A bifold of dimension four with a bundle may have ends which are half cylinders over closed bifolds
of dimension three with bundles.

## Main definitions

* `FurtherProofs.Orbifold.Official.BifoldEnds`: the ends.
* `FurtherProofs.Orbifold.Official.BifoldEnds.time`: the time on ends which begin later.
* `FurtherProofs.Orbifold.Official.BifoldEnds.IsConstantAfter`: connections which do not depend on
  the time far out.
-/

open scoped Manifold ContDiff Quaternion
open Set Function InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*}

/-- The ends of a bifold with the metric `g` and the bundle `P` are half cylinders over the closed
bifolds `N e`.  The times on the end `e` have the sign `ε e`, up to which they are larger than
`ρ e`. -/
structure BifoldEnds (g : BifoldMetric A) (P : BifoldBundle A) (N : κ → BifoldSlice)
    (ε ρ : κ → ℝ) where
  /-- The half cylinders. -/
  collar (e : κ) : ℝ × (N e).Space → W
  /-- The charts which are products. -/
  index (e : κ) : (N e).atlas.Index → A.Index
  isPiece (e : κ) : IsPiece g (N e).metric {t | ρ e < ε e * t} (collar e) (index e)
  isPullBack (e : κ) : IsPullBack P (N e).bundle {t | ρ e < ε e * t} (index e)
  sign_mul_self (e : κ) : ε e * ε e = 1
  disjoint : Pairwise (onFun Disjoint fun e => collar e '' {p | ρ e < ε e * p.1})
  isClosed (e : κ) {r : ℝ} : ρ e < r → IsClosed (collar e '' {p | r ≤ ε e * p.1})
  isCompact {δ : ℝ} : 0 ≤ δ → IsCompact (⋃ e, collar e '' {p | ρ e + δ < ε e * p.1})ᶜ

namespace BifoldEnds

variable {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  (D : BifoldEnds g P N ε ρ)

/-- The time on the end `e` at the time `t` of an end which begins later by `δ`. -/
@[nolint unusedArguments]
def time (_ : BifoldEnds g P N ε ρ) (δ : ℝ) (e : κ) (t : ℝ) : ℝ := t + ε e * (ρ e + δ)

/-- On the ends without their first parts of the length `δ` the connection `B` is that of the slices
at all times. -/
def IsConstantAfter (B : FrameOneForm A) (δ : ℝ) : Prop :=
  ∀ (e : κ) (t : ℝ), ρ e + δ < ε e * t →
    timePart (D.index e) B t = 0 ∧ slicePart (D.index e) B t = (N e).form

end BifoldEnds

end FurtherProofs.Orbifold.Official
