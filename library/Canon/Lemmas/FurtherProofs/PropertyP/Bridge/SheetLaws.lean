/-
Laws for two sheets of holes which cross.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SheetPair

/-!
# Laws for two sheets

Two sheets of holes which cross at different times are cut along the crossing and joined.  There are
two ways.  In one of them the orientations of the sheets fit.  In a collar where both sheets turn,
the other way makes all numbers zero, because the joined sheets have a fold.

## Main definitions

* `FurtherProofs.PropertyP.ResolvesCrossings n`: the law for crossings.
* `FurtherProofs.PropertyP.HidesFolds n`: the law for folds.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The law for crossings**: if the sheets which are joined in one way make all numbers zero, then
the sheets which cross and those which are joined in the other way can replace each other. -/
def ResolvesCrossings (n : Counting) : Prop :=
  ∀ {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {F G W : ℝ × C → ℂ}
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
    {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region}
    {hW : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ W C.region},
    (C.withHole F hF).IsRing κ crossingHole → (C.withHole G hG).IsRing κ smoothHole →
    (C.withHole W hW).IsRing κ foldHole →
    (C.withHole F hF).IsEqualOff G (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) →
    (C.withHole F hF).IsEqualOff W (κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2}) →
    ∀ {K : Set (ℝ × C)}, κ '' {q | q.1 ≠ 0 ∧ Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 4} ⊆ K →
      (C.withHole W hW).IsInvisible n K →
      (C.withHole F hF).IsReplaceable n G K ∧ (C.withHole G hG).IsReplaceable n F K

/-- The part of the cylinder over a collar. -/
def collarPart {N S : Type} (J : S × ℝ → N) (ρ : ℝ) : Set (ℝ × N) :=
  Ioo (1 / 10) (9 / 10) ×ˢ (J '' (univ ×ˢ Ioo (-ρ) ρ))

/-- **The law for folds**: let both maps turn in a collar, so that the quotient turns back in its
middle.  Then the hole along the fibre of the quotient makes all numbers zero. -/
def HidesFolds (n : Counting) : Prop :=
  ∀ {C : HoledCylinder} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (_ : Manifold.Orientation (𝓡 2) S) {ρ : ℝ} {g : S → ℂ} {J : S × ℝ → C} {B E : C → ℂ}
    {r : ℝ × C → ℂ}, IsSheetPair ρ g J B E → 2 * Real.pi ≤ ρ → IsCircleMap C.right →
    IsCrossing g (fun s => C.right (J (s, 0))) → ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ r →
    (∀ p ∈ collarPart J ρ, p ∈ C.region ∧ r p ≠ 0 ∧
      C.hole p = r p * fibreHole (p.1 - 1 / 2 : ℝ) (-(conj (E p.2) * B p.2))) →
    C.IsInvisible n (collarPart J ρ)

end FurtherProofs.PropertyP
