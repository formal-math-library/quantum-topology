/-
Paths over the ends of a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds

/-!
# Paths on the ends

The framings of critical connections are borders of slow paths over the line.  They are moved far
out on the ends of a cobordism with data of singular instanton homology.

## Main definitions

* `FarTopology.Excision.CobordismData.placed`: paths on the line, moved far out on an end.
* `FarTopology.Excision.CobordismData.readBack`: one-forms on an end, as paths about a late time.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄) [Nonempty X.Y] [Nonempty X'.Y]
  (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve)
  (c : MarkedConnection E.atlas univ w₄)

/-- A path of pairs on the line, moved by `T` in the direction of the end `e`, as a section and a
self-dual two-form on the cobordism. -/
def placed :
    ∀ e, ℝ → PairPaths (E.slices α β e).atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas
  | .inl _, T, v => endsForm E.leftEnd E.rightEnd c.bundle (placeEarly.moved T v) 0
  | .inr _, T, v => endsForm E.leftEnd E.rightEnd c.bundle 0 (placeLate.moved T v)

/-- A one-form on the end `e`, read back about the time `T` in the direction of the end. -/
def readBack : ∀ e, ℝ → FrameOneForm E.atlas → PairPaths (E.slices α β e).atlas
  | .inl _, T, u => placeEarly.back T (E.leftEnd.oneFormPath u)
  | .inr _, T, u => placeLate.back T (E.rightEnd.oneFormPath u)

/-- The factor of a path which is moved by `T` in the direction of the end `e`, with the weight
`exp (η t)`. -/
def moveFactor (η : ℝ) (e : Fin 1 ⊕ Fin 1) (T : ℝ) : ℝ :=
  Real.exp (-(η * Sum.elim (fun _ => -1) (fun _ => 1) e * T))

end FarTopology.Excision.CobordismData
