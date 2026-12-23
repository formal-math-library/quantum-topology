/-
Graph manifolds that are no L-spaces.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness

/-!
# Graph manifolds that are no L-spaces

Being an L-space is a property of closed trees of pieces, as the space of a tree is unique.  The
spheres with three exceptional fibres are the closed trees with one pair of pants and three solid
tori; they depend on the slopes of the meridians only.

## Main definitions

* `GraphManifold.ClosedCode.NoLSpace`: the spaces of the closed tree are no L-spaces.
* `GraphManifold.Gluing.HasSlope`: the slope of the meridian of a solid torus.
* `GraphManifold.IsSmallSeifert`: the spheres with three exceptional fibres.
* `GraphManifold.NoSmallLSpace`: those of given slopes are no L-spaces.
-/

open HeegaardFloer
open scoped OnePoint

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The spaces made of the pieces of the closed tree are no L-spaces. -/
def ClosedCode.NoLSpace (c : ClosedCode) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], c.Realises Y → ¬ IsLSpace Y

/-- A solid torus attached by the gluing has the meridian of slope `r`: the curve that winds
`B 0 0` times along the boundary circle and `B 1 0` times along the fibre bounds in it. -/
def Gluing.HasSlope (B : Gluing) (r : ℚ) : Prop :=
  B.1 0 0 * r = -B.1 1 0

/-- The space `Y` is made of a pair of pants times the circle and three solid tori whose meridians
have the slopes `t`. -/
def IsSmallSeifert (t : Fin 3 → ℚ) (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ C A B : Gluing, C.HasSlope (t 0) ∧ A.HasSlope (t 1) ∧ B.HasSlope (t 2) ∧
    (⟨.node A .solid B .solid, C, .solid⟩ : ClosedCode).Realises Y

/-- The spheres with three exceptional fibres of the slopes `t` are no L-spaces. -/
def NoSmallLSpace (t : Fin 3 → ℚ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y], IsSmallSeifert t Y → ¬ IsLSpace Y

end FurtherProofs.GraphManifold
