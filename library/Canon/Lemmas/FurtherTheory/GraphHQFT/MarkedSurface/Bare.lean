/-
Marked surfaces without their marked points.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface

/-!
# Marked surfaces without their marked points

## Main definitions

* `FurtherTheory.GraphHQFT.MarkedSurface.bare`: a surface without its marked points.
-/

open HQFT

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A surface without its marked points and its map to `X`, as a surface over a point. -/
def MarkedSurface.bare {X : Type*} [TopologicalSpace X] {x : X} (M : MarkedSurface X x) :
    XManifold.{0} PUnit.{1} PUnit.unit 2 where
  toPointedClosedManifold := M.toPointedClosedManifold
  charMap := .const _ PUnit.unit
  charMap_basepoint _ _ := rfl

end FurtherTheory.GraphHQFT

end
