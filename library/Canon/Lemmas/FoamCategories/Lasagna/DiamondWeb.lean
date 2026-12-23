/-
Webs along the sides of a square standing on a corner.
-/
import Canon.LinkPoly.FoamEvaluation.Web

/-!
# The diamond

The circle of a birth is drawn as the square with the corners `(±1, 0)` and `(0, ±1)`.

## Main definitions

* `FoamCat.diamondCorner`: the corners.
* `FoamCat.IsDiamondWeb`: a web along the sides, anticlockwise.
-/

open GlFoam

namespace FoamCat

/-- The corners of the diamond, anticlockwise from `(1, 0)`. -/
def diamondCorner : Fin 4 → ℝ × ℝ :=
  ![(1, 0), (0, 1), (-1, 0), (0, -1)]

/-- A web along the four sides of the diamond, anticlockwise, of thickness one. -/
def IsDiamondWeb (Γ : PlaneWeb) : Prop :=
  (∀ e, Γ.thickness e = 1 ∧ ∃ j, Γ.tail e = diamondCorner j ∧ Γ.head e = diamondCorner (j + 1)) ∧
    ∀ j, ∃ e, Γ.tail e = diamondCorner j ∧ Γ.head e = diamondCorner (j + 1)

end FoamCat
