/-
The surfaces in space of foams between all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Basic
import Canon.Lemmas.FoamCategories.Sl2.Webs.Composites

/-!
# Drawn foams

A web that is read level by level is drawn on the bricks of the plane, the last level being repeated
as often as one likes. Then its elementary foams are surfaces between closed webs that show it: a
membrane changes the height of one brick. To repeat a level, or no longer to do so, the rows below
it are moved down or up, one brick after the other.

* `FoamCat.Sl2.AllWebs.height`: the heights of a web.
* `FoamCat.Sl2.AllWebs.rowsDown`, `FoamCat.Sl2.AllWebs.rowsUp`: rows that are moved.
* `FoamCat.Sl2.AllWebs.draw`: the surfaces of combinations of foams.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open FreeAlgebra (ι)

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-- The heights of the web with the rows `u` above the level `h`. Its uppermost level is at the
bricks `(i, 0)`, the next one at the bricks `(i, 1)`; the first and the last one are repeated. -/
def height (h : Level) (u : List Row) (p : ℤ × ℤ) : ℤ := h p.1 + (u.drop p.2.toNat).sum p.1

/-- The row `r` moves down past the repeated level at the bricks `(i, j)`, from the right to the
left. -/
def rowDown (r : Row) (j : ℤ) : List Move :=
  (r.support.sort (· ≥ ·)).map fun i => .membrane (i, j) (r i)

/-- The row `r` moves up past the repeated level at the bricks `(i, j)`, from the left to the
right. -/
def rowUp (r : Row) (j : ℤ) : List Move :=
  (r.support.sort (· ≤ ·)).map fun i => .membrane (i, j) (-r i)

/-- The rows `v`, the first of which ends at the bricks `(i, j)`, move down, the last one first. -/
def rowsDown : List Row → ℤ → List Move
  | [], _ => []
  | r :: v, j => rowsDown v (j + 1) ++ rowDown r j

/-- The rows `v` move up, the first one first. -/
def rowsUp : List Row → ℤ → List Move
  | [], _ => []
  | r :: v, j => rowUp r j ++ rowsUp v (j + 1)

/-- The surface of an elementary foam under which there are the rows `v`, and whose uppermost level
is at the bricks `(i, j)`. -/
def Piece.draw {s t : List Row} : Piece s t → ℤ → List Row → FreeAlgebra (SymPoly 2 ℤ) Move
  | .sphere, _, _ => algebraMap _ _ sphereValue
  | .dot i, j, _ => -ι _ (.dot ((i, j), 1))
  | .rowDot _ i t, j, _ => -ι _ (.dot (if t then ((i + 1, j), 2) else ((i, j + 1), 0)))
  | .stretch, j, v => ((rowsDown v (j + 1)).map (ι _)).prod
  | .shrink, j, v => ((rowsUp v (j + 1)).map (ι _)).prod
  | .membrane _ _ i c, j, _ => ι _ (.membrane (i, j + 1) c)

/-- **The surfaces of combinations of foams**, as combinations of membranes and dots. -/
def draw : Cell →ₐ[ℤ] FreeAlgebra (SymPoly 2 ℤ) Move :=
  FreeAlgebra.lift ℤ fun l => l.2.1.1.2.2.2.draw l.1.length l.2.2

end FoamCat.Sl2.AllWebs
