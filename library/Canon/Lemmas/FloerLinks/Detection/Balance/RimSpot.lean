/-
Lemmas only: straight pieces of rims and the two cubes that shift them.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Bump
import Canon.Lemmas.FloerLinks.Detection.Balance.Recolour

/-!
# Rim spots

On a straight piece of a rim the squares near it separate three regions of cubes round it, numbered
so that every square has the smaller number on its negative side: one region fills two quarters
round the rim, the two others one each.  The *rim shift* at a spot
(`FloerLinks.Detection.RimSpot`) gives two cubes in a single quarter of colour `0` or `2` the
colour `1` of the corner that sees both signs; the squares of the spot
(`FloerLinks.Detection.IsRimSpot`) are redrawn between the new colours.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The axis that is normal to neither of two planes. -/
def thirdPlane : Plane → Plane → Plane
  | .xy, .xz => .yz
  | .xy, _ => .xz
  | .xz, .xy => .yz
  | .xz, _ => .xy
  | .yz, .xy => .xz
  | .yz, _ => .xy

/-- A coordinate of a cube counted towards the given side. -/
def orientedCoord (b : Bool) (x : ℤ) : ℤ := if b then x else -1 - x

/-- The colours round a rim in the coordinates along it, away from the double quarter and away
from the other single one. -/
def rimColour (low mixed : Bool) (x : ℤ × ℤ × ℤ) : Fin 3 :=
  if x.2.1 < 0 then (if mixed then 1 else if low then 2 else 0)
  else if 0 ≤ x.2.2 then (if low then 0 else 2)
  else if mixed then (if low then 2 else 0) else 1

/-- A place and way to shift a rim: the first vertex of the straight piece, which runs in the
positive direction, the planes that part the moved cubes from the double quarter and from the
other single one, the sides of these planes on which the moved cubes lie, and the colours. -/
structure RimSpot where
  /-- The first vertex on the rim. -/
  start : Vertex
  /-- The plane towards the double quarter. -/
  doublePlane : Plane
  /-- The plane towards the other single quarter. -/
  singlePlane : Plane
  /-- The planes are different. -/
  ne : doublePlane ≠ singlePlane
  /-- The side of the moved cubes of the first plane. -/
  offDouble : Bool
  /-- The side of the moved cubes of the second plane. -/
  offSingle : Bool
  /-- The moved cubes have the colour `0` before. -/
  low : Bool
  /-- The double quarter is the corner that sees both signs. -/
  mixed : Bool
  /-- The colour that the upper sheet does not touch is `0`. -/
  bottomLow : Bool

namespace RimSpot

variable (F : RimSpot)

/-- The axis of the rim. -/
def axis : Plane := thirdPlane F.doublePlane F.singlePlane

/-- A cube in the coordinates of the spot. -/
def localCube (c : Vertex) : ℤ × ℤ × ℤ :=
  ((planeCoords F.axis (relativeTo F.start c)).1,
    orientedCoord F.offDouble (planeCoords F.doublePlane (relativeTo F.start c)).1,
    orientedCoord F.offSingle (planeCoords F.singlePlane (relativeTo F.start c)).1)

/-- A cube of the quarter in steps along the rim. -/
def cubeAt (i : ℤ) : Vertex :=
  ⟨F.start.x + i * F.axis.normal.x - (if F.offDouble then 0 else F.doublePlane.normal.x) -
      (if F.offSingle then 0 else F.singlePlane.normal.x),
    F.start.y + i * F.axis.normal.y - (if F.offDouble then 0 else F.doublePlane.normal.y) -
      (if F.offSingle then 0 else F.singlePlane.normal.y),
    F.start.z + i * F.axis.normal.z - (if F.offDouble then 0 else F.doublePlane.normal.z) -
      (if F.offSingle then 0 else F.singlePlane.normal.z)⟩

/-- The two moved cubes. -/
def cubes : Finset Vertex := {F.cubeAt 0, F.cubeAt 1}

/-- The colours before the move. -/
def colour (c : Vertex) : Fin 3 := rimColour F.low F.mixed (F.localCube c)

/-- The colours after the move. -/
def movedColour (c : Vertex) : Fin 3 := if c ∈ F.cubes then 1 else F.colour c

/-- The part of the upper sheet: the colour below the lower one. -/
def upperPart : Fin 3 := if F.bottomLow then 0 else 2

/-- The levels of the parts: `m'` for the upper sheet, `m` for the lower one. -/
def partLevel (m m' : ℕ) (P : Fin 3) : ℕ := if P = F.upperPart then m' else m

end RimSpot

/-- The squares meeting the moved cubes of the spot are those of a straight piece of rim, the
lower sheet of level `m` and the upper one of level `m'`. -/
def IsRimSpot (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ) (F : RimSpot) (m m' : ℕ) :
    Prop :=
  IsStackNear X τ lev (F.partLevel m m') F.colour (cubeVertices F.cubes)

/-- The cubes of a spot in its coordinates. -/
theorem RimSpot.mem_cubes {F : RimSpot} {c : Vertex} :
    c ∈ F.cubes ↔ ((F.localCube c).1 = 0 ∨ (F.localCube c).1 = 1) ∧
      (F.localCube c).2.1 = 0 ∧ (F.localCube c).2.2 = 0 := by
  obtain ⟨⟨x, y, z⟩, p, q, hpq, up, out, _, _, _⟩ := F
  obtain ⟨a, b, d⟩ := c
  cases p <;> cases q <;> first
    | exact absurd rfl hpq
    | (cases up <;> cases out <;>
        simp [RimSpot.cubes, RimSpot.cubeAt, RimSpot.localCube, RimSpot.axis, thirdPlane,
          orientedCoord, planeCoords, relativeTo, Plane.normal, Vertex.ext_iff] <;>
        omega)

/-- The redrawn spot separates the new colours. -/
theorem IsRimSpot.recolour {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {F : RimSpot}
    {m m' : ℕ} (h : IsRimSpot X τ lev F m m') :
    IsStackNear (recolouredSquares X F.movedColour (cubeVertices F.cubes))
      (recolouredSign τ F.movedColour (cubeVertices F.cubes))
      (recolouredLevel lev (F.partLevel m m') F.movedColour (cubeVertices F.cubes))
      (F.partLevel m m') F.movedColour (cubeVertices F.cubes) := by
  refine IsStackNear.recolour h fun d hd => ?_
  have hK : d ∈ F.cubes := by_contra fun hn => hd (if_neg hn)
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.singleton_subset_iff.2 hK)

end FloerLinks.Detection
