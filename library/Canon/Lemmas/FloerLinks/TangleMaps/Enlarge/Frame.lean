/-
Foams with collars and walls outside a disc, and standard walls.
-/
import Canon.Lemmas.FloerLinks.OneLine.Twins
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces

/-!
# Standard walls outside a disc

A foam that is walls outside a disc can have its walls triangulated in a standard way: over a
segment that leaves the disc the two collars and, between them, the fan at the middle of the
rectangle, whose rim is cut over an end in the disc at the heights of the piece.

## Main definitions

* `FloerLinks.TangleMaps.WallFrame`: a foam with walls outside and collars of given heights.
* `FloerLinks.TangleMaps.rimSteps`: the steps of the upright line over an end.
* `FloerLinks.TangleMaps.layerSides`: the steps of the rim of a rectangle.
* `FloerLinks.TangleMaps.wallPieces`: the standard walls over a segment.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb}

/-- The foam has only walls outside the strictly convex set, over webs that are one there, and
collars of heights `ε` below and `ε'` above with room between them. -/
structure WallFrame (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (ε ε' : ℝ) : Prop where
  /-- The set is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The foam has walls outside. -/
  walls : OneLine.HasWalls U W
  /-- The lower web is clear on the rim. -/
  rim : OneLine.IsArcEnd U Γ
  /-- The upper web is clear on the rim. -/
  rimTop : OneLine.IsArcEnd U Γ'
  /-- The webs have the same segments outside. -/
  outer : outerSegments U Γ = outerSegments U Γ'
  /-- The lower collar has positive height. -/
  pos : 0 < ε
  /-- The upper collar has positive height. -/
  posTop : 0 < ε'
  /-- The collars leave room between them. -/
  room : ε < 1 - ε'
  /-- The lower collar. -/
  lower : W.toFoam.HasLowerCollar Γ ε
  /-- The upper collar. -/
  upper : W.toFoam.HasUpperCollar Γ' ε'

variable (P : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)) (ε ε' : ℝ)

/-- The upright edges of the pieces over the point between the two levels. -/
def pieceSteps (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | ε ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1 - ε' ∧
    ∃ q ∈ P, (p, z.1) ∈ range q.1 ∧ (p, z.2) ∈ range q.1}

/-- The steps of the upright line over a point: those of the pieces, or one if they have none. -/
def rimSteps (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  pieceSteps P ε ε' p ∪ {z | z = (ε, 1 - ε') ∧ pieceSteps P ε ε' p = ∅}

/-- The four levels: the two planes and the two collars between them. -/
def wallLevel : Fin 4 → ℝ := ![0, ε, 1 - ε', 1]

/-- The steps of the upright line over a point in one of the three layers. -/
def layerSteps (p : ℝ × ℝ) : Fin 3 → Set (ℝ × ℝ) :=
  ![{(0, ε)}, rimSteps P ε ε' p, {(1 - ε', 1)}]

/-- The steps of the rim of the rectangle over the segment from `a` to `b` between two heights,
directed as those of the collar fans, with given steps upright over the two ends. -/
def layerSides (a b : ℝ × ℝ) (lo hi : ℝ) (Sa Sb : Set (ℝ × ℝ)) :
    Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :=
  {((b, lo), (a, lo)), ((a, hi), (b, hi))} ∪ (fun z => ((a, z.1), (a, z.2))) '' Sa ∪
    (fun z => ((b, z.2), (b, z.1))) '' Sb

/-- The centre of the rectangle. -/
def layerCentre (a b : ℝ × ℝ) (lo hi : ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 2 : ℝ) • (a + b), (lo + hi) / 2)

/-- The steps of the rims in the three layers over the segment from `a` to `b`. -/
def wallSides (a b : ℝ × ℝ) (l : Fin 3) : Set (((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :=
  layerSides a b (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ) (layerSteps P ε ε' a l)
    (layerSteps P ε ε' b l)

/-- The triangle of a step of a rim with the centre of its rectangle. -/
def wallTriangle (a b : ℝ × ℝ) (l : Fin 3) (s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) :
    Fin 3 → (ℝ × ℝ) × ℝ :=
  ![s.1, s.2, layerCentre a b (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ)]

/-- The triangles over the segment from `a` to `b`: the fans of the three rectangles. -/
def wallTriangles (a b : ℝ × ℝ) : Set (Fin 3 → (ℝ × ℝ) × ℝ) :=
  ⋃ l, wallTriangle ε ε' a b l '' wallSides P ε ε' a b l

/-- The standard walls over a directed segment with a thickness, in all cyclic numberings. -/
def wallPieces (s : (ℝ × ℝ) × (ℝ × ℝ) × ℕ) : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) :=
  {x | x.2 = s.2.2 ∧ ∃ v ∈ wallTriangles P ε ε' s.1 s.2.1, ∃ r, x.1 = fun k => v (k + r)}

end FloerLinks.TangleMaps

end
