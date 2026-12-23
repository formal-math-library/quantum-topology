/-
Steps between webs across a convex polygon: the data.
-/
import Canon.LinkPoly.FoamEvaluation.MembraneData

/-!
# Polygon steps: the data

Two webs differ by a flow `m` round a convex polygon.  Walls over the first up to the middle of the
slab, walls over the second from there on, and in the middle plane a membrane of thickness `m`
that fills the polygon give a foam from the one to the other.  A side of the polygon may be
reversed by the step, and the polygon may have straight angles.

* `GlFoam.IsConvexFan`: the points are in weakly convex position about the centre.
* `GlFoam.IsPolygonStep`: the two webs differ by such a flow.
* `GlFoam.IsFlowStep`: the same for a cycle without repetition and any point off its lines; this
  is all that the laws away from its corners need.
* `GlFoam.polygonVertex`, `GlFoam.polygonLabel`: the triangulation and its thicknesses.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n]

/-- Seen from `C` the points `P` turn in the sense of `σ`, and all of them lie weakly on that
side of every side: they are the corners of a convex polygon, straight angles allowed. -/
structure IsConvexFan (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) (σ : ℝ) : Prop where
  /-- The fan about the centre turns in one sense. -/
  turn : ∀ j, 0 < σ * det2 (P j - C) (P (j + 1) - C)
  /-- Every point is weakly on the inner side of every side. -/
  side : ∀ j k, 0 ≤ σ * det2 (P (j + 1) - P j) (P k - P j)
  /-- The points differ. -/
  injective : Function.Injective P

open Classical in
/-- The webs `Γ` and `Γ'` differ by the flow `m` round the convex polygon `P`: `Γ'` carries `m`
more along each side in the cyclic direction of `P`.  Segments of the two webs coincide up to
direction or meet at most in common ends, they meet the polygon only in sides and corners, and at
most three leave any point. -/
structure IsPolygonStep (Γ Γ' : PlaneWeb) (m : ℕ) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) : Prop where
  /-- The membrane is not empty. -/
  pos : 0 < m
  /-- The polygon is convex. -/
  convex : ∃ σ, IsConvexFan P C σ
  /-- The flows differ by `m` round the polygon. -/
  step : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) *
    (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
      (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card)
  /-- Segments of the two webs coincide up to direction or meet at most in common ends. -/
  meet : ∀ x y, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) =
        {unionTail Γ Γ' y, unionHead Γ Γ' y} ∨
    segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ∩
        segment ℝ (unionTail Γ Γ' y) (unionHead Γ Γ' y) ⊆
      ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) ∩
        {unionTail Γ Γ' y, unionHead Γ Γ' y}
  /-- A segment is a side of the polygon or meets it at most in corners that are its ends. -/
  polygon : ∀ x,
    (∃ j, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) = {P j, P (j + 1)}) ∨
      convexHull ℝ (Set.range P) ∩ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
        Set.range P ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x}
  /-- At most three segments leave a point. -/
  valence : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3

open Classical in
/-- The webs `Γ` and `Γ'` differ by the flow `m` round the cycle `P` of three or more different
points, and `C` is a point off the lines of its sides at which no segment ends.  Segments of the
two webs coincide up to direction or meet at most in common ends, and at most three leave any
point.  The cycle need not be convex and segments may run inside it. -/
structure IsFlowStep (Γ Γ' : PlaneWeb) (m : ℕ) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) : Prop where
  /-- The membrane is not empty. -/
  pos : 0 < m
  /-- The cycle has three points at least. -/
  three_le : 3 ≤ n
  /-- The points of the cycle differ. -/
  injective : Function.Injective P
  /-- The centre is off the lines of the sides. -/
  centre_side : ∀ j, det2 (P (j + 1) - P j) (C - P j) ≠ 0
  /-- No segment ends at the centre. -/
  centre_ne_end : ∀ x, C ≠ unionTail Γ Γ' x ∧ C ≠ unionHead Γ Γ' x
  /-- The flows differ by `m` round the cycle. -/
  step : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) *
    (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
      (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card)
  /-- Segments of the two webs coincide up to direction or meet at most in common ends. -/
  meet : ∀ x y, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) =
        {unionTail Γ Γ' y, unionHead Γ Γ' y} ∨
    segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ∩
        segment ℝ (unionTail Γ Γ' y) (unionHead Γ Γ' y) ⊆
      ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) ∩
        {unionTail Γ Γ' y, unionHead Γ Γ' y}
  /-- At most three segments leave a point. -/
  valence : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
    (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3

/-- The number of triangles: four over each segment of either web and one on each side of the
polygon. -/
abbrev polygonSize (Γ Γ' : PlaneWeb) (n : ℕ) : ℕ := Γ.numEdges * 4 + (Γ'.numEdges * 4 + n)

/-- The triangles: the fans of the lower walls, those of the upper walls, and the fan of the
membrane about the centre `C`. -/
noncomputable def polygonVertex (Γ Γ' : PlaneWeb) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ) :
    Fin (polygonSize Γ Γ' n) → Fin 3 → (ℝ × ℝ) × ℝ :=
  Fin.append
    (fun i => collarFan (Γ.head (finProdFinEquiv.symm i).1) (Γ.tail (finProdFinEquiv.symm i).1)
      0 (1 / 2) (finProdFinEquiv.symm i).2)
    (Fin.append
      (fun i => collarFan (Γ'.tail (finProdFinEquiv.symm i).1)
        (Γ'.head (finProdFinEquiv.symm i).1) 1 (1 / 2) (finProdFinEquiv.symm i).2)
      fun j => ![(P j, 1 / 2), (P (j + 1), 1 / 2), (C, 1 / 2)])

/-- The thicknesses of the triangles. -/
def polygonLabel (Γ Γ' : PlaneWeb) (n m : ℕ) : Fin (polygonSize Γ Γ' n) → ℕ :=
  Fin.append (fun i => Γ.thickness (finProdFinEquiv.symm i).1)
    (Fin.append (fun i => Γ'.thickness (finProdFinEquiv.symm i).1) fun _ => m)

end GlFoam
