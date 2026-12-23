/-
The changes of the pictures of a crossing over the symmetric matrices.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Basic

/-!
# The changes of a crossing over the symmetric matrices

A crossing has three pictures in the unit ball.  The surface of the change from one picture to the
next one consists of the places and times at which a symmetric matrix, up to multiples of the
identity, has rank one.  The place is the part of the matrix off the diagonal.  The direction of the
diagonal depends on the time only, and it turns by a third of the circle.  The size of the diagonal
decreases with the distance from the centre of the ball.

## Main definitions

* `FurtherProofs.SkeinTriangle.turnAxis`: the direction of the diagonal.
* `FurtherProofs.SkeinTriangle.saddleMap`: the matrix.
* `FurtherProofs.SkeinTriangle.IsSaddleRadius h`: the size `h` of the diagonal is right.
-/

open InstantonFloer.CubeExample
open FurtherProofs.InstantonKnot.Circuit (root)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The direction of the diagonal at the time `t` of the change from the picture `j` to `j - 1`. -/
def turnAxis (j : ZMod 3) (t : ℝ) : ℂ :=
  root (j + 1 : ZMod 3) * (root 1 + saddleTime t * (1 - root 2)) / 2

/-- The matrix of a time and a place during the change from the picture `j` to `j - 1`. -/
def saddleMap (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (j : ZMod 3)
    (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (h x * turnAxis j x.1, √3 • x.2)

/-- With the size `h` of the diagonals, the surfaces of the changes consist of the places and times
where the matrix has rank one. -/
structure IsSaddleRadius (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  pos (t : ℝ) {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ ^ 2 < 7 / 8 → 0 < h (t, q)
  eq_zero (t : ℝ) {q : EuclideanSpace ℝ (Fin 3)} : 7 / 8 ≤ ‖q‖ ^ 2 → h (t, q) = 0
  antitone (t : ℝ) {q q' : EuclideanSpace ℝ (Fin 3)} : ‖q‖ ≤ ‖q'‖ → h (t, q') ≤ h (t, q)
  eq_of_rest {t : ℝ} (q : EuclideanSpace ℝ (Fin 3)) : t ≤ 1 / 8 ∨ 7 / 8 ≤ t → h (t, q) = h (0, q)
  turnEquation_eq_zero_iff (j : ZMod 3) (x : ℝ × EuclideanSpace ℝ (Fin 3)) :
    turnEquation j x = 0 ↔ saddleMap h j x ∈ cone

end FurtherProofs.SkeinTriangle
