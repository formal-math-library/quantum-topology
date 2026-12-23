/-
The picture of the diagonal piece on the torus: its curves, crossings and charts.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Profiles
import Canon.Lemmas.FloerTheory.DiagonalPiece.CellFaces
import Canon.Lemmas.FloerTheory.DiagonalPiece.Code
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Tactic.Ring

/-!
# The picture of the diagonal piece

The diagonal piece is drawn on the plane modulo the lattice.  Its rows are the two axes and its
columns the loops, the images of the axes under a shear along the second axis followed by one along
the first.  Scaling the two shears down to zero is an isotopy that takes the loops back to the
axes.  The eight crossings of rows and columns, the crossing of the loops and that of the axes get
charts that are affine, after the shears at the crossing of the loops, and turn clockwise.

## Main definitions

* `FloerTheory.BorderedUniqueness.shears`: the isotopy.
* `FloerTheory.BorderedUniqueness.curveCoord`, `FloerTheory.BorderedUniqueness.curveLine`: coordinates
  in which a curve of the picture is straight, and the curve.
* `FloerTheory.BorderedUniqueness.PicturePoint`, `FloerTheory.BorderedUniqueness.pointEdge`: the ten
  points and where the arcs at them lead.
* `FloerTheory.BorderedUniqueness.chartMap`: their charts.
-/

open Set BorderedFloer BorderedFloer.CurvePairing FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Two points of the plane differ by a translation of the lattice. -/
def IsTranslate (x y : ℝ × ℝ) : Prop :=
  ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))

/-- The shear along the first axis by a continuous function of the second coordinate. -/
def shearFst (u : ℝ → ℝ) (hu : Continuous u) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun x := (x.1 + u x.2, x.2)
  invFun x := (x.1 - u x.2, x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  continuous_toFun := (continuous_fst.add (hu.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hu.comp continuous_snd)).prodMk continuous_snd

/-- The shear along the second axis by a continuous function of the first coordinate. -/
def shearSnd (u : ℝ → ℝ) (hu : Continuous u) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  ((Homeomorph.prodComm ℝ ℝ).trans (shearFst u hu)).trans (Homeomorph.prodComm ℝ ℝ)

/-- The isotopy: at `r = 1` it is the identity, at `r = 0` it takes the axes to the loops. -/
def shears (r : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (shearSnd (fun t => (1 - r) * upright t) (continuous_const.mul continuous_upright)).trans
    (shearFst (fun y => (1 - r) * sideways y) (continuous_const.mul continuous_sideways))

/-- Coordinates along the curve `κ`: the loops are `0` and `1`, the axes `2` and `3`. -/
def curveCoord (κ : Fin 4) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  ![(Homeomorph.prodComm ℝ ℝ).trans (shearFst sideways continuous_sideways), shears 0,
    Homeomorph.prodComm ℝ ℝ, Homeomorph.refl (ℝ × ℝ)] κ

/-- The curve `κ` with all its translates. -/
def curveLine (κ : Fin 4) : Set (ℝ × ℝ) :=
  {x | ∃ n : ℤ, ((curveCoord κ).symm x).2 = n}

/-- All curves of the picture. -/
def pictureCurves : Set (ℝ × ℝ) :=
  ⋃ κ, curveLine κ

/-- The eight crossings, the crossing of the loops (`Sum.inr 0`) and that of the axes. -/
abbrev PicturePoint : Type := Path ⊕ Fin 2

/-- The curve of the even ends (`false`) or of the odd ends (`true`) at a point. -/
def curveOf (P : PicturePoint) (b : Bool) : Fin 4 :=
  Sum.elim
    (fun q => if b then (loopOfSide q.1.1).natAdd 2 else (loopOfSide q.1.2).castAdd 2)
    (fun o => if o = 0 then (if b then 1 else 0) else if b then 3 else 2) P

/-- The parameter of a point on its two curves. -/
def pointParam (P : PicturePoint) (b : Bool) : ℚ :=
  let v : ℚ × ℚ := Sum.elim
    (fun q => ![(27 / 50, 27 / 50), (27 / 280, 25 / 56), (1 / 40, 61 / 100), (0, 7 / 20),
      (71 / 80, 9 / 20), (133 / 200, 133 / 200), (337 / 350, 219 / 700),
      (2049 / 2060, 13721 / 20600)] (pathIndex q))
    (fun o => if o = 0 then (61 / 100, 0) else (0, 0)) P
  if b then v.2 else v.1

/-- The end at a point that runs forwards along the curve of its parity. -/
def forwardEnd (P : PicturePoint) (b : Bool) : ZMod 4 :=
  let v : ZMod 4 × ZMod 4 := Sum.elim
    (fun q => ![(0, 1), (2, 3), (2, 1), (2, 3), (0, 3), (2, 1), (0, 3), (0, 1)] (pathIndex q))
    (fun _ => (2, 3)) P
  if b then v.2 else v.1

/-- Where the arc from an end at a point leads. -/
def pointEdge : PicturePoint → ZMod 4 → PicturePoint × ZMod 4
  | Sum.inl q, j => Sum.elim (fun t => (Sum.inl t.1, t.2))
      (Sum.elim (fun i => (Sum.inr 0, i)) fun i => (Sum.inr 1, i)) (pathEdge q j)
  | Sum.inr o, j =>
    if o = 0 then (Sum.inl (topTarget j).1, (topTarget j).2)
    else (Sum.inl (sideTarget j).1, (sideTarget j).2)

/-- The cell of a corner at a point. -/
def pointCell : PicturePoint → ZMod 4 → Fin 4 × Fin 4
  | Sum.inl q, j => cornerCell q j
  | Sum.inr o, j =>
    if o = 0 then cornerCell (topCorner j).1 (topCorner j).2
    else cornerCell (sideCorner j).1 (sideCorner j).2

/-- The vectors in the directions of the ends `0` and `1` at a point. -/
def pointVector (P : PicturePoint) (b : Bool) : ℝ × ℝ :=
  let v : (ℝ × ℝ) × (ℝ × ℝ) := Sum.elim
    (fun q => ![((-5 / 4, 1), (0, 1)), ((-1, -42 / 5), (-1, 0)), ((-1, 0), (0, 1)),
      ((0, -1), (-1, 0)), ((1, 0), (0, -1)), ((-5, -1), (0, 1)), ((1, -21 / 2), (-1, 0)),
      ((-103 / 2, -21 / 2), (0, 1))] (pathIndex q))
    (fun _ => ((0, -1), (-1, 0))) P
  if b then v.2 else v.1

/-- The size of the chart at a point. -/
def pointScale (P : PicturePoint) : ℝ :=
  if P = Sum.inr 1 then 1 / 4 else 1 / 100000

/-- The chart at a point: a point of the disc to the plane, affine, at the crossing of the loops
followed by the shears. -/
def chartMap (P : PicturePoint) (z : ℂ) : ℝ × ℝ :=
  let w := pointScale P • (z.re • pointVector P false + z.im • pointVector P true)
  if P = Sum.inr 0 then shears 0 w
  else curveCoord (curveOf P true) (pointParam P true, 0) + w

end FloerTheory.BorderedUniqueness
