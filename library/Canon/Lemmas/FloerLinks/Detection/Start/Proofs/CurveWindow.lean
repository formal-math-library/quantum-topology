/-
Lemmas only: windows at the zeros of a function on an interface.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedInterface

/-!
# Windows at the zeros on an interface

The interface of a set of cubes of mesh `1 / N` is made of the points in a cube of the set and in
a cube outside it.  A window at a zero on it of a function that cuts it is a ball in which the
cubes outside are a half space, a quadrant or three quadrants in two axes and the function grows
or falls along the third.  There the rounded share of the outside depends on the two coordinates
alone, and the zeros advance in one direction in the plane of the two axes.

## Main definitions

* `FloerLinks.Lattice.interfaceSet`
* `FloerLinks.Lattice.CornerShape`
* `FloerLinks.Lattice.CurveWindow`, `FloerLinks.Lattice.CurveWindow.direction`
-/

noncomputable section

open Grid.Cubical
open FloerLinks.Detection (outerFaces)

namespace FloerLinks.Lattice

/-- The points in a cube of the set and in a cube outside it, for mesh `1 / N`. -/
def interfaceSet (N : ℕ) (P : Finset Vertex) : Set Space :=
  {y | (∃ c ∈ P, latticeCoords N y ∈ closedCube c) ∧ ∃ c ∉ P, latticeCoords N y ∈ closedCube c}

/-- The section across an edge of one side of an interface: a half plane, a quadrant or three
quadrants. -/
inductive CornerShape
  /-- The half plane on one side of the second axis. -/
  | straight
  /-- A quadrant. -/
  | convex
  /-- Three quadrants. -/
  | concave
  deriving DecidableEq

namespace CornerShape

/-- Whether the quadrant is in the side, told from its being on the chosen side of either axis. -/
def contains : CornerShape → Bool → Bool → Bool
  | straight, a, _ => a
  | convex, a, b => a && b
  | concave, a, b => a || b

/-- The share of the side from the shares on the two axes. -/
def share : CornerShape → ℝ → ℝ → ℝ
  | straight, A, _ => A
  | convex, A, B => A * B
  | concave, A, B => A + B - A * B

/-- The boundary of the side, in coordinates that grow towards it. -/
def OnEdge : CornerShape → ℝ → ℝ → Prop
  | straight, p, _ => p = 0
  | convex, p, q => (p = 0 ∧ 0 ≤ q) ∨ (q = 0 ∧ 0 ≤ p)
  | concave, p, q => (p = 0 ∧ q ≤ 0) ∨ (q = 0 ∧ p ≤ 0)

end CornerShape

/-- The orientation of three axes in space. -/
def axisTurn (a b : Plane) : ℝ := if axisIndex b = axisIndex a + 1 then 1 else -1

/-- A window of radius `ρ` at a zero `z` of `g` on the interface: across the axis along which `g`
changes at rate `m` at least, the cubes outside form a corner at a vertex. -/
structure CurveWindow (N : ℕ) (P : Finset Vertex) (g : Space → ℝ) (z : Space) (ρ m : ℝ) where
  /-- The vertex of the corner. -/
  corner : Vertex
  /-- The first axis across the corner. -/
  axisA : Plane
  /-- The second axis across the corner. -/
  axisB : Plane
  /-- The axis along which the function changes. -/
  axisR : Plane
  /-- The axes are different. -/
  ne_ab : axisA ≠ axisB
  /-- The axes are different. -/
  ne_ar : axisA ≠ axisR
  /-- The axes are different. -/
  ne_br : axisB ≠ axisR
  /-- The side of the outside on the first axis. -/
  sideA : Bool
  /-- The side of the outside on the second axis. -/
  sideB : Bool
  /-- The shape of the outside. -/
  shape : CornerShape
  /-- Whether the function grows. -/
  rising : Bool
  /-- The middle is on the interface. -/
  onEdge : shape.OnEdge
    (sideSgn sideA * (pointCoord axisA (latticeCoords N z) - normalCoord axisA corner))
    (sideSgn sideB * (pointCoord axisB (latticeCoords N z) - normalCoord axisB corner))
  /-- The function changes along the third axis. -/
  slope : ∀ y, dist y z ≤ ρ →
    m ≤ sideSgn rising * fderiv ℝ g y (EuclideanSpace.single (axisIndex axisR) 1)
  /-- The cubes outside form the corner. -/
  outside : ∀ y c, dist y z ≤ ρ → latticeCoords N y ∈ closedCube c →
    (c ∉ P ↔ shape.contains
      (decide (normalCoord axisA corner ≤ normalCoord axisA c) == sideA)
      (decide (normalCoord axisB corner ≤ normalCoord axisB c) == sideB) = true)
  /-- The rounded share of the outside is that of the corner. -/
  overlap : ∀ κ, 0 < κ → κ ≤ 1 → κ ≤ N * ρ → ∀ y, dist y z ≤ ρ →
    overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N y) =
      let s := shape.share
        (sideWeight sideA ((pointCoord axisA (latticeCoords N y) - normalCoord axisA corner) / κ))
        (sideWeight sideB ((pointCoord axisB (latticeCoords N y) - normalCoord axisB corner) / κ))
      s * cutoff s

/-- The direction in which the zeros advance in a window. -/
def CurveWindow.direction {N : ℕ} {P : Finset Vertex} {g : Space → ℝ} {z : Space} {ρ m : ℝ}
    (w : CurveWindow N P g z ρ m) : Space :=
  (sideSgn w.rising * axisTurn w.axisA w.axisB / 2) •
    ((if w.shape = .straight then 0 else sideSgn w.sideB) •
        EuclideanSpace.single (axisIndex w.axisA) (1 : ℝ) -
      sideSgn w.sideA • EuclideanSpace.single (axisIndex w.axisB) (1 : ℝ))

end FloerLinks.Lattice

end
