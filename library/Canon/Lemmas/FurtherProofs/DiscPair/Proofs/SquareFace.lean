/-
Frames of the knot of Hayden and Sundberg in which the face of the two bands is a square, and the
strips of their saddles.
-/
import Canon.Knot.BallSurface.HaydenSundberg

/-!
# The square face of the two bands

The two bands of the knot `J` lie in one face of its diagram, which has four sides: the first band
joins two opposite sides, the second band the other two.  A frame shows this face as the square
`[12, 24] × [16, 28]` if its sides are the four strands and the knot is level over each of them.

A saddle runs along a strip, the part of its region that lies between the two arcs of the first
link there.

## Main definitions

* `FurtherProofs.DiscPair.openSquare`: the open square.
* `FurtherProofs.DiscPair.HasSquareFace`: the frames with this square.
* `FurtherProofs.DiscPair.IsSaddleAt`: a saddle with its region, its height and its curves.
* `FurtherProofs.DiscPair.stripShape`: the strip in the coordinates of the region.

This file contains helper definitions only.
-/

noncomputable section

open Set Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The square `(12, 24) × (16, 28)` of the plane. -/
def openSquare : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo 12 24 ∧ x 1 ∈ Ioo 16 28}

/-- The frame `F` shows the face of the two bands as the square `[12, 24] × [16, 28]`: no point of
the diagram lies inside, the upright sides are the strands that the first band joins, at height
one, and the level sides are the strands that the second band joins, at height zero. -/
structure HasSquareFace (F : Frame knotCode) : Prop where
  /-- The diagram does not enter the square. -/
  notMem : ∀ i t, F.diagram i t ∉ openSquare
  /-- The side on the right. -/
  right : F.strand (bandDarts 0 0) = {x | x 0 = 24 ∧ x 1 ∈ Icc 16 28}
  /-- The side on the left. -/
  left : F.strand (bandDarts 0 2) = {x | x 0 = 12 ∧ x 1 ∈ Icc 16 28}
  /-- The lower side. -/
  bottom : F.strand (bandDarts 1 0) = {x | x 1 = 16 ∧ x 0 ∈ Icc 12 24}
  /-- The upper side. -/
  top : F.strand (bandDarts 1 2) = {x | x 1 = 28 ∧ x 0 ∈ Icc 12 24}
  /-- The corners are crossings. -/
  corner : ∀ x : EuclideanSpace ℝ (Fin 2), (x 0 = 12 ∨ x 0 = 24) → (x 1 = 16 ∨ x 1 = 28) →
    x ∈ F.diagram.crossings
  /-- Near the square the diagram lies on the lines of its sides. -/
  near : ∀ i t, F.diagram i t 0 ∈ Ioo 11 25 → F.diagram i t 1 ∈ Ioo 15 29 →
    (F.diagram i t 0 = 12 ∨ F.diagram i t 0 = 24) ∨ F.diagram i t 1 = 16 ∨ F.diagram i t 1 = 28
  /-- The knot runs over the upright sides at height one. -/
  height_upright : ∀ i t, (F.diagram i t 0 = 12 ∨ F.diagram i t 0 = 24) →
    F.diagram i t 1 ∈ Ioo 16 28 → F.link i t 2 = 1
  /-- The knot runs over the level sides at height zero. -/
  height_level : ∀ i t, (F.diagram i t 1 = 16 ∨ F.diagram i t 1 = 28) →
    F.diagram i t 0 ∈ Ioo 12 24 → F.link i t 2 = 0

/-- The saddle `E` has the region `e '' [-1, 1]²`, the height `h` and, in the coordinates of the
region, the curves `p ^ 2 = γ q t`, which change their shape at the time `τ`. -/
def IsSaddleAt {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) (s : MovieStep X Y)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (h τ : ℝ) (γ : ℝ → ℝ → ℝ) :
    Prop :=
  0 < τ ∧ τ < 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder (e '' unitSquare) →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1) t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, γ q t < 1) ∧
    ((∀ t ∈ Icc (0 : ℝ) 1, (t < τ → IsThroughProfile fun q => γ q t) ∧
        (τ < t → IsCutProfile fun q => γ q t)) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, (t < τ → IsCutProfile fun q => γ q t) ∧
        (τ < t → IsThroughProfile fun q => γ q t)) ∧
    TracksStatic F G s

theorem isSaddleStep_iff {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} :
    IsSaddleStep F G E s ↔ ∃ e h τ γ, IsSaddleAt F G E s e h τ γ :=
  Iff.rfl

/-- The part of the square `[-1, 1]²` between the two arcs of the curve `p ^ 2 = g q`: its inner
part if the curve runs through the square, and its outer part if the curve is cut. -/
def stripShape (g : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ unitSquare | ((∀ q ∈ Icc (-1 : ℝ) 1, 0 < g q) ∧ z 0 ^ 2 ≤ g (z 1)) ∨
    ((∃ q ∈ Icc (-1 : ℝ) 1, g q ≤ 0) ∧ g (z 1) ≤ z 0 ^ 2)}

end FurtherProofs.DiscPair

end
