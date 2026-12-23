/-
Surfaces with the coordinates of a strip, and straight lines across them.
-/
import Canon.Lemmas.Skein.SLnTriangle.WebPush
import Canon.QuantumTrace.SLn.TriangleMap
import Canon.Surface.EdgeGluing

/-!
# Strips and straight lines across them

The bigon is the strip `[0, 1] × ℝ`, and an ideal triangle is the strip without one point of its
right edge.  This file fixes what is used of such coordinates, the oriented framed points of the
straight lines across a strip at given heights, and the webs that consist of straight lines near
the two edges.

## Main definitions

* `FurtherTheory.CornerGeneration.IsStrip M X Y P`: the functions `X`, `Y` identify the surface
  with the strip without the points `(1, y)`, `y ∈ M`, and `P` is the inverse.
* `FurtherTheory.CornerGeneration.lineFrames X Y A`: the oriented framed points of the lines `A`.
* `FurtherTheory.CornerGeneration.IsCollared`: webs which are straight near the edges.
* `FurtherTheory.CornerGeneration.IsTriangleCut`: a triangle cut into a bigon and itself.
* `FurtherTheory.CornerGeneration.cornerArcs`: the classes of the simple arcs at the corners.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-- The strip `[0, 1] × ℝ` without the points `(1, y)` for `y ∈ M`. -/
def stripRegion (M : Set ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1 = 1 → q.2 ∉ M)}

/-- A straight line across the strip in the thickened surface. -/
structure Line where
  /-- The second coordinate in the strip. -/
  pos : ℝ
  /-- The height. -/
  height : ℝ
  /-- The direction: from the left to the right edge or back. -/
  rightward : Bool

/-- The sign of the direction of a line. -/
def Line.sign (a : Line) : ℝ :=
  bif a.rightward then 1 else -1

/-- The oriented framed points of the lines `A` in space, with upward vertical framing. -/
def spaceLines (A : Set Line) : Set (TangentPair 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
  {x | ∃ a ∈ A, ∃ s r b c : ℝ, 0 < r ∧ 0 < b ∧
    x = ⟨(s, a.pos, a.height), ((a.sign * r, 0, 0) : ℝ × ℝ × ℝ), ((c, 0, b) : ℝ × ℝ × ℝ)⟩}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The coordinates of a point of the thickened surface. -/
def coord (X Y : S → ℝ) (p : S × ℝ) : ℝ × ℝ × ℝ :=
  (X p.1, Y p.1, p.2)

/-- The oriented framed points of the lines `A` across the surface. -/
def lineFrames (X Y : S → ℝ) (A : Set Line) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  tangentPairMap (coord X Y) ⁻¹' spaceLines A

/-- The functions `X` and `Y` identify the surface with the strip `[0, 1] × ℝ` without the points
`(1, y)`, `y ∈ M`, and `P` is the inverse. -/
structure IsStrip (M : Set ℝ) (X Y : S → ℝ) (P : ℝ × ℝ → S) : Prop where
  contMDiff_fst : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ X
  contMDiff_snd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Y
  contMDiffOn_point : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ P (stripRegion M)
  mem_region : ∀ z, (X z, Y z) ∈ stripRegion M
  point_coord : ∀ z, P (X z, Y z) = z
  fst_point : ∀ q ∈ stripRegion M, X (P q) = q.1
  snd_point : ∀ q ∈ stripRegion M, Y (P q) = q.2
  boundary_iff : ∀ z, z ∈ (𝓡∂ 2).boundary S ↔ X z = 0 ∨ X z = 1

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Within `δ` of the left edge the web consists of the lines `A`, within `δ` of the right edge of
the lines `A'`. -/
structure IsCollared {n : ℕ} (M : Set ℝ) (X Y : S → ℝ) (W : FramedWeb (𝓡∂ 2) S n) (δ : ℝ)
    (A A' : Set Line) : Prop where
  finite_left : A.Finite
  finite_right : A'.Finite
  injOn_left : InjOn Line.height A
  injOn_right : InjOn Line.height A'
  pos_notMem : ∀ a ∈ A', a.pos ∉ M
  left : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), X x.1.1 < δ →
    (x ∈ W.frames ↔ x ∈ lineFrames X Y A)
  right : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), 1 - δ < X x.1.1 →
    (x ∈ W.frames ↔ x ∈ lineFrames X Y A')
  vertices : ∀ p ∈ W.vertices, δ ≤ X p.1 ∧ X p.1 ≤ 1 - δ

/-- The triangle `T`, the strip without the point `(1, 1/2)`, is cut along its middle line into
the bigon `B` and a copy of itself, and the bigon embeds in the corner of the triangle between the
left edge and the upper right edge. -/
structure IsTriangleCut {B T : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
    [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [IsManifold (𝓡∂ 2) ∞ T] (oB : Manifold.Orientation (𝓡∂ 2) B)
    (oT : Manifold.Orientation (𝓡∂ 2) T) (τ : IdealTriangulation T Unit (Fin 3))
    (XB YB : B → ℝ) (PB : ℝ × ℝ → B) (XT YT : T → ℝ) (PT : ℝ × ℝ → T) (pr : B ⊕ T → T)
    (χ : B → T) : Prop where
  bigon : IsStrip ∅ XB YB PB
  triangle : IsStrip {1 / 2} XT YT PT
  isSmooth : τ.IsSmooth (𝓡∂ 2) oT
  mem_left : ∀ z, z ∈ τ.edgeSet (τ.side () 2) ↔ XT z = 0
  mem_lower : ∀ z, z ∈ τ.edgeSet (τ.side () 0) ↔ XT z = 1 ∧ YT z < 1 / 2
  mem_upper : ∀ z, z ∈ τ.edgeSet (τ.side () 1) ↔ XT z = 1 ∧ 1 / 2 < YT z
  isEdgeGluing : IsEdgeGluing (oB.sum oT) oT (Sum.inl '' {z | XB z = 1})
    (Sum.inr '' {z | XT z = 0}) pr
  pr_inl : ∀ z, XT (pr (Sum.inl z)) = XB z / 2 ∧ YT (pr (Sum.inl z)) = YB z
  pr_inr : ∀ z, XT (pr (Sum.inr z)) = (1 + XT z) / 2 ∧ YT (pr (Sum.inr z)) = YT z
  contMDiff_corner : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ
  preserves_corner : oB.Preserves oT χ
  corner : ∀ z, XT (χ z) = XB z ∧ YT (χ z) = 1 / 2 + Real.exp (YB z)

/-- The classes in the stated `SLₙ` skein algebra of the simple stated arcs that join two sides of
one face of a triangulation. -/
def cornerArcs {F E : Type*} (n : ℕ) (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R]
    (v : Rˣ) (τ : IdealTriangulation S F E) : Set (StatedSLnSkein n o R v) :=
  {x | ∃ (f : F) (k l : Fin 3) (s t : Fin n) (W : FramedWeb (𝓡∂ 2) S n), k ≠ l ∧
    W.IsSimpleArc (τ.edgeSet (τ.side f k)) (τ.edgeSet (τ.side f l)) s t ∧
    x = StatedSLnSkein.mk o R v W}

end FurtherTheory.CornerGeneration
