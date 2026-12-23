/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceChartDefs
import Canon.Skein.SLn.Relations
import Canon.Surface.IdealTriangulation.InteriorEdge

/-!
# Webs in standard position at the edges of an ideal triangulation

The half-plane charts of the faces of a triangulated surface give coordinates on the thickened
open faces, with the distance from the edges as first coordinate.  At the bottom of these
coordinates a web in standard position consists of straight strands through the ports and of
standard vertices beside them, whose edges leave the bottom as straight strands.

## Main definitions

* `FurtherTheorems.SLnInjective.heightTilt`: the heights at the ports.
* `FurtherTheorems.SLnInjective.thickChart`, `halfThickChart`: the coordinates of a thickened face,
  and near a boundary edge.
* `FurtherTheorems.SLnInjective.upLine`, `upFan`: a straight strand and a standard vertex.
* `FurtherTheorems.SLnInjective.bottomPicture`, `bottomVertices`: the picture at the bottom.
* `FurtherTheorems.SLnInjective.HasLinearVertices`: the edges of a web are straight at the vertices.
* `FurtherTheorems.SLnInjective.HasBoundaryPorts`, `HasInteriorPorts`: standard position at the edges.
* `FurtherTheorems.SLnInjective.IsPlaced`: standard position.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- An odd function equal to the identity up to `1/4` and to `0` from `1/2` on. -/
def portTilt (s : ℝ) : ℝ :=
  s * smoothTransition (2 - 4 * |s|)

/-- The height that is added at the place `y` of the line: at the port of the side `k` the slope
is `ε k`. -/
def heightTilt (ε : Fin 3 → ℝ) (y : ℝ) : ℝ :=
  ∑ k, ε k * portTilt (y - portPlace k)

/-- The coordinates of a thickened face, from the coordinates `κ` of the face: the first coordinate
is the distance from the edges, and the third one is the height, tilted at the ports, so that
points of a port at different places have different heights. -/
def thickChart {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : S × ℝ :=
  (κ !₂[p 0, p 1], p 2 + heightTilt ε (p 1))

/-- The same coordinates on the half-plane times the line, for the ports of boundary edges. -/
def halfThickChart {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    (p : EuclideanHalfSpace 2 × ℝ) : S × ℝ :=
  (κ p.1.1, p.2 + heightTilt ε (p.1.1 1))

/-- The straight strand at the place `a`, in the direction of the first coordinate. -/
def upLine (a : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints (spaceCurve fun t => !₂[t, a, 0]) univ

/-- The standard vertex at the place `a`, with `n` edges that leave it upwards and are parallel
from `1/8` on. -/
def upFan (n : ℕ) (a : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⋃ j : Fin n, framedPoints
    (spaceCurve fun t => !₂[t, a + strandPos n j / 4 * fan (16 * t - 1), 0]) (Ici (1 / 16))

/-- The place of the `j`-th of `N` strands through the port of the side `k`. -/
def strandPlace (k : Fin 3) (N : ℕ) (j : Fin N) : ℝ :=
  portPlace k + strandPos N j / 4

/-- The place of the `i`-th vertex. -/
def vertexPlace (i : ℕ) : ℝ :=
  -4 - 2 * i

/-- The strands through the port of the side `k` with the directions `w`, up for `true`. -/
def portPicture (k : Fin 3) (w : List Bool) :
    Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⋃ j : Fin w.length, oriented (w.get j) (upLine (strandPlace k w.length j))

/-- The strands at the port of the side `k` of the half-plane, from the boundary on, with the
directions `w`, away from the boundary for `true`. -/
def halfPortPicture (k : Fin 3) (w : List Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  ⋃ j : Fin w.length, oriented (w.get j)
    (framedPoints (halfCurve (fun t => t) (fun _ => strandPlace k w.length j) fun _ => 0) (Ici 0))

/-- The picture at the bottom of a face: strands with the directions `w k` through the port of the
side `k`, and vertices, sources for `true`, as listed in `v`. -/
def bottomPicture (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) :
    Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  (⋃ k, portPicture k (w k)) ∪ ⋃ i : Fin v.length, oriented (v.get i) (upFan n (vertexPlace i))

/-- The vertices of the picture at the bottom. -/
def bottomVertices (v : List Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ i < v.length, p = !₂[1 / 16, vertexPlace i, 0]}

/-- `n` straight edges that leave the origin in the directions `(1, a, 0)`, with upward framing. -/
def linearFan (n : ℕ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⋃ j : Fin n, framedPoints (spaceCurve fun t => !₂[t, strandPos n j * t, 0]) (Ici 0)

/-- The part within `δ` of the line of a window at the port of the side `k`. -/
def portWindow (k : Fin 3) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| < δ ∧ |p 1 - portPlace k| < 3 / 8}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ}

/-- At every vertex the edges of the web `W` are straight and the framing is constant in some
oriented chart. -/
def HasLinearVertices (o : Manifold.Orientation (𝓡∂ 2) S) (W : FramedWeb (𝓡∂ 2) S n) : Prop :=
  ∀ p ∈ W.vertices, ∃ (b : Bool) (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (r : ℝ),
    IsOrientedBall (thickenedOrientation o) φ ∧ φ 0 = p ∧ 0 < r ∧ r ≤ 1 ∧
      W.HasPicture φ (Metric.ball 0 r) (oriented b (linearFan n)) {0} fun _ => ∅

/-- Within `δ` of the boundary edges the web `W` consists of straight strands through the ports,
with the directions `w`. -/
structure HasBoundaryPorts (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (δ : ℝ)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The picture at the port of a boundary edge. -/
  picture : ∀ f k, lam.IsBoundaryEdge (lam.side f k) →
    W.frames ∩ pairsOver (halfThickChart (κ f) (ε f) '' {p | p.1.1 ∈ portWindow k δ}) =
      tangentPairMap (halfThickChart (κ f) (ε f)) ''
        (halfPortPicture k (w f k) ∩ pairsOver {p | p.1.1 ∈ portWindow k δ})
  /-- The ends of the web are at the ports. -/
  ends : ∀ p ∈ W.carrier, p.1 ∈ (𝓡∂ 2).boundary S → ∃ f k, lam.IsBoundaryEdge (lam.side f k) ∧
    ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), p.1 = κ f !₂[0, portPlace k + s]

/-- Within `δ` of the interior edges the web `W` consists of straight strands through the ports,
with the directions `w`. -/
structure HasInteriorPorts (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (δ : ℝ)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The picture at the port of an interior edge. -/
  picture : ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
    W.HasPicture (thickChart (κ f) (ε f)) {p | !₂[p 0, p 1] ∈ portWindow k δ}
      (portPicture k (w f k)) ∅ fun _ => ∅
  /-- The crossings of the web with the interior edges are at the ports. -/
  crossings : ∀ p ∈ W.carrier, p.1 ∈ lam.interiorEdgeSet →
    ∃ f k, ¬ lam.IsBoundaryEdge (lam.side f k) ∧
      ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), p.1 = κ f !₂[0, portPlace k + s]

/-- The web `W` is in *standard position* with the directions `w` of the strands at the ports and
the vertices `v`: over every face it is the standard picture at the bottom, and above the bottom it
has no vertices and is in the region `|x₂| < 1`, `x₁ < 3`. -/
structure IsPlaced (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool)
    (v : F → List Bool) (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- Standard position at the boundary edges. -/
  boundary : HasBoundaryPorts lam κ ε w (3 / 16) W
  /-- Standard position at the interior edges. -/
  interior : HasInteriorPorts lam κ ε w (3 / 16) W
  /-- The picture at the bottom of a face. -/
  bottom : ∀ f, W.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
    (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅
  /-- All vertices are at the bottom. -/
  vertices : ∀ f p, 3 / 16 ≤ p 0 → thickChart (κ f) (ε f) p ∉ W.vertices
  /-- The web is in the region in which boxes of tangles are. -/
  region : ∀ f p, 0 < p 0 → thickChart (κ f) (ε f) p ∈ W.carrier → |p 2| < 1 ∧ p 1 < 3

end FurtherTheorems.SLnInjective
