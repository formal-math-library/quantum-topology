/-
Links in the 3-sphere that differ in balls by the pictures of a crossing and of its smoothings.
-/
import Canon.Diagram.Resolve
import Canon.InstantonFloer.Homology
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.SingularCube.FaceHomology
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Bridge
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarCube
import Canon.Lemmas.FurtherProofs.SingularModel.RingTube

/-!
# Cubes of links with an arc in the 3-sphere

## Main definitions

* `FurtherProofs.SingularCube.SaddleCube N`: links with an arc in the 3-sphere that are any of
  three pictures in each of `N` balls.
* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt`: a part of such a cube is that of a diagram
  in space, with a small circle around its marked point.
* `FurtherProofs.SingularCube.SaddleCube.Shows`: the cube of a marked diagram, with one more ball
  at the marked point.
* `FurtherProofs.SingularCube.SaddleCube.ShowsResolutions`: a part of a cube is that of a diagram
  beside a Hopf link with its arc.
-/

open Diagram Metric Set SingularInstanton
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The index in `(ℤ/3)^N` of a vertex of the cube `{0, 1, 2}^N`. -/
abbrev cubeIndex {N : ℕ} (v : Fin N → Fin 3) : Fin N → ZMod 3 := fun k => ((v k : ℕ) : ZMod 3)

/-- Links in the 3-sphere with one arc that are the same off `N` balls and are any of the three
pictures in each of them.  A solid torus round the component on which the arc ends does not meet the
balls.  Each link with its arc has a model singular connection. -/
structure SaddleCube (N : ℕ) where
  /-- The numbers of components. -/
  size : (Fin N → Fin 3) → ℕ
  /-- The links with their arcs. -/
  link : ∀ v, ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (size v)
  /-- The balls. -/
  ball : Fin N → EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  isOrientedBall (i : Fin N) : Skein.IsOrientedBall (Manifold.sphereOrientation 3) (ball i)
  disjoint : Pairwise fun i j => Disjoint (ball i '' closedBall 0 2) (ball j '' closedBall 0 2)
  mem_iff (v : Fin N → Fin 3) (i : Fin N) (q : EuclideanSpace ℝ (Fin 3)) : ‖q‖ ≤ 2 →
    (ball i q ∈ (link v).link.carrier ↔ (Knot.saddleTurn (cubeIndex v i)).symm q ∈ longArcs)
  carrier_diff (v w : Fin N → Fin 3) : (link v).link.carrier \ ⋃ i, ball i '' closedBall 0 1 =
    (link w).link.carrier \ ⋃ i, ball i '' closedBall 0 1
  image_arc (v w : Fin N → Fin 3) : (link v).arc '' Icc 0 1 = (link w).arc '' Icc 0 1
  disjoint_arc (v : Fin N → Fin 3) (i : Fin N) :
    Disjoint ((link v).arc '' Icc 0 1) (ball i '' closedBall 0 2)
  exists_isRingTube : ∃ Ψ τ, SingularModel.IsRingTube (link 0) Ψ τ ∧
    ∀ i, Disjoint (range τ) (ball i '' closedBall 0 2)
  exists_isSingularModel (v : Fin N → Fin 3) : ∃ A, IsSingularModel (link v) A

namespace SaddleCube

/-- The diffeomorphism `Φ` of the 3-sphere carries the links of the diagram `C`, with a small circle
around the marked point and a radius of it, to the links `w v` of `X` with their arc, and the charts
at the crossings `i` to the balls `c i`. -/
structure IsPlanarAt {N : ℕ} (X : SaddleCube N) {P : PD} {p : P.mirror.Edge} (C : PlanarCube P p)
    (c : P.Crossing → Fin N) (w : (P.Crossing → Fin 3) → Fin N → Fin 3)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  preserves : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ
  ball_apply (i q) : ‖q‖ ≤ 2 → X.ball (c i) q = Φ (Knot.stereoInv (C.chart i q))
  carrier_link (v) : (X.link (w v)).link.carrier =
    Φ '' (Knot.stereoInv '' ((C.link (cubeIndex v)).carrier ∪ crossDisk C.strand '' sphere 0 1))
  image_arc (v) : (X.link (w v)).arc '' Icc 0 1 =
    (fun s : ℝ => Φ (Knot.stereoInv (crossDisk C.strand s))) '' Icc 0 1

/-- The cube `X` is that of the diagram `P` with a marked point on its arc `p`, and its first ball
lies at the marked point. -/
def Shows {P : PD} (X : SaddleCube (P.numCrossings + 1)) (p : P.mirror.Edge) : Prop :=
  ∃ C : PlanarCube P p, ∃ Φ, X.IsPlanarAt C Fin.succ (consZero _ _) Φ ∧
    ∀ q, ‖q‖ ≤ 2 → X.ball 0 q = Φ (Knot.stereoInv (C.strand (bridge q)))

/-- The links `w v` of `X` are those of the diagram `P` beside a Hopf link with its arc. -/
def ShowsResolutions {N : ℕ} (X : SaddleCube N) (P : PD) (c : P.Crossing → Fin N)
    (w : (P.Crossing → Fin 3) → Fin N → Fin 3) : Prop :=
  ∃ C : PlanarCube P.addLoop (Sum.inr (Fin.last _)), ∃ Φ, X.IsPlanarAt C c w Φ

end SaddleCube

end FurtherProofs.SingularCube
