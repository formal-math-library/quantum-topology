/-
Coordinates on the torus of an S-move and the quarter turn of it.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.FurtherTheory.SMoveTorus.SmoothTurn
import Canon.Lemmas.FurtherTheory.SMoveTorus.Straighten

/-!
# The torus of an S-move

Gluing the second and third circles of a standard sphere with three holes gives a torus with one
hole.  A torus chart carries it onto `ℝ² / ℤ²` so that the glued circle goes to `x = 1/2`, the
segment between the glued circles to `y = 1/2` and the hole to a round disc about the origin with
the parameter turned by `π`.  The quarter turn exchanges the two curves and fixes the round disc.

## Main definitions

* `BordismPresentation.ModularFunctor.seamCurve`, `segmentCurve`: the two curves.
* `BordismPresentation.ModularFunctor.straightenTorus`: the motion of the band, read on the torus.
* `BordismPresentation.ModularFunctor.IsTorusChart P G ι`: `ι` is a torus chart.
* `BordismPresentation.ModularFunctor.quarterTorus`: the quarter turn.
* `BordismPresentation.ModularFunctor.IsQuarter ι g`: the morphism `g` is the quarter turn.
-/

open Set Metric
open BordismB BordismB.ParametrizedSurface Manifold.FlatTorus

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the torus over a point of the coordinates. -/
def torusPoint (y : ℂ) : Manifold.FlatTorus 2 :=
  proj (pt y.re y.im)

/-- The coordinates of a point of the torus in the square about the origin. -/
def centredLift (q : Manifold.FlatTorus 2) : ℂ :=
  ⟨Int.fract (lift q 0 + 1 / 2) - 1 / 2, Int.fract (lift q 1 + 1 / 2) - 1 / 2⟩

/-- The motion which makes the hole round, chosen once. -/
def holeMotion : ℝ → ℂ → ℂ :=
  exists_holeMotion.choose

/-- The end of the motion on the torus. -/
def straightenTorus (q : Manifold.FlatTorus 2) : Manifold.FlatTorus 2 :=
  torusPoint (holeMotion 1 (centredLift q))

/-- The clockwise quarter turn of the coordinates, undone near the round disc. -/
def quarterPlane (y : ℂ) : ℂ :=
  -(Complex.I * smoothTurn (Real.pi / 2) y)

/-- The quarter turn of the torus. -/
def quarterTorus (q : Manifold.FlatTorus 2) : Manifold.FlatTorus 2 :=
  torusPoint (quarterPlane (centredLift q))

variable {S T : ParametrizedSurface} (P : StandardSphere S 3)
  (G : Gluing S (P.order 1) (P.order 2) T)

/-- The glued circle. -/
def seamCurve : Set T.surface.carrier :=
  G.toFun '' (S.disc (P.order 1) '' sphere 0 1)

/-- The image of the segment between the two glued circles. -/
def segmentCurve : Set T.surface.carrier :=
  G.toFun '' (P.model '' ((fun z : ℂ => (z : OnePoint ℂ)) '' segment ℝ (5 / 2) (7 / 2)))

/-- A chart of the glued surface on the torus: it is given on the surface by the band and its
straightening, and the hole is the round disc of radius `1 / 10`. -/
structure IsTorusChart (ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2) : Prop where
  /-- It preserves orientation. -/
  preserves : T.surface.orientation.HomeomorphPreserves (Manifold.FlatTorus.orientation 2) ι
  /-- On the surface it is the band, straightened. -/
  apply_toFun : ∀ z : ℂ, P.model z ∈ S.body →
    ι (G.toFun (P.model z)) = straightenTorus (bandPoint (bandMap z))
  /-- The hole is round. -/
  apply_disc : ∀ j, ∀ w ∈ closedBall (0 : ℂ) 1,
    ι (T.disc j w) = torusPoint (-(1 / 10 : ℝ) • w)
  /-- The glued circle goes to `x = 1/2`. -/
  image_seamCurve : ι '' seamCurve P G = range fun y : ℝ => proj (pt (1 / 2) y)
  /-- The segment goes to `y = 1/2`. -/
  image_segmentCurve : ι '' segmentCurve P G = range fun x : ℝ => proj (pt x (1 / 2))

/-- The morphism is the quarter turn in a chart. -/
def IsQuarter (ι : T.surface.carrier ≃ₜ Manifold.FlatTorus 2) (g : Morphism T T) : Prop :=
  g.weight = 0 ∧ ∃ h : T.surface.carrier ≃ₜ T.surface.carrier, g.IsRepresentedBy h ∧
    ∀ x, ι (h x) = quarterTorus (ι x)

end BordismPresentation.ModularFunctor

end
