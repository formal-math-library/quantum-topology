import Canon.Lemmas.Kirby.BraidExterior.MeridianClass
import Canon.Published2.LinkExterior.Meridian

/-!
# Meridians of a link in the exterior of a tube

For a link in the 3-sphere with a tubular neighbourhood the proofs and the official library use the
same meridians in the exterior. The classes of these curves in the first homology of the exterior
agree too: the proofs take the image of the generator of the homology of the circle, and officially
it is the class of the singular simplex that runs once around the curve.
-/

open scoped Manifold
open SingularHomology

namespace Published2.Links.LinkExterior

/-- In every space the class of a closed curve, the class of the simplex that runs once around it,
is the image of the generator of the first homology of the circle. -/
theorem map_circleGenerator_eq_curveClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) :
    integralH1.map γ integralH1.circleGenerator = Homology.curveClass γ :=
  (integralH1.map_circleGenerator γ).trans
    (Homology.curveClass_eq_loopClass (FundamentalGroup.representsLoop_circleClass γ)).symm

variable {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Meridian curves.** For every link in the 3-sphere with a tubular neighbourhood, the meridian
of a component that the proofs use is the official meridian in the exterior. -/
theorem exteriorMeridian_eq (T : Knot.Tube L) (i : Fin n) :
    T.exteriorMeridian i = LinkExterior.meridian T i :=
  rfl

/-- **Meridian classes.** For every link in the 3-sphere with a tubular neighbourhood, the class of
a meridian that the proofs use is the official class of the meridian in the first homology of the
exterior. -/
theorem meridianH1_eq (T : Knot.Tube L) (i : Fin n) :
    T.meridianH1 i = LinkExterior.meridianClass T i :=
  map_circleGenerator_eq_curveClass _

end Published2.Links.LinkExterior
