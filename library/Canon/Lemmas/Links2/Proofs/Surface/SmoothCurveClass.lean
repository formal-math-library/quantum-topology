/-
The class of a smooth simple closed curve.
-/
import Canon.Lemmas.Links2.Proofs.Surface.CurveClass

/-!
# The class of a smooth simple closed curve

The proofs attach a class `γ.curveClass` to every smooth simple closed curve `γ` of a surface.  It
is the official class of the set of its points.  On an oriented surface without boundary it
determines the curve up to isotopy through smooth curves, and every official class is one of these.

## Main results

* `Published2.Links.Surface.curveClass_eq_mk`: the class is the official one.
* `Published2.Links.Surface.curveClass_eq_isotopyClassEquiv`: the class and the isotopy classes of
  smooth curves.
-/

open Surface
open scoped Manifold ContDiff

namespace Published2.Links.Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- **The class of a smooth simple closed curve** in the proofs is the official class of the set of
its points. -/
theorem curveClass_eq_mk (γ : Canon.SimpleClosedCurve (𝓡 2) F) (h : IsSimpleClosedCurve γ.range) :
    γ.curveClass = CurveClass.mk γ.range h :=
  rfl

/-- On an oriented surface without boundary the class of a smooth simple closed curve corresponds to
its isotopy class through smooth curves, under the bijection of these with the official classes. -/
theorem curveClass_eq_isotopyClassEquiv [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    (γ : Canon.SimpleClosedCurve (𝓡 2) F) :
    γ.curveClass = isotopyClassEquiv finrank_euclideanSpace_fin o (Quot.mk _ γ) :=
  rfl

end Published2.Links.Surface
