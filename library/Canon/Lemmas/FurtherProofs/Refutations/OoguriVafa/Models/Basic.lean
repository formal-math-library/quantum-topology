/-
The resolved conifold as a complex manifold, and spheres in it as curves.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.ContactCurves.SkeinScheme.Models.SphereSurface
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# The sphere in the resolved conifold

The closed holomorphic curves in the resolved conifold are the spheres over the zero section.  A
skein-valued count of all curves with boundary on a Lagrangian of a knot contains them.

## Main definitions

* `FurtherProofs.OoguriVafa.IsComplexConifold e J`: an almost complex manifold is the resolved
  conifold.
* `FurtherProofs.OoguriVafa.relativeSphereClass L P`: the class of a sphere relative to `L`.
* `FurtherProofs.OoguriVafa.sphereCurve L P`: an injective sphere as a bare map.
-/

open AlgebraicTopology ConifoldTransition ContactCurves.SkeinScheme JHolomorphic Set SkeinCount
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

attribute [local instance] SphereSurface.charts SphereSurface.surface

/-- The embedding `e` identifies the almost complex manifold `X` with the resolved conifold and its
complex structure. -/
structure IsComplexConifold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (e : X → Coord)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop
    extends IsAlmostComplexStructure J where
  isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e
  range_eq : range e = resolvedConifold
  mfderiv_apply : ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
    complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)

variable {X : Type} [TopologicalSpace X] (L : Set X)

/-- The class of the sphere `P` relative to `L`. -/
def relativeSphereClass (P : OnePoint ℂ → X) :
    relativeHomology ℤ (univ : Set X) L (subset_univ L) 2 :=
  (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ L)
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)

/-- An injective sphere as a bare map. -/
def sphereCurve (P : C(OnePoint ℂ, X)) (hP : Function.Injective P) : BareMap L where
  carrier := OnePoint ℂ
  toFun := P
  continuous_toFun := P.continuous
  mapsTo_boundary := SphereSurface.boundary_eq_empty ▸ mapsTo_empty _ _
  isBare p := by
    obtain ⟨q, hq⟩ := exists_ne p
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := OnePoint ℂ) p ▸ mem_univ _,
      fun h => hq (hP h)⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
