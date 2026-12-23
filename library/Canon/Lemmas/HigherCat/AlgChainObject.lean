import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# The chain of length zero classified by a vertex

With no tensor products the base `N((Δ⁰)ᵒᵖ)` is a point and a map `A` from the base to a
simplicial set `C` is a vertex of `C`, its value.  The chain of length zero classified by that
vertex is the vertex of the uple space of all maps given by the constant map at the composite
of `A` with the projection from the nerve of the opposite of `Δ⁰_{/()}`.

## Main results

* `HigherCat.curry_snd_app_const`: the map with a given value, as a vertex of the simplicial
  set of maps, is the vertex of the constant map.
* `HigherCat.objMap_algChainMap_eq`: the chain classified by the value of `A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace HigherCat

open NUpleSimplicialSpace

/-- The value at the vertex of the base with no tensor products of the constant map at a vertex
`v` is `v`. -/
theorem const_app_pt_zero {C : SSet.{u}} (v : C _⦋0⦌) :
    (SSet.const v : NDelta.{u} 0 ⟶ C).app (op ⦋0⦌) (NDelta.pt (zeroIndex 0)) = v :=
  InfinityCat.const_app_vertex v _

/-- The map from `C` to the simplicial set of maps from `O` to `C` that sends a simplex to the
map with that value sends a vertex to the vertex of the constant map at it. -/
theorem curry_snd_app_const (O C : SSet.{u}) (a : C _⦋0⦌) :
    (MonoidalClosed.curry (snd O C)).app (op ⦋0⦌) a = homVertexEquiv O C (SSet.const a) := by
  refine Functor.HomObj.ext (funext fun Y => funext fun f => ?_)
  have hf : f = (SimplexCategory.const Y.unop ⦋0⦌ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  subst hf
  ext x
  rfl

/-- With no tensor products, the map that sends a simplex to the chain that it classifies
sends the value of a map `A` from the base to the vertex given by the constant map at the
composite of `A` with the projection to the base. -/
theorem objMap_algChainMap_eq (C : SSet.{u}) (A : NDelta.{u} 0 ⟶ C) :
    objMap (algChainMap C) (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) =
      homVertexEquiv _ _
        (SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} (zeroIndex 0) ≫ A))) := by
  have h1 : objMap (algChainMap C) (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) =
      algChainVertex C (zeroIndex 1) (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) :=
    discreteVertexMap_app_zero _ _
  have h2 : NDelta.overProj.{u} (zeroIndex 0) ≫ A =
      SSet.const (A.app (op ⦋0⦌) (NDelta.pt (zeroIndex 0))) := by
    have h3 : NDelta.overProj.{u} (zeroIndex 0) = SSet.const (NDelta.pt (zeroIndex 0)) :=
      NDelta.hom_zero_ext _ _ _
    rw [h3, SSet.const_comp]
  refine h1.trans (congrArg (homVertexEquiv _ _) ?_)
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  exact congrArg SSet.const
    ((curry_snd_app_const _ C _).trans (congrArg (homVertexEquiv _ _) h2.symm))

end HigherCat
