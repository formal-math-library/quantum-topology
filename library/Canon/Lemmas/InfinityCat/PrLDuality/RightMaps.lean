import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.PrLDuality.LeftProjection
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.RightAdjointLimits

/-!
# Right adjoints are morphisms of `PrR`

A right adjoint between presentable infinity-categories is accessible and preserves small limits,
so the projection of adjoint pairs to their left adjoints lifts against all monomorphisms.

## Main results

* `InfinityCat.isRightMap_of_adjunction`: right adjoints are right maps.
* `InfinityCat.AdjointObj.rlp_leftMap`: the lifting property of the left projection.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

/-- A right adjoint between presentable quasicategories is a right map. -/
theorem isRightMap_of_adjunction {C D : SSet.QCat.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (hC : IsPresentable.{w} C.obj) (hD : IsPresentable.{w} D.obj)
    (adj : InfinityCat.Adjunction f g) : IsRightMap.{w} g.hom :=
  ⟨isAccessibleFunctor_of_isLeftAdjoint hD hC adj.isLeftAdjoint, adj.preservesSmallLimits⟩

/-- The projection of adjoint pairs to their left adjoints lifts against all monomorphisms. -/
theorem AdjointObj.rlp_leftMap (X Y : AdjointObj.{w, u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (AdjointObj.leftMap.{w, u} X Y) := by
  refine AdjointObj.rlp_monomorphisms_leftMap fun f g ⟨adj⟩ _ => ?_
  exact isRightMap_of_adjunction (PresentableObj.isPresentable X)
    (PresentableObj.isPresentable Y) adj

end InfinityCat
