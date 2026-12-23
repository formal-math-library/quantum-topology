import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.ProjectionMap

/-!
# A monoidal functor on underlying infinity-categories

Over the corolla of `N(Δᵒᵖ)` the monoidal functor obtained from a symmetric monoidal one is that
functor on underlying infinity-categories.

## Main results

* `InfinityCat.fibreMap_associativeUnderlying`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

/-- Over the corolla the monoidal functor of a symmetric monoidal functor is its underlying
functor. -/
theorem fibreMap_associativeUnderlying {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {h : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}
    (hh : h ≫ associativeMonoidal D.proj = associativeMonoidal C.proj)
    (hhf : h ≫ Limits.pullback.fst D.proj (NDelta.cut 1) =
      Limits.pullback.fst C.proj (NDelta.cut 1) ≫ f) :
    fibreMap h hh (NDelta.corolla.{u} 1) ≫ associativeUnderlying D.proj =
      associativeUnderlying C.proj ≫ (underlyingFunctor hf).hom := by
  refine (cancel_mono (underlying D.proj).ι).1 ?_
  simp only [associativeUnderlying, underlyingFunctor, underlyingMap, fibreMap, Category.assoc,
    Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hhf, ObjectProperty.homMk_hom]

end InfinityCat
