import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.MappingObjects

/-!
# Mapping objects in presentable infinity-categories

If a presentable infinity-category `U` acts on a presentable infinity-category `C` by a functor that
preserves small colimits in each variable, then any two objects of `C` have a mapping object in
`U`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Sections 10.3.7 and 10.3.8.

## Main results

* `InfinityCat.IsPresentable.exists_isMappingObject`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- **Mapping objects exist** for an action of a presentable infinity-category on another one that
preserves colimits. -/
theorem IsPresentable.exists_isMappingObject {U C : SSet.{u}} [Quasicategory U] [Quasicategory C]
    (hU : IsPresentable.{w} U) (hC : IsPresentable.{w} C) {a : U ⊗ C ⟶ C}
    (ha : PreservesColimitsInEachVariable.{w} a) (x y : C _⦋0⦌) :
    ∃ (M : U _⦋0⦌) (ev : Edge (a.app (Opposite.op ⦋0⦌) (M, x)) y), IsMappingObject a x ev := by
  let U' : PresentableObj.{w, u} := ⟨U, inferInstance, hU⟩
  let C' : PresentableObj.{w, u} := ⟨C, inferInstance, hC⟩
  obtain ⟨m, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := U') (Y := C') (tensorWith a x)).1 (ha.1 x)
  exact ⟨_, adj.exists_isMappingObject a x rfl y⟩

end InfinityCat
