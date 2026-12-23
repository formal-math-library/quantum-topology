import Canon.Lemmas.InfinityCat.CatInftyTimes.Product
import Canon.Lemmas.InfinityCat.SpacesTimes

/-!
# The product of a family of spaces as a simplicial functor

A finite family of Kan complexes goes to its product, and a morphism of families over a map `α` of
pointed finite sets, with operations `f j`, goes to the map whose component with index `j` is `f j`
of the components that `α` sends to `j`.  This is a simplicial functor, so it gives a map from
spaces with their products to spaces (Lurie, *Higher algebra*, 2.4.1.5).

## Main definitions

* `InfinityCat.SpaceFamily.memberProduct`: the simplicial functor.
* `InfinityCat.SpacesTimes.memberProduct`: the map to the infinity-category of spaces.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite SimplicialCategory

noncomputable section

namespace InfinityCat

open CoherentNerve FurtherNotions

/-- The product of the members of a family of spaces as a simplicial functor. -/
def SpaceFamily.memberProduct : EnrichedFunctor SSet.{u} SpaceFamily.{u} Kan.{u} where
  obj X := ⟨piSSet X.obj.member, have := X.property; kanComplex_piSSet X.obj.member⟩
  map X Y :=
    { app := fun d => ↾fun s => (CatFamily.tuple X.obj Y.obj s.1).app d fun j => (s.2 j).1
      naturality := fun _ _ _ => rfl }
  map_id X := by
    ext d ⟨⟩
    exact Functor.functorHom_ext fun c f => rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    exact Functor.functorHom_ext fun c f => rfl

/-- The map that takes a finite family of spaces to its product. -/
def SpacesTimes.memberProduct : SpacesTimes.{u} ⟶ SimplicialNerve Kan.{u} :=
  mapOfEnriched SpaceFamily.memberProduct

end InfinityCat

end
