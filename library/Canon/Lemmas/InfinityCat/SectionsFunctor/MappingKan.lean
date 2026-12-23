import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# The mapping spaces of infinity-categories are Kan complexes

Over a point the mapping complexes of coCartesian fibrations are the cores of infinity-categories
of maps, so these are Kan complexes.

## Main results

* `InfinityCat.Straightening.kanComplex_mappingSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory SimplicialCategory Opposite InfinityFoundations
open SSet.modelCategoryQuillen

namespace InfinityCat.Straightening

/-- The mapping space of two infinity-categories is the mapping complex of their fibrations over
a point. -/
noncomputable def pointMappingSpaceIso (C D : CatObj.{u}) :
    (coCartesianMappingSpace (pointObject C).1 (pointObject D).1 : SSet.{u}) ≅
      (CatObj.mappingSpace C D : SSet.{u}) where
  hom := pointCoCartesianFunctor.map (pointObject C) (pointObject D)
  inv := catEnrichedFunctor.map C D
  hom_inv_id := by
    ext n x
    exact Subtype.ext (Subtype.ext rfl)
  inv_hom_id := by
    ext n x
    exact Subtype.ext rfl

/-- The mapping space of two infinity-categories is a Kan complex. -/
theorem kanComplex_mappingSpace (C D : CatObj.{u}) : KanComplex (sHom C D) := by
  have := kanComplex_coCartesianMappingSpace (pointObject C).1 (pointObject D).2
  refine ⟨?_⟩
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff ?_).1 this.mem
  exact Arrow.isoMk (pointMappingSpaceIso C D) (Iso.refl _) (Limits.terminal.hom_ext _ _)

end InfinityCat.Straightening
