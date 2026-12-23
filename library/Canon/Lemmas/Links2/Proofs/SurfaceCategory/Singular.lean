/-
The simplicial category of surfaces is the singular one of the topological category of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceSlices
import Canon.CategoryTheory.Enriched.Singular

/-!
# The simplicial category of surfaces and embeddings

The type `FactorizationHomology.Surface.Cat s` has the surfaces as objects and is enriched in
spaces, by the spaces of embeddings, and in simplicial sets. The second enrichment is the singular
one `CategoryTheory.SingularSimplicialCategory` of the first.

## Main results

* `Published2.Links.SurfaceCategory.hom_eq`: the spaces of morphisms.
* `Published2.Links.SurfaceCategory.enrichedCategory_eq`
-/

open CategoryTheory FactorizationHomology

universe u

namespace Published2.Links.SurfaceCategory

variable (s : Bool)

/-- The space of morphisms between two surfaces is the space of embeddings. -/
theorem hom_eq (M N : Surface.{u} s) :
    EnrichedCategory.Hom (V := TopCat.{u}) (Surface.toCat M) (Surface.toCat N) =
      TopCat.of (M ⟶ N) := rfl

/-- The simplicial category of surfaces is the singular simplicial category of the topological
category of surfaces. -/
theorem enrichedCategory_eq :
    (inferInstance : EnrichedCategory SSet.{u} (Surface.Cat.{u} s)) =
      SingularSimplicialCategory.enrichedCategory (Surface.Cat.{u} s) := rfl

end Published2.Links.SurfaceCategory
