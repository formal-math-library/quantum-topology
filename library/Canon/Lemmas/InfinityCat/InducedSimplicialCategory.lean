import Canon.InfinityCat.CoherentNerve
import Mathlib.CategoryTheory.InducedCategory

/-!
# Enrichment of induced categories

A category induced along a map into an enriched ordinary category is enriched by the same
mapping objects.  For simplicial sets this gives simplicial categories with few objects.

## Main definitions

* `CategoryTheory.InducedCategory.enrichedOrdinaryCategory`: the enrichment.
-/

universe v' v w u u'

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory

namespace CategoryTheory.InducedCategory

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V]
  {D : Type u} [Category.{v} D] [EnrichedOrdinaryCategory V D] {ι : Type w} (F : ι → D)

/-- An induced category of an enriched ordinary category is an enriched ordinary category. -/
@[instance_reducible]
noncomputable def enrichedOrdinaryCategory :
    EnrichedOrdinaryCategory V (InducedCategory D F) where
  Hom X Y := F X ⟶[V] F Y
  id X := eId V (F X)
  comp X Y Z := eComp V (F X) (F Y) (F Z)
  homEquiv {X} {Y} := (fullyFaithfulInducedFunctor F).homEquiv.trans (eHomEquiv V)
  homEquiv_id {X} := by
    change eHomEquiv V (𝟙 (F X)) = eId V (F X)
    rw [eHomEquiv_id]
  homEquiv_comp f g := by
    change eHomEquiv V (f.hom ≫ g.hom) = _
    rw [eHomEquiv_comp]
    rfl

end CategoryTheory.InducedCategory
