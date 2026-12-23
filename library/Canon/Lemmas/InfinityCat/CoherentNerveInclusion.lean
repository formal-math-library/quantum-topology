import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# Simplicial functors and the edges of coherent nerves

A simplicial functor acts on the morphisms that are the edges of a coherent nerve. An example is the
inclusion of a full subcategory.

## Main definitions and results

* `CoherentNerve.fullInclusion`: the inclusion of a full subcategory.
* `CoherentNerve.arrowOfEdge_mapOfEnriched`: the action of simplicial functors on edges.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

noncomputable section

namespace CoherentNerve

open InfinityCat.Straightening (arrowOfEdge)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The inclusion of a full subcategory of a simplicial category, as a simplicial functor. -/
def fullInclusion (P : ObjectProperty C) : EnrichedFunctor SSet.{v} P.FullSubcategory C where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    ext n x
    rfl

/-- The morphism of the ambient category that a morphism of a full subcategory is. -/
theorem underlying_fullInclusion (P : ObjectProperty C) {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (underlying (fullInclusion P)).map f = f.hom :=
  (underlying_map (fullInclusion P) f).trans ((homEquiv' _ _).symm_apply_eq.2 rfl)

/-- The arrow of the edge of a morphism is this morphism. -/
theorem arrowOfEdge_ofNerve {X Y : C} (f : X ⟶ Y) :
    arrowOfEdge ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = Arrow.mk f :=
  congrArg Arrow.mk (underlying_ofOrderFunctor_map_edgePath _ _ _ _)

/-- The arrow of the image of an edge under a simplicial functor. -/
theorem arrowOfEdge_mapOfEnriched {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) (s : (SimplicialNerve C) _⦋1⦌) :
    arrowOfEdge ((mapOfEnriched F).app _ s) = Arrow.mk ((underlying F).map (arrowOfEdge s).hom) :=
  congrArg Arrow.mk (underlying_comp_map s F _)

end CoherentNerve
