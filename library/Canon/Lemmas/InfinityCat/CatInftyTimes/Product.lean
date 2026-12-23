import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# The product of a family of infinity-categories as a simplicial functor

A family of infinity-categories goes to its product, and a morphism of families over a map `α` of
pointed finite sets, with operations `f j`, goes to the functor whose component with index `j` is
`f j` of the components that `α` sends to `j`.  This is a simplicial functor, so it gives a map
from the Cartesian operad to the infinity-category of infinity-categories (Lurie, *Higher
algebra*, 2.4.1.5).

## Main definitions

* `InfinityCat.CatFamily.product`: the simplicial functor.
* `InfinityCat.CatInftyTimes.product`: the map to `CatInfty`.
* `InfinityCat.CatFamily.productHom f`: the functor of products under a morphism of families.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

namespace CatFamily

/-- The product of the members of a family. -/
def productObj (X : CatFamily.{u}) : CatObj.{u} :=
  (⟨piSSet X.member, inferInstance⟩ : SSet.QCat.{u})

variable (X Y : CatFamily.{u})

/-- For a map `α` of pointed sets, the functor between the products given by functors out of the
products over the `j`. -/
def tuple (α : Fin X.card → Option (Fin Y.card)) :
    piSSet (fun j => sHom (X.inputs α j) (Y.member j)) ⟶
      sHom (piSSet X.member) (piSSet Y.member) where
  app d := ↾fun s =>
    { app := fun c f => ↾fun x j =>
        evalSimplex (s j) c f
          ((piSSetLift fun i : {i : Fin X.card // α i = some j} => piSSetProj i.1).app c x)
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact funext fun j => ConcreteCategory.congr_hom (Functor.HomObj.naturality (s j) g f)
          ((piSSetLift fun i : {i : Fin X.card // α i = some j} => piSSetProj i.1).app c x) }
  naturality _ _ _ := rfl

/-- Tuples of invertible transformations are invertible. -/
theorem tuple_mem_core {d : SimplexCategoryᵒᵖ} (s : (mapObj X Y).obj d) :
    (tuple X Y s.1).app d (fun j => (s.2 j).1) ∈
      (CatObj.mappingSpace (productObj X) (productObj Y)).obj d := by
  intro e
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_pi
    (e := Edge.mk' ((piSSet fun j => sHom (X.inputs s.1 j) (Y.member j)).map e.op
      fun j => (s.2 j).1))
    fun j => isInvertibleEdge_of_edge_eq rfl ((s.2 j).2 e)).map (tuple X Y s.1))
  exact NatTrans.naturality_apply (tuple X Y s.1) e.op _

/-- The action of the product on the mapping spaces. -/
def productMap :
    mapObj X Y ⟶ (CatObj.mappingSpace (productObj X) (productObj Y) : SSet.{u}) where
  app d := ↾fun s => ⟨(tuple X Y s.1).app d (fun j => (s.2 j).1), tuple_mem_core X Y s⟩
  naturality _ _ _ := rfl

/-- The product of the members of a family as a simplicial functor. -/
def product : EnrichedFunctor SSet.{u} CatFamily.{u} CatObj.{u} where
  obj := productObj
  map X Y := productMap X Y
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl

end CatFamily

/-- The map that takes a family of infinity-categories to its product. -/
def CatInftyTimes.product : CatInftyTimes.{u} ⟶ CatInfty.{u} :=
  CoherentNerve.mapOfEnriched CatFamily.product

/-- The infinity-category of the product at a vertex. -/
theorem CatInftyTimes.obj_product (v : CatInftyTimes.{u} _⦋0⦌) :
    (CatInfty.obj (CatInftyTimes.product.app (op ⦋0⦌) v)).obj =
      piSSet (CatFamily.member (EnrichedFunctor.obj v ⟨⟨0⟩⟩)) :=
  rfl

/-- The functor of products under a morphism of families. -/
def CatFamily.productHom {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    (CatFamily.productObj X).carrier ⟶ (CatFamily.productObj Y).carrier :=
  piSSetLift fun j =>
    (piSSetLift fun i : {i : Fin X.card // CatFamily.index f i = some j} => piSSetProj i.1) ≫
      CatFamily.operation f j

/-- The functor under an edge of the product map is the functor of products under the morphism of
families of that edge. -/
theorem CatInftyTimes.mapOf_product (e : CatInftyTimes.{u} _⦋1⦌) :
    (CatInfty.mapOf (CatInftyTimes.product.app (op ⦋1⦌) e)).hom =
      CatFamily.productHom ((CoherentNerve.underlying e).map
        (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) := by
  refine piSSet_hom_ext fun j => ?_
  ext d x
  rfl

end InfinityCat
