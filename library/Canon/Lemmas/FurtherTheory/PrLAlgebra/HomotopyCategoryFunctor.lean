import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Homotopy categories as a simplicial functor

The homotopy category commutes with finite products, so functors and transformations with values
in a nerve factor uniquely through the nerve of the homotopy category of the source.  Hence the
nerves of the homotopy categories are a simplicial functor of the infinity-category.

## Main definitions and results

* `FurtherTheory.isIso_precompSimplices_unit`: the unique factorisation.
* `FurtherTheory.homotopyCategoryFunctor`: the simplicial functor.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace FurtherTheory

/-- The homotopy category of a product with the unit `X ⟶ N(hX)` is unchanged. -/
instance isIso_map_unit_whiskerRight (X K : SSet.{u}) :
    IsIso (hoFunctor.map (nerveAdjunction.unit.app X ▷ K)) := by
  have h : IsIso (hoFunctor.map (nerveAdjunction.unit.app X)) := inferInstance
  have := Functor.LaxMonoidal.μ_natural_left hoFunctor.{u} (nerveAdjunction.unit.app X) K
  have h' : hoFunctor.map (nerveAdjunction.unit.app X ▷ K) =
      inv (Functor.LaxMonoidal.μ hoFunctor _ _) ≫
        hoFunctor.map (nerveAdjunction.unit.app X) ▷ hoFunctor.obj K ≫
          Functor.LaxMonoidal.μ hoFunctor _ _ := by
    rw [this, IsIso.inv_hom_id_assoc]
  rw [h']
  infer_instance

/-- A functor from a product to a nerve factors uniquely through `N(hX)` in one variable. -/
theorem bijective_unit_whiskerRight_comp (X K : SSet.{u}) (E : Cat.{u, u}) :
    Function.Bijective fun g : nerveFunctor.obj (hoFunctor.obj X) ⊗ K ⟶ nerveFunctor.obj E =>
      nerveAdjunction.unit.app X ▷ K ≫ g := by
  refine (congrArg Function.Bijective (funext fun g => ?_)).mpr
    ((nerveAdjunction.homEquiv _ E).bijective.comp
      ((asIso (hoFunctor.map (nerveAdjunction.unit.app X ▷ K))).symm.homFromEquiv.bijective.comp
        (nerveAdjunction.homEquiv _ E).symm.bijective))
  obtain ⟨g, rfl⟩ := (nerveAdjunction.homEquiv _ _).surjective g
  simp [Adjunction.homEquiv_naturality_left]

/-- Simplices of functors to a nerve factor uniquely through the homotopy category. -/
instance isIso_precompSimplices_unit (X : SSet.{u}) (E : Cat.{u, u}) :
    IsIso (CatFamily.precompSimplices (nerveAdjunction.unit.app X) (nerveFunctor.obj E)) := by
  refine isIso_of_yoneda_map_bijective _ fun K => ?_
  let e (Y : SSet.{u}) : (K ⟶ sHom Y (nerveFunctor.obj E)) ≃ (Y ⊗ K ⟶ nerveFunctor.obj E) :=
    (Functor.functorHomEquiv _ _ K).trans (Functor.homObjEquiv _ _ K)
  refine (congrArg Function.Bijective (funext fun g => ?_)).mpr ((e X).symm.bijective.comp
    ((bijective_unit_whiskerRight_comp X K E).comp (e _).bijective))
  refine (e X).injective (Eq.trans ?_ ((e X).apply_symm_apply _).symm)
  rfl

/-- Simplices of functors, followed by a functor. -/
def postcompSimplices (A : SSet.{u}) {B B' : SSet.{u}} (R : B ⟶ B') : sHom A B ⟶ sHom A B' where
  app _ := ↾fun s => Functor.HomObj.comp s (Functor.HomObj.ofNatTrans R)
  naturality _ _ _ := rfl

/-- The action of the homotopy category on simplices of functors. -/
def mapHomotopyCategory (X Y : SSet.{u}) :
    sHom X Y ⟶ sHom (nerveFunctor.obj (hoFunctor.obj X)) (nerveFunctor.obj (hoFunctor.obj Y)) :=
  postcompSimplices X (nerveAdjunction.unit.app Y) ≫
    inv (CatFamily.precompSimplices (nerveAdjunction.unit.app X) _)

/-- The action is the one compatible with the maps to the homotopy categories. -/
theorem evalSimplex_mapHomotopyCategory {X Y : SSet.{u}} {c d : SimplexCategoryᵒᵖ}
    (s : (sHom X Y).obj d) (f : d ⟶ c) (x : X.obj c) :
    CatFamily.evalSimplex ((mapHomotopyCategory X Y).app d s) c f
      ((nerveAdjunction.unit.app X).app c x) =
        (nerveAdjunction.unit.app Y).app c (CatFamily.evalSimplex s c f x) := by
  have h : mapHomotopyCategory X Y ≫ CatFamily.precompSimplices (nerveAdjunction.unit.app X) _ =
      postcompSimplices X (nerveAdjunction.unit.app Y) := by
    rw [mapHomotopyCategory, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact congrArg (fun t : (sHom X (nerveFunctor.obj (hoFunctor.obj Y))).obj d =>
    CatFamily.evalSimplex t c f x) (ConcreteCategory.congr_hom (congr_app h d) s)

/-- Simplices of functors from a homotopy category to another agree when they agree on the values
of the map to it. -/
theorem simplex_ext {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {s t : (sHom (nerveFunctor.obj (hoFunctor.obj X)) (nerveFunctor.obj (hoFunctor.obj Y))).obj d}
    (h : ∀ (c : SimplexCategoryᵒᵖ) (f : d ⟶ c) (x : X.obj c),
      CatFamily.evalSimplex s c f ((nerveAdjunction.unit.app X).app c x) =
        CatFamily.evalSimplex t c f ((nerveAdjunction.unit.app X).app c x)) : s = t := by
  refine ((CategoryTheory.isIso_iff_bijective ((CatFamily.precompSimplices
    (nerveAdjunction.unit.app X) (nerveFunctor.obj (hoFunctor.obj Y))).app d)).1 inferInstance).1
      (Functor.functorHom_ext fun c f => ?_)
  ext x
  exact h c f x

/-- The homotopy category as a simplicial functor. -/
def homotopyCategoryFunctor : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u} where
  obj X := (⟨nerve (hoFunctor.obj X.carrier), inferInstance⟩ : SSet.QCat.{u})
  map X Y := coreMap (mapHomotopyCategory X.carrier Y.carrier)
  map_id X := by
    ext d ⟨⟩
    exact Subtype.ext (simplex_ext fun c f x => evalSimplex_mapHomotopyCategory _ f x)
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    refine Subtype.ext (simplex_ext fun c f x => (evalSimplex_mapHomotopyCategory _ f x).trans ?_)
    refine (evalSimplex_mapHomotopyCategory t.1 f _).symm.trans ?_
    exact congrArg (CatFamily.evalSimplex ((mapHomotopyCategory Y.carrier Z.carrier).app d t.1) c f)
      (evalSimplex_mapHomotopyCategory s.1 f x).symm

end FurtherTheory
