import Canon.InfinityCat.CatInfty
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Monoidal.Braided.Reflection

/-!
# The nerve of the homotopy category as a simplicial functor

The nerve of the homotopy category of a simplicial set `X` receives a map from `X`.  Since taking
homotopy categories preserves products, a family of maps from this nerve to the nerve of a
category is the same as such a family on `X`.  So the simplicial set of maps from `X` to `Y` acts
on the nerves of the homotopy categories, and infinity-categories have these nerves as the values
of a simplicial functor.

## Main definitions

* `InfinityCat.homotopyNerve`, `InfinityCat.toHomotopyNerve`: the nerve of the homotopy category
  and the map to it.
* `InfinityCat.homotopyNerveFunctor`: the simplicial functor from infinity-categories.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory SSet

namespace InfinityCat

/-- The nerve of the homotopy category of a simplicial set. -/
noncomputable abbrev homotopyNerve (X : SSet.{u}) : SSet.{u} :=
  nerveFunctor.obj (hoFunctor.obj X)

/-- The map from a simplicial set to the nerve of its homotopy category. -/
noncomputable abbrev toHomotopyNerve (X : SSet.{u}) : X ⟶ homotopyNerve X :=
  nerveAdjunction.unit.app X

/-- Restricting maps to a nerve from the nerve of the homotopy category is an isomorphism. -/
theorem isIso_pre_toHomotopyNerve (X : SSet.{u}) (C : Cat.{u, u}) :
    IsIso ((MonoidalClosed.pre (toHomotopyNerve X)).app (nerveFunctor.obj C)) :=
  ((Monoidal.Reflective.isIso_tfae nerveAdjunction.{u}).out 3 1 :).1 (fun _ _ => inferInstance) C X

/-- A family of maps from the nerve of a homotopy category to a nerve is determined by its
restriction. -/
theorem homotopyNerve_hom_ext {X T : SSet.{u}} {C : Cat.{u, u}}
    {f g : homotopyNerve X ⊗ T ⟶ nerveFunctor.obj C}
    (h : toHomotopyNerve X ▷ T ≫ f = toHomotopyNerve X ▷ T ≫ g) : f = g := by
  have := isIso_pre_toHomotopyNerve X C
  refine MonoidalClosed.curry_injective ?_
  rw [← cancel_mono ((MonoidalClosed.pre (toHomotopyNerve X)).app (nerveFunctor.obj C)),
    MonoidalClosed.curry_pre_app, MonoidalClosed.curry_pre_app, h]

/-- The map of nerves of homotopy categories that a map of simplicial sets induces, on whole
simplicial sets of maps. -/
noncomputable def homotopyNerveMap (X Y : SSet.{u}) :
    (ihom X).obj Y ⟶ (ihom (homotopyNerve X)).obj (homotopyNerve Y) :=
  have := isIso_pre_toHomotopyNerve X (hoFunctor.obj Y)
  (ihom X).map (toHomotopyNerve Y) ≫ inv ((MonoidalClosed.pre (toHomotopyNerve X)).app _)

/-- The map induced on nerves of homotopy categories extends the given one. -/
theorem whisker_homotopyNerveMap (X Y : SSet.{u}) :
    toHomotopyNerve X ▷ _ ≫ MonoidalClosed.uncurry (homotopyNerveMap X Y) =
      (ihom.ev X).app Y ≫ toHomotopyNerve Y := by
  have := isIso_pre_toHomotopyNerve X (hoFunctor.obj Y)
  rw [← MonoidalClosed.uncurry_pre_app, homotopyNerveMap, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The same for a family of maps. -/
theorem whisker_comp_homotopyNerveMap {X Y T : SSet.{u}} (g : T ⟶ (ihom X).obj Y) :
    toHomotopyNerve X ▷ T ≫ MonoidalClosed.uncurry (g ≫ homotopyNerveMap X Y) =
      MonoidalClosed.uncurry g ≫ toHomotopyNerve Y := by
  rw [MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc, whisker_homotopyNerveMap,
    ← Category.assoc, ← MonoidalClosed.uncurry_eq]

/-- The nerve of the homotopy category, as a simplicial functor from infinity-categories. -/
noncomputable def homotopyNerveFunctor : EnrichedFunctor SSet.{u} CatObj.{u} SSet.{u} where
  obj X := homotopyNerve X.carrier
  map X Y := (CatObj.mappingSpace X Y).ι ≫ homotopyNerveMap X.carrier Y.carrier
  map_id X := MonoidalClosed.uncurry_injective (homotopyNerve_hom_ext
    ((whisker_comp_homotopyNerveMap (eId SSet X.carrier : 𝟙_ SSet.{u} ⟶ _)).trans rfl))
  map_comp X Y Z := by
    have h₁ := whisker_comp_homotopyNerveMap (CatObj.mappingSpace X Y).ι
    have h₂ := whisker_comp_homotopyNerveMap (CatObj.mappingSpace Y Z).ι
    refine MonoidalClosed.uncurry_injective (homotopyNerve_hom_ext
      ((whisker_comp_homotopyNerveMap (((CatObj.mappingSpace X Y).ι ⊗ₘ
        (CatObj.mappingSpace Y Z).ι) ≫ sHomComp X.carrier Y.carrier Z.carrier : _ ⟶ _)).trans ?_))
    calc _ = (α_ _ _ _).inv ≫ MonoidalClosed.uncurry (CatObj.mappingSpace X Y).ι ▷ _ ≫
            MonoidalClosed.uncurry (CatObj.mappingSpace Y Z).ι ≫ toHomotopyNerve _ := rfl
      _ = (α_ _ _ _).inv ≫
            (MonoidalClosed.uncurry (CatObj.mappingSpace X Y).ι ≫ toHomotopyNerve _) ▷ _ ≫
              MonoidalClosed.uncurry ((CatObj.mappingSpace Y Z).ι ≫ homotopyNerveMap _ _) := by
          rw [← h₂, comp_whiskerRight_assoc]
          rfl
      _ = _ := by
          rw [← h₁]
          rfl

end InfinityCat
