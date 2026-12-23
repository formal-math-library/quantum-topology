import Canon.Lemmas.InfinityCat.ElementsPairPullback

/-!
# Naturality of the elements below the elements of a composite

## Main results

* `InfinityCat.elementsFunctor_ext`: extensionality for functors to categories of elements.
* `InfinityCat.map_elementsBaseMap`: moving elements along a transformation of the indexing
  functors and taking the elements below is natural.
-/

universe u

open CategoryTheory

namespace InfinityCat

/-- Functors to elements are equal if they agree on objects and below. -/
theorem elementsFunctor_ext {A D : Type (u + 1)} [Category.{u} A] [Category.{u} D] {F : D ⥤ Type u}
    {G G' : A ⥤ F.Elements} (h : G ⋙ CategoryOfElements.π F = G' ⋙ CategoryOfElements.π F)
    (h' : ∀ a, G.obj a = G'.obj a) : G = G' := by
  refine CategoryTheory.Functor.ext h' fun a b g => CategoryOfElements.ext F _ _ ?_
  change (CategoryOfElements.π F).map (G.map g) =
    (CategoryOfElements.π F).map (eqToHom (h' a) ≫ G'.map g ≫ eqToHom (h' b).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h g

/-- Moving elements along a transformation of the indexing functors and taking the elements below
is natural in the functor. -/
theorem map_elementsBaseMap {B D : Type (u + 1)} [Category.{u} B] [Category.{u} D]
    {T T' : B ⥤ D} (τ : T ⟶ T') {F F' : D ⥤ Type u} (β : F ⟶ F') :
    CategoryOfElements.map (Functor.whiskerLeft T β) ⋙
        CategoryOfElements.map (Functor.whiskerRight τ F') ⋙ elementsBaseMap T' F' =
      (CategoryOfElements.map (Functor.whiskerRight τ F) ⋙ elementsBaseMap T' F) ⋙
        CategoryOfElements.map β :=
  elementsFunctor_ext rfl fun z => by
    refine congrArg (Sigma.mk _) ?_
    exact (NatTrans.naturality_apply β (τ.app z.1) (show F.obj (T.obj z.1) from z.2)).symm

end InfinityCat
