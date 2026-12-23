import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ImageBasis
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Maps between direct images

Let `F` and `F'` be two inverse image functors, and let `F'` be the composite of `F` and `f`. Then a
map from the inverse image of `N` under `f` to `N'` gives a map from the direct image of `N` to the
direct image of `N'`. It takes a class to its inverse image.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adjunctMap`: the map between the direct images.

## Main results

* `FurtherNotions.WebsterWilliamson.homEquiv_symm_comp_adjunctMap`: the effect of the map.
* `FurtherNotions.WebsterWilliamson.adjunctMap_comp`: composites.
* `FurtherNotions.WebsterWilliamson.isImageBasis_adjunctMap`: a basis of the maps from inverse images
  gives a basis of the maps to the direct image.
-/

open CategoryTheory

namespace FurtherNotions.WebsterWilliamson

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D] {F : A ⥤ B}
  {G : B ⥤ A} (adj : F ⊣ G) {F' : A ⥤ C} {G' : C ⥤ A} (adj' : F' ⊣ G') {f : B ⥤ C} (c : F ⋙ f ≅ F')
  {N : B} {N' : C} (ν : f.obj N ⟶ N')

/-- The map between direct images that takes a class to its inverse image. -/
def adjunctMap : G.obj N ⟶ G'.obj N' :=
  adj'.homEquiv _ _ (c.inv.app _ ≫ f.map (adj.counit.app N) ≫ ν)

/-- The map between direct images takes a class to its inverse image. -/
theorem homEquiv_symm_comp_adjunctMap {X : A} (y : X ⟶ G.obj N) :
    (adj'.homEquiv _ _).symm (y ≫ adjunctMap adj adj' c ν) =
      c.inv.app X ≫ f.map ((adj.homEquiv _ _).symm y) ≫ ν := by
  rw [adjunctMap, adj'.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, adj.homEquiv_counit,
    f.map_comp, Category.assoc]
  exact c.inv.naturality_assoc y _

variable {adj adj' c ν} in
/-- The map between direct images is determined by its effect on the direct image. -/
theorem eq_adjunctMap {g : G.obj N ⟶ G'.obj N'}
    (hg : F'.map g ≫ adj'.counit.app N' = c.inv.app _ ≫ f.map (adj.counit.app N) ≫ ν) :
    g = adjunctMap adj adj' c ν :=
  (adj'.homEquiv _ _).symm.injective <| (adj'.homEquiv_counit ..).trans <| hg.trans
    (Equiv.symm_apply_apply _ _).symm

/-- A map between direct images, followed by the direct image of a map. -/
theorem adjunctMap_map {N₁ : C} (x : N' ⟶ N₁) :
    adjunctMap adj adj' c ν ≫ G'.map x = adjunctMap adj adj' c (ν ≫ x) := by
  rw [adjunctMap, adjunctMap, ← adj'.homEquiv_naturality_right, Category.assoc, Category.assoc]

/-- The direct image of a map, followed by a map between direct images. -/
theorem map_adjunctMap {N₁ : B} (x : N₁ ⟶ N) :
    G.map x ≫ adjunctMap adj adj' c ν = adjunctMap adj adj' c (f.map x ≫ ν) := by
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [homEquiv_symm_comp_adjunctMap, adjunctMap, Equiv.symm_apply_apply, adj.homEquiv_counit,
    adj.counit_naturality, f.map_comp, Category.assoc]

variable {F'' : A ⥤ D} {G'' : D ⥤ A} (adj'' : F'' ⊣ G'') {f' : C ⥤ D} (c' : F' ⋙ f' ≅ F'') {N'' : D}
  (ν' : f'.obj N' ⟶ N'') {g : B ⥤ D} (d : f ⋙ f' ≅ g) (c'' : F ⋙ g ≅ F'')

/-- The composite of two maps between direct images. -/
theorem adjunctMap_comp (h : ∀ X, f'.map (c.hom.app X) ≫ c'.hom.app X =
      d.hom.app (F.obj X) ≫ c''.hom.app X) {ν'' : g.obj N ⟶ N''}
    (hν : d.hom.app N ≫ ν'' = f'.map ν ≫ ν') :
    adjunctMap adj adj' c ν ≫ adjunctMap adj' adj'' c' ν' = adjunctMap adj adj'' c'' ν'' := by
  refine (adj''.homEquiv _ _).symm.injective ?_
  rw [homEquiv_symm_comp_adjunctMap, adjunctMap, adjunctMap, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, ← cancel_epi (c'.hom.app _), Iso.hom_inv_id_app_assoc,
    ← cancel_epi (f'.map (c.hom.app _)), ← f'.map_comp_assoc, Iso.hom_inv_id_app_assoc,
    f'.map_comp, Category.assoc, reassoc_of% h, Iso.hom_inv_id_app_assoc, ← hν]
  exact d.hom.naturality_assoc (adj.counit.app N) _

section Basis

variable [Preadditive A] [Preadditive C] [F'.Additive] {ι : Type*} [Fintype ι] {M : ι → B}
  {ξ : ∀ i, f.obj (M i) ⟶ N'}

/-- A basis of the maps from inverse images gives a basis of the maps to the direct image. -/
theorem isImageBasis_adjunctMap (h : IsImageBasis f ξ) :
    IsImageBasis (𝟭 A) fun i ↦ adjunctMap adj adj' c (ξ i) := by
  intro X z
  have h₁ (y : ∀ i, X ⟶ G.obj (M i)) : c.hom.app X ≫ (adj'.homEquiv _ _).symm
      (∑ i, y i ≫ adjunctMap adj adj' c (ξ i)) =
        ∑ i, f.map ((adj.homEquiv _ _).symm (y i)) ≫ ξ i := by
    refine (congrArg (_ ≫ ·) (map_sum (adj'.homAddEquiv X N').symm _ _)).trans
      ((Preadditive.comp_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
    refine (congrArg (_ ≫ ·) (homEquiv_symm_comp_adjunctMap adj adj' c (ξ i) (y i))).trans ?_
    simp
  obtain ⟨y, hy, hu⟩ := h (F.obj X) (c.hom.app X ≫ (adj'.homEquiv _ _).symm z)
  refine ⟨fun i ↦ adj.homEquiv _ _ (y i), (adj'.homEquiv _ _).symm.injective
    ((cancel_epi (c.hom.app X)).1 ((h₁ _).trans (Eq.trans ?_ hy))), fun y' hy' ↦ funext fun i ↦ ?_⟩
  · simp
  · rw [← hu (fun i ↦ (adj.homEquiv _ _).symm (y' i)) ((h₁ y').symm.trans (by rw [← hy']; rfl)),
      Equiv.apply_symm_apply]

end Basis

end FurtherNotions.WebsterWilliamson
