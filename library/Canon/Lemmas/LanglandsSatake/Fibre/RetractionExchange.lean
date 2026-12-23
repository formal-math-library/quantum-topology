/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.LeftInverseClasses

/-!
# Two functors with one left inverse

Let two exact functors have one triangulated functor as left inverse on modules, bijective on the
maps between their values on the objects of a property.  Then their values at these objects are
isomorphic, by isomorphisms that carry the classes moved by one to those moved by the other.  Two
retractions onto one slice give such functors, the direct images of the fibre read through them.

## Main results

* `LanglandsSatake.map_mapExactFunctor_hom`: the left inverse undoes the functor on classes.
* `LanglandsSatake.exists_iso_mapExactFunctor`: the isomorphisms.
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits Abelian DerivedCategory

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A] [HasExt.{w} A]
  [HasDerivedCategory.{t} A] {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B]
  [HasDerivedCategory.{t'} B]
  (G G' : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (Φ : DerivedCategory B ⥤ DerivedCategory A) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (η : G ⋙ singleFunctor B 0 ⋙ Φ ≅ singleFunctor A 0)
  (η' : G' ⋙ singleFunctor B 0 ⋙ Φ ≅ singleFunctor A 0)

/-- The left inverse undoes the functor on classes. -/
theorem map_mapExactFunctor_hom {X Y : A} {n : ℕ} (x : Ext.{w} X Y n) :
    (x.mapExactFunctor G).hom.map Φ ≫ (η.hom.app Y)⟦(n : ℤ)⟧' = η.hom.app X ≫ x.hom := by
  let e := G.mapDerivedCategorySingleFunctor 0
  have h := map_eq_of_singleFunctor_iso (G.mapDerivedCategory ⋙ Φ)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Φ ≪≫
      Functor.associator _ _ _ ≪≫ η)
    x
  rw [Ext.mapExactFunctor_hom]
  have he : Φ.map (e.inv.app X) ≫ Φ.map (e.hom.app X) = 𝟙 _ := by
    rw [← Φ.map_comp, e.inv_hom_id_app]
    exact Φ.map_id _
  refine Eq.trans ?_ ((congrArg (fun q => Φ.map (e.inv.app X) ≫ q) h).trans ?_)
  · simp [ShiftedHom.map, e, Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_hom_naturality]
  · simp [reassoc_of% he]

variable (P : A → Prop)
  (hinj : ∀ {X Y : A}, P X → P Y → ∀ n : ℕ, Function.Injective fun f :
    (singleFunctor B 0).obj (G.obj X) ⟶ ((singleFunctor B 0).obj (G'.obj Y))⟦(n : ℤ)⟧ => Φ.map f)
  (hsurj : ∀ {X : A}, P X → Function.Surjective fun f :
    (singleFunctor B 0).obj (G.obj X) ⟶ (singleFunctor B 0).obj (G'.obj X) => Φ.map f)
  (hsurj' : ∀ {X : A}, P X → Function.Surjective fun f :
    (singleFunctor B 0).obj (G'.obj X) ⟶ (singleFunctor B 0).obj (G.obj X) => Φ.map f)
  (hid : ∀ {X : A}, P X → Function.Injective fun f :
    (singleFunctor B 0).obj (G.obj X) ⟶ (singleFunctor B 0).obj (G.obj X) => Φ.map f)
  (hid' : ∀ {X : A}, P X → Function.Injective fun f :
    (singleFunctor B 0).obj (G'.obj X) ⟶ (singleFunctor B 0).obj (G'.obj X) => Φ.map f)

include η η' hinj hsurj hsurj' hid hid' in
/-- **Isomorphisms that exchange the two functors on classes.** -/
theorem exists_iso_mapExactFunctor :
    ∃ z : ∀ X, P X → (G.obj X ≅ G'.obj X), ∀ {X Y : A} (hX : P X) (hY : P Y) (n : ℕ)
      (x : Ext.{w} X Y n), (x.mapExactFunctor G).comp (Ext.mk₀ (z Y hY).hom) (add_zero n) =
        (Ext.mk₀ (z X hX).hom).comp (x.mapExactFunctor G') (zero_add n) := by
  have hz : ∀ X, P X → ∃ z : G.obj X ≅ G'.obj X,
      Φ.map ((singleFunctor B 0).map z.hom) = η.hom.app X ≫ η'.inv.app X := fun X hX => by
    obtain ⟨a, ha⟩ := hsurj hX (η.hom.app X ≫ η'.inv.app X)
    obtain ⟨b, hb⟩ := hsurj' hX (η'.hom.app X ≫ η.inv.app X)
    obtain ⟨a, rfl⟩ := (singleFunctor B 0).map_surjective a
    obtain ⟨b, rfl⟩ := (singleFunctor B 0).map_surjective b
    dsimp only at ha hb
    refine ⟨⟨a, b, (singleFunctor B 0).map_injective (hid hX ?_),
      (singleFunctor B 0).map_injective (hid' hX ?_)⟩, ha⟩
    all_goals
      simp only [Functor.map_comp, ha, hb, Category.assoc,
        Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]
      exact ((singleFunctor B 0 ⋙ Φ).map_id _).symm
  choose z hz using hz
  refine ⟨z, fun {X Y} hX hY n x => Ext.homEquiv.injective (hinj hX hY n ?_)⟩
  change Φ.map (Ext.comp _ _ _).hom = Φ.map (Ext.comp _ _ _).hom
  refine (cancel_mono ((Φ.commShiftIso (n : ℤ)).hom.app _)).1 ?_
  refine (cancel_mono ((shiftFunctor _ (n : ℤ)).map (η'.hom.app Y))).1 ?_
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mk₀_hom, Ext.mk₀_hom]
  change ShiftedHom.map (ShiftedHom.comp _ _ _) Φ ≫ _ = ShiftedHom.map (ShiftedHom.comp _ _ _) Φ ≫ _
  rw [ShiftedHom.map_comp, ShiftedHom.map_comp, ShiftedHom.map_mk₀, ShiftedHom.map_mk₀,
    ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, hz Y hY, hz X hX, Functor.map_comp]
  simp only [Category.assoc]
  rw [map_mapExactFunctor_hom G' Φ η' x, Iso.inv_hom_id_app_assoc]
  refine Eq.trans ?_ (map_mapExactFunctor_hom G Φ η x)
  simp [← Functor.map_comp]

end LanglandsSatake

end
