/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CupProduct.NaturalShifted
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Classes of shifted maps

A shifted map of derived categories out of the image of an object in degree zero is a class. Its
composites with classes are read off from those of the map.

## Main results

* `LanglandsSatake.mapExactFunctor_comp_classOfShiftedHom`: a class commutes with a class and its
  image when the shifted map does.
* `LanglandsSatake.eq_zero_of_surjective_map_comp`: shifted maps that vanish for reasons of degree.
-/

noncomputable section

universe w₁ w₂ t t' v v' u u'

open CategoryTheory Limits DerivedCategory Abelian

namespace LanglandsSatake

/-- If every shifted map from an image to an object factors through one from the image of an object
in degrees `≥ 0`, there are none from a shifted image of an object in degrees `≤ 0`. -/
theorem eq_zero_of_surjective_map_comp {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{t} A] {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasDerivedCategory.{t'} B] (G : DerivedCategory A ⥤ DerivedCategory B) [G.CommShift ℤ]
    [G.Additive] {V W : DerivedCategory A} [TStructure.t.IsGE V 0] [TStructure.t.IsLE W 0]
    {N : DerivedCategory B} {d : ℤ} (δ : ShiftedHom (G.obj V) N d)
    (h : Function.Surjective fun v : ShiftedHom (W⟦(1 : ℤ)⟧) V (0 : ℤ) =>
      (v.map G).comp δ (add_zero d)) (φ : (G.obj W)⟦(1 : ℤ)⟧ ⟶ N⟦d⟧) : φ = 0 := by
  have := TStructure.t.isGE_shift V 0 0 0
  have := TStructure.t.isLE_shift W 0 1 (-1)
  obtain ⟨v, hv⟩ := h ((G.commShiftIso 1).hom.app _ ≫ φ)
  have hv₀ : v = 0 := TStructure.t.zero v (-1) 0
  subst hv₀
  exact (Preadditive.IsIso.comp_left_eq_zero _ _).1 (hv.symm.trans (by simp))

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A] [HasExt.{w₁} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{t'} B] [HasExt.{w₂} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (L : DerivedCategory B ⥤ DerivedCategory A) {o : B} {o' : A}
  (ψ : L.obj ((singleFunctor B 0).obj o) ≅ (singleFunctor A 0).obj o') {d : ℕ}
  (δ : ShiftedHom (F.mapDerivedCategory.obj (L.obj ((singleFunctor B 0).obj o)))
    ((singleFunctor B 0).obj o) (d : ℤ))

/-- The class of a shifted map out of the image of an object in degree zero. -/
def classOfShiftedHom : Ext.{w₂} (F.obj o') o d :=
  Ext.homEquiv.symm (show ShiftedHom _ _ _ from (F.mapDerivedCategorySingleFunctor 0).inv.app o' ≫
    F.mapDerivedCategory.map ψ.inv ≫ δ)

omit [HasExt.{w₁} A] in
theorem classOfShiftedHom_hom : (classOfShiftedHom F L ψ δ).hom =
    (F.mapDerivedCategorySingleFunctor 0).inv.app o' ≫ F.mapDerivedCategory.map ψ.inv ≫ δ :=
  Ext.homEquiv.apply_symm_apply _

/-- Composition with the class of a shifted map. -/
theorem mapExactFunctor_comp_classOfShiftedHom_hom {a m : ℕ} (h : a + d = m) (b : Ext.{w₁} o' o' a)
    (v : ShiftedHom ((singleFunctor A 0).obj o') (L.obj ((singleFunctor B 0).obj o)) (a : ℤ))
    (hv : v = b.hom ≫ ψ.inv⟦(a : ℤ)⟧' ) :
    ((b.mapExactFunctor F).comp (classOfShiftedHom F L ψ δ) h).hom =
      (F.mapDerivedCategorySingleFunctor 0).inv.app o' ≫
        (v.map F.mapDerivedCategory).comp δ (show (d : ℤ) + a = m by omega) := by
  subst hv
  rw [Ext.comp_hom, Ext.mapExactFunctor_hom, classOfShiftedHom_hom]
  simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp_assoc _ ((F.mapDerivedCategorySingleFunctor 0).hom.app o'),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Composition with the class of a shifted map is injective when shifted maps into the value of `L`
are detected by it. -/
theorem injective_comp_classOfShiftedHom {a m : ℕ} (h : a + d = m)
    (hδ : Function.Injective fun v : ShiftedHom ((singleFunctor A 0).obj o')
      (L.obj ((singleFunctor B 0).obj o)) (a : ℤ) =>
        (v.map F.mapDerivedCategory).comp δ (show (d : ℤ) + a = m by omega)) :
    Function.Injective fun b : Ext.{w₁} o' o' a =>
      (b.mapExactFunctor F).comp (classOfShiftedHom F L ψ δ) h := fun b b' hb => by
  have h₁ := congrArg Ext.hom hb
  rw [mapExactFunctor_comp_classOfShiftedHom_hom F L ψ δ h b _ rfl,
    mapExactFunctor_comp_classOfShiftedHom_hom F L ψ δ h b' _ rfl, cancel_epi] at h₁
  exact Ext.ext ((cancel_mono _).1 (hδ h₁))

/-- If a shifted map commutes with a class and its image, so does its class. -/
theorem mapExactFunctor_comp_classOfShiftedHom [L.CommShift ℤ] {a m : ℕ} (h : a + d = m)
    {c : Ext.{w₂} o o a} {c' : Ext.{w₁} o' o' a} (hc : ShiftedHom.map c.hom L ≫ ψ.hom⟦(a : ℤ)⟧' = ψ.hom ≫ c'.hom)
    {ε : ℤˣ} (hδ : ((ShiftedHom.map c.hom L).map F.mapDerivedCategory).comp δ
      (show (d : ℤ) + a = m by omega) = ε • δ.comp c.hom (show (a : ℤ) + d = m by omega)) :
    (c'.mapExactFunctor F).comp (classOfShiftedHom F L ψ δ) h =
      (ε : ℤ) • (classOfShiftedHom F L ψ δ).comp c ((add_comm d a).trans h) := by
  have hv : ψ.inv ≫ ShiftedHom.map c.hom L = c'.hom ≫ ψ.inv⟦(a : ℤ)⟧' := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine Ext.ext ((mapExactFunctor_comp_classOfShiftedHom_hom F L ψ δ h c' _ hv).trans ?_)
  have h₁ : ShiftedHom.comp (ShiftedHom.map (F := F.mapDerivedCategory) (show ShiftedHom _ _ (a : ℤ)
      from ψ.inv ≫ ShiftedHom.map c.hom L)) δ (show (d : ℤ) + a = m by omega) =
      F.mapDerivedCategory.map ψ.inv ≫ (ε • δ.comp c.hom (show (a : ℤ) + d = m by omega)) := by
    rw [← hδ]
    simp [ShiftedHom.comp, ShiftedHom.map]
  refine (congrArg (_ ≫ ·) h₁).trans ?_
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [Units.val_one, one_smul, one_smul, Ext.comp_hom, classOfShiftedHom_hom]
    simp [ShiftedHom.comp]
  · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, Ext.neg_hom, Ext.comp_hom,
      classOfShiftedHom_hom]
    simp [ShiftedHom.comp, Units.smul_def]

end LanglandsSatake

end
