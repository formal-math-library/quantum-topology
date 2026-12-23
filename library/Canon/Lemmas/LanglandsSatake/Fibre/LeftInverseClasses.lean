/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionClasses
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Classes under a functor with a left inverse

A triangulated functor that is naturally the identity on modules is the identity on their classes
of all degrees: by dimension shifting only connecting maps are to compare, and the third map of a
triangle of modules is determined by the first two.  So an exact functor with a triangulated left
inverse on modules is bijective on classes where that inverse is bijective.

## Main results

* `LanglandsSatake.map_eq_of_singleFunctor_iso`: the identity on modules is one on their classes.
* `LanglandsSatake.bijective_mapExactFunctor_of_leftInverse`: bijectivity from a left inverse.
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits Abelian DerivedCategory Pretriangulated

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A] [HasExt.{w} A]
  [HasDerivedCategory.{t} A]

section Identity

variable (F : DerivedCategory A ⥤ DerivedCategory A) [F.CommShift ℤ] [F.IsTriangulated]
  (η : singleFunctor A 0 ⋙ F ≅ singleFunctor A 0)

omit [EnoughInjectives A] in
/-- On a connecting map it is the identity. -/
theorem map_extClass_eq {S : ShortComplex A} (hS : S.ShortExact) :
    (hS.extClass.hom.map F) ≫ (η.hom.app S.X₁)⟦((1 : ℕ) : ℤ)⟧' =
      η.hom.app S.X₃ ≫ hS.extClass.hom := by
  let f₂ : (F.mapTriangle.obj hS.singleTriangle).obj₂ ⟶ hS.singleTriangle.obj₂ := η.hom.app S.X₂
  obtain ⟨φ, hφ₂, hφ₃⟩ := complete_distinguished_triangle_morphism
    (F.mapTriangle.obj hS.singleTriangle) hS.singleTriangle
    (F.map_distinguished _ hS.singleTriangle_distinguished) hS.singleTriangle_distinguished
    (η.hom.app S.X₁) f₂ (η.hom.naturality S.f)
  obtain ⟨a, ha⟩ : ∃ a : S.X₃ ⟶ S.X₃, (singleFunctor A 0).map a = η.inv.app S.X₃ ≫ φ :=
    (singleFunctor A 0).map_surjective _
  have h : a = 𝟙 _ := by
    have := hS.epi_g
    rw [← cancel_epi S.g, Category.comp_id]
    refine (singleFunctor A 0).map_injective ?_
    rw [Functor.map_comp, ha]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) (η.inv.naturality S.g)).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) hφ₂).trans (η.inv_hom_id_app_assoc S.X₂ _)
  have hφ : φ = η.hom.app S.X₃ := by
    rw [h, CategoryTheory.Functor.map_id] at ha
    rw [← Category.comp_id (η.hom.app S.X₃)]
    exact ((Iso.inv_comp_eq (η.app S.X₃)).1 ha.symm)
  rw [hS.extClass_hom, ← hφ]
  exact hφ₃

/-- **A triangulated functor that is the identity on modules is one on their classes.** -/
theorem map_eq_of_singleFunctor_iso {X : A} : ∀ {n : ℕ} {Y : A} (x : Ext.{w} X Y n),
    x.hom.map F ≫ (η.hom.app Y)⟦(n : ℤ)⟧' = η.hom.app X ≫ x.hom := by
  intro n
  induction n with
  | zero =>
    intro Y x
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    have e : ((singleFunctor A 0).map f |> F.map) ≫ η.hom.app Y =
        η.hom.app X ≫ (singleFunctor A 0).map f := η.hom.naturality f
    rw [Ext.mk₀_hom, ShiftedHom.map_mk₀, ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl,
      ← ShiftedHom.mk₀_comp (0 : ℤ) rfl (η.hom.app X)]
    simp only [ShiftedHom.mk₀_comp_mk₀, e]
  | succ n ih =>
    intro Y x
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance inferInstance
    obtain ⟨x', rfl⟩ := Ext.covariant_sequence_exact₁ X hS x (Ext.eq_zero_of_injective _)
      (rfl : n + 1 = n + 1)
    rw [Ext.comp_hom, ShiftedHom.map_comp, ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl,
      ShiftedHom.comp_assoc _ _ _ _ (zero_add _) (by omega), ShiftedHom.comp_mk₀, map_extClass_eq,
      ← ShiftedHom.mk₀_comp (0 : ℤ) rfl (η.hom.app _),
      ← ShiftedHom.comp_assoc _ _ _ (zero_add _) _ (by omega), ShiftedHom.comp_mk₀, ih,
      ← ShiftedHom.mk₀_comp (0 : ℤ) rfl (η.hom.app _),
      ← ShiftedHom.mk₀_comp (0 : ℤ) rfl (η.hom.app _)]
    exact ShiftedHom.comp_assoc _ _ _ _ _ (by omega)

include η in
/-- So it is bijective on their classes. -/
theorem bijective_map_of_singleFunctor_iso (X Y : A) (n : ℕ) :
    Function.Bijective fun f : (singleFunctor A 0).obj X ⟶
      ((singleFunctor A 0).obj Y)⟦(n : ℤ)⟧ => F.map f := by
  let c := ((F.commShiftIso (n : ℤ)).app ((singleFunctor A 0).obj Y)) ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (η.app Y)
  have h : (fun f : (singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦(n : ℤ)⟧ => F.map f) =
      fun f => η.hom.app X ≫ f ≫ c.inv := funext fun f => by
    obtain ⟨x, rfl⟩ : ∃ x : Ext.{w} X Y n, x.hom = f := Ext.homEquiv.surjective f
    have hx := map_eq_of_singleFunctor_iso F η x
    rw [← Category.assoc, Iso.eq_comp_inv, ← hx]
    simp [ShiftedHom.map, c]
  rw [h]
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((η.app X).symm.homCongr c.symm).bijective
  simp [Iso.homCongr]

end Identity

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{w'} B] [HasDerivedCategory.{t'} B]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (Φ : DerivedCategory B ⥤ DerivedCategory A) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (η : G ⋙ singleFunctor B 0 ⋙ Φ ≅ singleFunctor A 0)

include η in
/-- **An exact functor with a left inverse is bijective on classes** where that inverse is
injective on maps. -/
theorem bijective_mapExactFunctor_of_leftInverse {X Y : A} {n : ℕ}
    (hΦ : Function.Injective fun f : (singleFunctor B 0).obj (G.obj X) ⟶
      ((singleFunctor B 0).obj (G.obj Y))⟦(n : ℤ)⟧ => Φ.map f) :
    Function.Bijective fun x : Ext.{w} X Y n => x.mapExactFunctor G := by
  refine bijective_mapExactFunctor_of_bijective_map G ?_
  let F := G.mapDerivedCategory ⋙ Φ
  let e := G.mapDerivedCategorySingleFunctor 0
  have hb := bijective_map_of_singleFunctor_iso F ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e Φ ≪≫ Functor.associator _ _ _ ≪≫ η) X Y n
  let c := (e.app X).homCongr ((G.mapDerivedCategory.commShiftIso (n : ℤ)).app _ ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso (e.app Y))
  refine ⟨fun f g h => hb.1 (congrArg (fun q => Φ.map q) h), fun q => ?_⟩
  obtain ⟨f, hf⟩ := hb.2 (Φ.map q)
  refine ⟨f, c.injective (hΦ ?_)⟩
  simp only [c, Iso.homCongr, Equiv.coe_fn_mk, Functor.map_comp]
  exact congrArg (fun z => Φ.map _ ≫ z ≫ Φ.map _) hf

end LanglandsSatake

end
