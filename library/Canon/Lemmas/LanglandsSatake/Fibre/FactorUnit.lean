/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport

/-!
# Fibres of families at an isomorphic source

The fibres of a family of a module and of its products stay fibres when the source of the fibre is
replaced by an isomorphic one, as the functions of a space by the pulled back functions of the
point: the direct images and the classes of the modules are the same.

## Main definitions

* `LanglandsSatake.FactorFibre.ofUnitIso`, `LanglandsSatake.ProductFibre.ofUnitIso`
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Gysin

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w} D₀]
  (j : D₀ ⥤ D) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]

/-- Gysin maps stay bijective when the source of the class is replaced by an isomorphic one. -/
theorem bijective_gysinClass_of_unitIso {O : D} {O₀ Y₀ N : D₀} {c m n : ℕ} (hn : c + m = n)
    (γ : Ext.{w} O (j.obj O₀) c) (f : O₀ ⟶ Y₀) [IsIso f]
    (h : Function.Bijective (gysinClass j γ (N := N) (m := m) hn)) :
    Function.Bijective (gysinClass j (γ.comp (Ext.mk₀ (j.map f)) (add_zero c))
      (N := N) (m := m) hn) := by
  have hf : Function.Bijective fun y : Ext.{w} Y₀ N m => (Ext.mk₀ f).comp y (zero_add m) :=
    Function.bijective_iff_has_inverse.2 ⟨fun z => (Ext.mk₀ (inv f)).comp z (zero_add m),
      fun z => by simp, fun z => by simp⟩
  have e : (gysinClass j (γ.comp (Ext.mk₀ (j.map f)) (add_zero c)) (N := N) (m := m) hn :
      Ext.{w} Y₀ N m → _) = gysinClass j γ hn ∘ fun y => (Ext.mk₀ f).comp y (zero_add m) :=
    funext fun y => by
      rw [Function.comp_apply, gysinClass, gysinClass, Ext.mapExactFunctor_comp,
        Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]
  rw [e]
  exact h.comp hf

end Gysin

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] {X X' : C₁} {X₀ Y₀ X₀' : C₁₀}

/-- **A fibre of a family at an isomorphic source.** -/
def FactorFibre.ofUnitIso (F : FactorFibre.{t, w} k X X' X₀ X₀') (e : X₀ ≅ Y₀) :
    FactorFibre.{t, w} k X X' Y₀ X₀' where
  push := F.push
  γ := F.γ.comp (Ext.mk₀ (F.push.map e.hom)) (add_zero 1)
  gysin_bijective n := bijective_gysinClass_of_unitIso F.push rfl F.γ e.hom (F.gysin_bijective n)
  cls := F.cls

variable {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]

/-- **A fibre of the family of products at an isomorphic source.** -/
def ProductFibre.ofUnitIso {F : FactorFibre.{t, w} k X X' X₀ X₀'} {N N' : C₂}
    (P : ProductFibre.{t, w} k B B₀ F N N') (e : X₀ ≅ Y₀) :
    ProductFibre.{t, w} k B B₀ (F.ofUnitIso e) N N' where
  push := P.push
  exchange := P.exchange
  gysin_bijective n := by
    have h := bijective_gysinClass_of_unitIso P.push (rfl : 1 + n = _) _
      ((B₀.map e.hom).app N) (P.gysin_bijective n)
    refine Eq.mp (congrArg (fun γ => Function.Bijective
      (gysinClass P.push γ (N := (B₀.obj X₀').obj N') (m := n) rfl)) ?_) h
    have hn := congrArg (fun t => t.app N) (P.exchange.naturality e.hom)
    simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskeringRight_obj_map,
      Functor.whiskerRight_app] at hn
    simp only [FactorFibre.ofUnitIso, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Functor.flip_obj_map, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← hn]
  cls := P.cls
  carry := P.carry
  sign := P.sign

end LanglandsSatake

end
