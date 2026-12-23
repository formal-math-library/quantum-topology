/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalSymmetry
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction

/-!
# External products of classes along a transformation of the spaces

An exact functor on the products with a comparison natural in both factors, as the inverse image
along a product of maps or along the exchange of two factors, takes the external product of two
classes to the external product of their images. For the exchange this gives the sign rule.

## Main results

* `LanglandsSatake.mapExactFunctor_pairing`: images of products.
* `LanglandsSatake.mapExactFunctor_pairing_exchange`: the sign rule.
-/

universe t w₁ w₂ w₃ w₁' w₂' w₃' v₁ v₂ v₃ v₁' v₂' v₃' u₁ u₂ u₃ u₁' u₂' u₃'

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  {C₁' : Type u₁'} [Category.{v₁'} C₁'] [Abelian C₁'] [Linear k C₁'] [HasExt.{w₁'} C₁']
  {C₂' : Type u₂'} [Category.{v₂'} C₂'] [Abelian C₂'] [Linear k C₂'] [HasExt.{w₂'} C₂']
  {D' : Type u₃'} [Category.{v₃'} D'] [Abelian D'] [Linear k D'] [HasExt.{w₃'} D']
  [EnoughInjectives C₁'] [EnoughInjectives C₂']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₁' ⥤ C₂' ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (G : D' ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F₁ : C₁' ⥤ C₁) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  (F₂ : C₂' ⥤ C₂) [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  (θ : B' ⋙ (Functor.whiskeringRight C₂' D' D).obj G ⟶
    F₁ ⋙ B ⋙ (Functor.whiskeringLeft C₂' C₂ D).obj F₂)

/-- **Images of external products.** -/
theorem mapExactFunctor_pairing {X X' : C₁'} {Y Y' : C₂'} {p q n : ℕ} (h : p + q = n)
    (a : Ext.{w₁'} X X' p) (b : Ext.{w₂'} Y Y' q) :
    ((ExtExternal.pairing (k := k) B' h a b).mapExactFunctor G).comp
        (Ext.mk₀ ((θ.app X').app Y')) (add_zero n) =
      (Ext.mk₀ ((θ.app X).app Y)).comp (ExtExternal.pairing (k := k) B h (a.mapExactFunctor F₁)
        (b.mapExactFunctor F₂)) (zero_add n) := by
  have ha := ExtAction.mapExactFunctor_square (B'.flip.obj Y) G F₁ (B.flip.obj (F₂.obj Y))
    { app := fun W => (θ.app W).app Y
      naturality := fun _ _ f => congr_app (θ.naturality f) Y } a
  have hb := ExtAction.mapExactFunctor_square (B'.obj X') G F₂ (B.obj (F₁.obj X')) (θ.app X') b
  simp only [ExtExternal.pairing_apply, Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc _ _ _ h (add_zero q) (by omega)]
  refine (congrArg (fun z => Ext.comp _ z h) hb).trans ?_
  rw [← Ext.comp_assoc_of_second_deg_zero]
  refine (congrArg (fun z => Ext.comp z _ h) ha).trans ?_
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

variable [EnoughInjectives C₁] [EnoughInjectives C₂]
  (S₁ : C₁' ⥤ C₂) [S₁.Additive] [PreservesFiniteLimits S₁] [PreservesFiniteColimits S₁]
  (S₂ : C₂' ⥤ C₁) [S₂.Additive] [PreservesFiniteLimits S₂] [PreservesFiniteColimits S₂]
  (η : B' ⋙ (Functor.whiskeringRight C₂' D' D).obj G ⟶
    S₁ ⋙ B.flip ⋙ (Functor.whiskeringLeft C₂' C₁ D).obj S₂)

/-- **The sign rule.** An exact functor exchanging the two factors takes the product of `a` and `b`
to the product of their images in the other order, with the sign of the degrees. -/
theorem mapExactFunctor_pairing_exchange {X X' : C₁'} {Y Y' : C₂'} {p q n : ℕ} (h : p + q = n)
    (h' : q + p = n) (a : Ext.{w₁'} X X' p) (b : Ext.{w₂'} Y Y' q) :
    ((ExtExternal.pairing (k := k) B' h a b).mapExactFunctor G).comp
        (Ext.mk₀ ((η.app X').app Y')) (add_zero n) =
      (-1 : ℤ) ^ (q * p) • (Ext.mk₀ ((η.app X).app Y)).comp
        (ExtExternal.pairing (k := k) B h' (b.mapExactFunctor S₂) (a.mapExactFunctor S₁))
        (zero_add n) := by
  have : ∀ X, (B.flip.flip.obj X).Additive := fun X => inferInstanceAs (B.obj X).Additive
  have : ∀ X, (B.flip.flip.obj X).Linear k := fun X => inferInstanceAs ((B.obj X).Linear k)
  rw [ExtExternal.pairing_flip B h' h, mapExactFunctor_pairing B.flip B' G S₁ S₂ η h a b,
    ExtExternal.comp_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end LanglandsSatake

end
