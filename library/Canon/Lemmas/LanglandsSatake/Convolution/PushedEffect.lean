/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionFormula

/-!
# Natural classes on pushed classes

Natural classes `τ M : P (H M) ⟶ I M` of even degree that commute with the classes of short exact
sequences move a class pushed from `O`, the product of a class `γ` into `H O` and of `H z`, to one
fixed class followed by `I z`, also after a transformation of `I` moving that class to `b₀`.

## Main results

* `LanglandsSatake.mapExactFunctor_pushed_comp`
-/

noncomputable section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B] [EnoughInjectives B]
  {V : Type u₂} [Category.{v₂} V] [Abelian V] [HasExt.{w₂} V]
  {W : Type u₁} [Category.{v₁} W] [Abelian W] [HasExt.{w₁} W]
  (P : W ⥤ V) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (H : B ⥤ W) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (I : B ⥤ V) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]

/-- **Natural classes of even degree on pushed classes**, followed by a transformation. -/
theorem mapExactFunctor_pushed_comp {d : ℕ} (hd : Even d)
    (τ : ∀ M, Ext.{w₂} (P.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : B} (f : M ⟶ N), (Ext.mk₀ (P.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {S : ShortComplex B} (hS : S.ShortExact),
      ((hS.extClass.mapExactFunctor H).mapExactFunctor P).comp (τ S.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor I) rfl)
    (η : I ⟶ I) {OW : W} {O : B} {e d' : ℕ} (γ : Ext.{w₁} OW (H.obj O) e) (he : e + d = d')
    (b₀ : Ext.{w₂} (P.obj OW) (I.obj O) d')
    (hb : ((γ.mapExactFunctor P).comp (τ O) he).comp (Ext.mk₀ (η.app O)) (add_zero d') = b₀)
    {M : B} {l m p : ℕ} (z : Ext.{w} O M l) (hm : e + l = m) (hp : m + d = p) :
    ((γ.comp (z.mapExactFunctor H) hm).mapExactFunctor P).comp
        ((τ M).comp (Ext.mk₀ (η.app M)) (add_zero d)) hp =
      b₀.comp (z.mapExactFunctor I) (show d' + l = p by omega) := by
  have : PreservesFiniteLimits (H ⋙ P) := comp_preservesFiniteLimits H P
  have : PreservesFiniteColimits (H ⋙ P) := comp_preservesFiniteColimits H P
  have hz : ((z.mapExactFunctor H).mapExactFunctor P).comp (τ M) (rfl : l + d = l + d) =
      (τ O).comp (z.mapExactFunctor I) (add_comm d l) := by
    rw [← ExtAction.mapExactFunctor_comp_functor H P,
      comp_commutes_signed (H ⋙ P) I τ hτ
        (fun hS => by rw [ExtAction.mapExactFunctor_comp_functor H P]; exact hτs hS) z rfl,
      (hd.mul_right l).neg_one_pow, one_smul]
  rw [← hb, Ext.mapExactFunctor_comp, Ext.comp_assoc _ _ _ hm (rfl : l + (d + 0) = _) (by omega),
    ← Ext.comp_assoc _ _ _ (rfl : l + d = l + d) (add_zero d) (by omega), hz,
    Ext.comp_assoc _ _ _ (add_comm d l) (add_zero l) (by omega),
    ExtExternal.mapExactFunctor_naturality η z]
  rw [Ext.comp_assoc _ _ _ (add_zero d') (zero_add l) (by omega),
    Ext.comp_assoc _ _ _ he (add_comm d l) (by omega)]

end LanglandsSatake

end
