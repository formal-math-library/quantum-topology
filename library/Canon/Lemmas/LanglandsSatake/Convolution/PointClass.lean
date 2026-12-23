/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.Homology.ExtInterchange

/-!
# The product of a class with the identities

For a bifunctor exact in each variable the product of a class with the identities is natural in
the second variable and commutes with classes there up to the sign of the degrees.  When products
of classes into its values are independent and the classes out of an object detect the maps of a
module, no endomorphism of the module is killed by it.

## Main results

* `LanglandsSatake.mapExactFunctor_flip_comp_signed`
* `LanglandsSatake.injective_comp_mapExactFunctor_flip`
-/

noncomputable section

universe t w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped TensorProduct

namespace LanglandsSatake

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁] [EnoughInjectives C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X X' : C₁} {p : ℕ} (a : Ext.{w₁} X X' p)

/-- The product of a class with the identities is natural. -/
theorem mapExactFunctor_flip_natural {Y Y' : C₂} (f : Y ⟶ Y') :
    (Ext.mk₀ ((B.obj X).map f)).comp (a.mapExactFunctor (B.flip.obj Y')) (zero_add p) =
      (a.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((B.obj X').map f)) (add_zero p) :=
  (ExtExternal.mapExactFunctor_naturality (B.flip.map f) a).symm

/-- **The product of a class with the identities commutes with classes up to sign.** -/
theorem mapExactFunctor_flip_comp_signed {Y Y' : C₂} {l q : ℕ} (z : Ext.{w₂} Y Y' l)
    (h : l + p = q) :
    (z.mapExactFunctor (B.obj X)).comp (a.mapExactFunctor (B.flip.obj Y')) h =
      ((-1 : ℤ) ^ (p * l)) •
        (a.mapExactFunctor (B.flip.obj Y)).comp (z.mapExactFunctor (B.obj X'))
          ((add_comm p l).trans h) := by
  rw [ExtExternal.interchange B ((add_comm p l).trans h) a z, smul_smul, ← mul_pow]
  simp

variable {k : Type t} [Field k] [Linear k C₁] [Linear k C₂] [Linear k D]
  [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k]

/-- Over a field a simple tensor with a non-zero factor vanishes only with the other. -/
theorem eq_zero_of_tmul_eq_zero {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {v : V} (hv : v ≠ 0) {x : W} (h : v ⊗ₜ[k] x = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k V v)
    (LinearMap.ker_toSpanSingleton k hv)
  have h1 : f v = 1 := by
    have e := LinearMap.congr_fun hf 1
    simpa using e
  have e := congrArg (fun z => TensorProduct.lid k W (f.rTensor W z)) h
  simpa [h1] using e

/-- **No endomorphism is killed by the product with a class**, when the composite `b · a` of the
class with a class out of `U` is not zero, products into the values are independent and the
classes out of `V` detect the endomorphisms. -/
theorem injective_comp_mapExactFunctor_flip {U : C₁} {V Y : C₂} {i r : ℕ} (b : Ext.{w₁} U X i)
    (hir : i + p = r) (hb : b.comp a hir ≠ 0)
    (hK : ∀ n, Function.Injective (ExtExternal.product (k := k) B X' V Y U n))
    (hfaith : ∀ f : Y ⟶ Y, (∀ (l : ℕ) (y : Ext.{w₂} V Y l),
      y.comp (Ext.mk₀ f) (add_zero l) = 0) → f = 0) :
    Function.Injective fun f : Y ⟶ Y =>
      (Ext.mk₀ ((B.obj X).map f)).comp (a.mapExactFunctor (B.flip.obj Y)) (zero_add p) := by
  intro f g hfg
  rw [← sub_eq_zero]
  refine hfaith _ fun l y => eq_zero_of_tmul_eq_zero (k := k) hb ?_
  classical
  refine (map_eq_zero_iff _ (DirectSum.of_injective (β := fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = r + l} =>
    Ext.{w₁} U X' pq.1.1 ⊗[k] Ext.{w₂} V Y pq.1.2) ⟨(r, l), rfl⟩)).1 ((hK (r + l)) ?_)
  refine ((ExtExternal.product_lof B U (r + l) ⟨(r, l), rfl⟩ _ _).trans ?_).trans (map_zero _).symm
  have h0 : (a.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((B.obj X').map (f - g)))
      (add_zero p) = 0 := by
    rw [← mapExactFunctor_flip_natural B a, Functor.map_sub, sub_eq_add_neg, Ext.mk₀_add,
      Ext.mk₀_neg, Ext.add_comp, Ext.neg_comp, ← sub_eq_add_neg, sub_eq_zero]
    exact hfg
  rw [ExtExternal.pairing_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ hir (rfl : p + l = p + l) (by omega),
    ← Ext.comp_assoc _ _ _ (rfl : p + l = p + l) (add_zero l) (by omega),
    ExtExternal.interchange B (rfl : p + l = p + l) a y]
  rw [ExtExternal.zsmul_comp, Ext.comp_assoc _ _ _ (add_comm l p) (add_zero p) (by omega),
    Ext.mapExactFunctor_mk₀, h0, Ext.comp_zero, smul_zero, Ext.comp_zero]

end LanglandsSatake

end
