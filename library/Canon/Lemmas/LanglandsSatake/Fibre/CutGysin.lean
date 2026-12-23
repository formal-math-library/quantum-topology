/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutClassAbstract
import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass

/-!
# Gysin maps of cuts

Let the modules of a fibre go to those of the family by inverse image `P` along a retraction
followed by the target `C` of a cut. The cut of the unit gives a class whose Gysin map of `y` is,
up to sign, the inverse image of `y` followed by the cut. So it is bijective when the inverse
image and following by the cut are.

## Main results

* `LanglandsSatake.gysinClass_cutClass`: the Gysin map is inverse image followed by the cut.
* `LanglandsSatake.bijective_gysinClass_cutClass`: its bijectivity.
* `LanglandsSatake.bijective_comp_cutClass_iso`: following by a cut and an isomorphism.
-/

universe w w' v v' u u'

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

variable {M : Type u} [Category.{v} M] [Abelian M] [HasExt.{w} M] {P₁ P₂ C : M ⥤ M}
  {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 M} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ C)

/-- Following by a cut and an isomorphism is bijective when following by the cut is. -/
theorem bijective_comp_cutClass_iso {O K D : M} (φ : C.obj K ≅ D) {n : ℕ}
    (h : Function.Bijective fun x : Ext.{w} O K n => x.comp (cutClass hP π K) rfl) :
    Function.Bijective fun x : Ext.{w} O K n =>
      x.comp ((cutClass hP π K).comp (Ext.mk₀ φ.hom) (add_zero 1)) rfl := by
  let e : Ext.{w} O (C.obj K) (n + 1) ≃ Ext.{w} O D (n + 1) :=
    { toFun := fun y => y.comp (Ext.mk₀ φ.hom) (add_zero (n + 1))
      invFun := fun y => y.comp (Ext.mk₀ φ.inv) (add_zero (n + 1))
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_)) (e.bijective.comp h)
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

variable {A : Type u'} [Category.{v'} A] [Abelian A] [EnoughInjectives A] [HasExt.{w'} A]
  (F : A ⥤ M) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [P₁.Additive] [P₂.Additive] [PreservesFiniteLimits P₁] [PreservesFiniteLimits P₂]
  [PreservesFiniteColimits P₁] [PreservesFiniteColimits P₂] [(F ⋙ C).Additive]
  [PreservesFiniteLimits (F ⋙ C)] [PreservesFiniteColimits (F ⋙ C)]
  {O : M} {O₀ : A} (u : O ⟶ F.obj O₀)

/-- **The Gysin map of the cut of the unit** is, up to sign, inverse image followed by the cut. -/
theorem gysinClass_cutClass {N : A} {m : ℕ} (y : Ext.{w'} O₀ N m) :
    gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (add_comm 1 m) y =
      (-1 : ℤ) ^ m • ((Ext.mk₀ u).comp (y.mapExactFunctor F) (zero_add m)).comp
        (cutClass hP π (F.obj N)) rfl := by
  rw [gysinClass, Ext.comp_assoc (Ext.mk₀ u) _ _ (zero_add 1) (add_comm 1 m) (by omega)]
  refine (congrArg (fun q => (Ext.mk₀ u).comp q (zero_add (m + 1)))
    (cutClass_mapExactFunctor_comp hP π F y)).trans ?_
  rw [ExtExternal.comp_zsmul, Ext.comp_assoc (Ext.mk₀ u) _ _ (zero_add m) rfl (by omega)]

/-- **The Gysin map of a cut is bijective** when inverse image and following by the cut are. -/
theorem bijective_gysinClass_cutClass {N : A} {m : ℕ}
    (hF : Function.Bijective fun y : Ext.{w'} O₀ N m =>
      (Ext.mk₀ u).comp (y.mapExactFunctor F) (zero_add m))
    (hcut : Function.Bijective fun x : Ext.{w} O (F.obj N) m =>
      x.comp (cutClass hP π (F.obj N)) rfl) :
    Function.Bijective
      (gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (N := N) (m := m) rfl) := by
  let c : ℤˣ := (-1) ^ m
  have he : ((gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (N := N) (m := m) (add_comm 1 m)) :
        Ext.{w'} O₀ N m → Ext.{w} O ((F ⋙ C).obj N) (m + 1)) =
      (fun x => c • x) ∘ (fun x : Ext.{w} O (F.obj N) m =>
        x.comp (cutClass hP π (F.obj N)) rfl) ∘
          fun y => (Ext.mk₀ u).comp (y.mapExactFunctor F) (zero_add m) := funext fun y => by
    rw [Function.comp_apply, Function.comp_apply, gysinClass_cutClass, Units.smul_def]
    simp [c]
  have hb : Function.Bijective
      (gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (N := N) (m := m) (add_comm 1 m)) := by
    rw [he]
    exact (MulAction.bijective c).comp (hcut.comp hF)
  revert hb
  suffices ∀ (l : ℕ) (h : 1 + m = l), Function.Bijective
      (gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (N := N) (m := m) h) → Function.Bijective
      (gysinClass (F ⋙ C) ((Ext.mk₀ u).comp (cutClass hP π (F.obj O₀)) (zero_add 1))
        (N := N) (m := m) rfl) from this _ _
  rintro _ rfl hb
  exact hb

end LanglandsSatake

end
