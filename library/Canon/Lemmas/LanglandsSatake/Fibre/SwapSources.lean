/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FibreClass

/-!
# The sources of two fibres exchanged by an automorphism of the family

Let `τ` move the class of the source of one fibre to that of a moved fibre, through a comparison
`δ`.  When following these classes by maps of the fibre is bijective, the source of the first fibre
is that of the second by exactly one isomorphism that carries the class to the moved one.

## Main results

* `LanglandsSatake.bijective_moved_class`: following the moved class is bijective.
* `LanglandsSatake.exists_iso_source`: the isomorphism of the sources.
-/

noncomputable section

universe w w₀' v v₀ v₀' u u₀ u₀'

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {T : Type u} [Category.{v} T] [Abelian T] [HasExt.{w} T]
  (τ : T ⥤ T) [τ.Additive] [PreservesFiniteLimits τ] [PreservesFiniteColimits τ]
  {D : Type u₀} [Category.{v₀} D] {D' : Type u₀'} [Category.{v₀'} D']
  (j : D ⥤ T) (j' : D' ⥤ T) (S : D' ⥤ D) {O : T} (θ : O ⟶ τ.obj O) {O₀ : D} {O₀' : D'} {d : ℕ}
  (g' : Ext.{w} O (j'.obj O₀') d) (δ : τ.obj (j'.obj O₀') ⟶ j.obj (S.obj O₀'))

/-- **Following the moved class is bijective** where following the class is and `τ` is bijective on
classes out of the functions. -/
theorem bijective_moved_class {M : D'} (γ : τ.obj (j'.obj M) ≅ j.obj (S.obj M))
    (hsq : ∀ f : O₀' ⟶ M, τ.map (j'.map f) ≫ γ.hom = δ ≫ j.map (S.map f))
    (hθ : Function.Bijective fun x : Ext.{w} O (j'.obj M) d =>
      (Ext.mk₀ θ).comp (x.mapExactFunctor τ) (zero_add d))
    (hg : Function.Bijective fun f : O₀' ⟶ M => g'.comp (Ext.mk₀ (j'.map f)) (add_zero d))
    (hS : Function.Bijective (S.map : (O₀' ⟶ M) → _)) :
    Function.Bijective fun f : S.obj O₀' ⟶ S.obj M =>
      (((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ) (add_zero d)).comp
        (Ext.mk₀ (j.map f)) (add_zero d) := by
  let e : Ext.{w} O (τ.obj (j'.obj M)) d ≃ Ext.{w} O (j.obj (S.obj M)) d :=
    { toFun := fun x => x.comp (Ext.mk₀ γ.hom) (add_zero d)
      invFun := fun x => x.comp (Ext.mk₀ γ.inv) (add_zero d)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine (Function.Bijective.of_comp_iff _ hS).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp (e.bijective.comp (hθ.comp hg))
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hsq]

variable (g : Ext.{w} O (j.obj O₀) d)

/-- **The isomorphism of the sources** that carries the class to the moved one. -/
theorem exists_iso_source (e : O₀ ≅ S.obj O₀')
    (hb : Function.Bijective fun f : O₀ ⟶ S.obj O₀' => g.comp (Ext.mk₀ (j.map f)) (add_zero d))
    (hb' : Function.Bijective fun f : S.obj O₀' ⟶ S.obj O₀' =>
      (((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ) (add_zero d)).comp
        (Ext.mk₀ (j.map f)) (add_zero d)) :
    ∃ v : O₀ ≅ S.obj O₀',
      ((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ) (add_zero d) =
        g.comp (Ext.mk₀ (j.map v.hom)) (add_zero d) := by
  obtain ⟨v, hv⟩ := hb.2
    (((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ) (add_zero d))
  obtain ⟨r, hr⟩ := hb'.2 (g.comp (Ext.mk₀ (j.map e.hom)) (add_zero d))
  dsimp only at hv hr
  have h₁ : v ≫ r = e.hom := hb.1 (by
    dsimp only
    rw [← hr, ← hv, j.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero])
  have h₂ : r ≫ e.inv ≫ v = 𝟙 _ := hb'.1 (by
    dsimp only
    rw [j.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hr,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← j.map_comp, e.hom_inv_id_assoc, hv,
      j.map_id, Ext.comp_mk₀_id])
  refine ⟨⟨v, r ≫ e.inv, ?_, ?_⟩, hv.symm⟩
  · rw [← Category.assoc, h₁, e.hom_inv_id]
  · rw [Category.assoc, h₂]

end LanglandsSatake

end
