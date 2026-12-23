/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# Twists by the parity of the degree

When an endomorphism `π` of `M` kills the classes of even degree and fixes those of odd degree,
following the classes of each degree `l` by `u l`, with `u` periodic of period two, is following
them all by one endomorphism. So the signs `(-1) ^ (n l)` of moved classes are absorbed.

## Main results

* `LanglandsSatake.exists_gradedPost_eq_of_periodic`
* `LanglandsSatake.exists_gradedPost_eq_sum_signed`
-/

noncomputable section

universe w v u

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {O M : C} {π : M ⟶ M}
  (hπ : ∀ (p : ℕ) (a : Ext.{w} O M p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  {N : C} (u : ℕ → (M ⟶ N)) (hu : ∀ l, u (l + 2) = u l)

include hπ hu in
/-- **Maps periodic in the degree are one map on classes**, given the projection to the odd
degrees. -/
theorem exists_gradedPost_eq_of_periodic :
    ∃ v : M ⟶ N, ∀ z : ∀ l, Ext.{w} O M l,
      (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)) = gradedPost z v := by
  refine ⟨u 0 + π ≫ (u 1 - u 0), fun z => funext fun l => ?_⟩
  have hl : u l = if Odd l then u 1 else u 0 := by
    induction l using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih _ => simp [hu, ih, parity_simps]
  rw [gradedPost, Ext.mk₀_add, Ext.comp_add, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_third_deg_zero, hπ, hl]
  by_cases hp : Odd l
  · rw [if_pos hp, if_pos hp, ← Ext.comp_add, ← Ext.mk₀_add, add_sub_cancel]
  · rw [if_neg hp, if_neg hp, Ext.zero_comp, add_zero]

include hπ hu in
/-- The map is bijective on classes when the periodic maps are in each degree. -/
theorem exists_gradedPost_eq_of_periodic_bijective (hbij : ∀ l, Function.Bijective
      fun a : Ext.{w} O M l => a.comp (Ext.mk₀ (u l)) (add_zero l)) :
    ∃ v : M ⟶ N, (∀ z : ∀ l, Ext.{w} O M l,
        (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)) = gradedPost z v) ∧
      Function.Bijective fun z : ∀ l, Ext.{w} O M l => gradedPost z v := by
  obtain ⟨v, hv⟩ := exists_gradedPost_eq_of_periodic hπ u hu
  refine ⟨v, hv, ?_⟩
  rw [← funext hv]
  exact Function.Bijective.piMap hbij

include hπ in
/-- **Signs of the degrees are absorbed**: a sum of maps with signs `(-1) ^ (n l)` on the classes
of degree `l` is one map on classes. -/
theorem exists_gradedPost_eq_sum_signed (s : Finset ℕ) (g : ℕ → (M ⟶ N)) :
    ∃ v : M ⟶ N, ∀ z : ∀ l, Ext.{w} O M l,
      (fun l => ∑ n ∈ s, ((-1 : ℤ) ^ (n * l)) • (z l).comp (Ext.mk₀ (g n)) (add_zero l)) =
        gradedPost z v := by
  obtain ⟨v, hv⟩ := exists_gradedPost_eq_of_periodic hπ
    (fun l => ∑ n ∈ s, ((-1 : ℤ) ^ (n * l)) • g n) fun l => by
      simp only [Nat.mul_add, pow_add, pow_mul' _ _ 2, neg_one_sq, one_pow, mul_one]
  refine ⟨v, fun z => ?_⟩
  rw [← hv z]
  funext l
  let L : (M ⟶ N) →+ Ext.{w} O N l := (Ext.bilinearComp _ M N l 0 l (add_zero l) (z l)).comp
    (Ext.addEquiv₀ (X := M) (Y := N)).symm.toAddMonoidHom
  exact ((map_sum L _ s).trans (Finset.sum_congr rfl fun n _ => map_zsmul L _ _)).symm

end LanglandsSatake
