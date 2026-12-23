/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# The exchange read through a changed class of the fibre

Let every map at the second slice come with a map of the fibres at the first that exchanges the
readings of classes by a class `c₁`.  When a map `φ` of the fibre is inverted on classes, a map
exchanges them as well when they are read by `c₁` followed by `φ`.

## Main results

* `LanglandsSatake.exists_exchange_of_class_change`
-/

universe t v v₀ u u₀

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {T : Type u} [Category.{v} T] [Abelian T] [HasExt.{t} T] {D₀ : Type u₀}
  [Category.{v₀} D₀] [Abelian D₀] [HasExt.{t} D₀]
  (j : D₀ ⥤ T) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {OL L L' : T} {O₀ N N' P : D₀} (γ : Ext.{t} OL (j.obj O₀) 1)
  (hγ : ∀ n, Function.Bijective fun y : Ext.{t} O₀ N n =>
    γ.comp (y.mapExactFunctor j) (add_comm 1 n))
  (c₁ : Ext.{t} L (j.obj N) 1) (φ χ : N ⟶ N)
  (hχ : ∀ z : ∀ n, Ext.{t} O₀ N n, gradedPost (gradedPost z φ) χ = z)
  -- the relations of the classes of the second family and of the second slice
  (R' : ∀ n, Ext.{t} OL L' n → Ext.{t} O₀ N' n → Prop)
  (S : ∀ n, (Ext.{t} O₀ N' n) → Ext.{t} O₀ P n)
  (E : ∀ n, Ext.{t} OL L n → Ext.{t} OL L' n → Prop)

include hγ hχ in
/-- **An exchange read through a class is one read through the class followed by a map inverted on
classes.** -/
theorem exists_exchange_of_class_change (φ₀ : N ⟶ P)
    (h : ∀ (n : ℕ) (x : Ext.{t} OL L n), ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} O₀ N n) (y' : Ext.{t} O₀ N' n),
        x.comp c₁ rfl = γ.comp (y.mapExactFunctor j) (add_comm 1 n) → R' n x' y' →
          y.comp (Ext.mk₀ φ₀) (add_zero n) = S n y') ∧ E n x x') :
    ∃ φ₁ : N ⟶ P, ∀ (n : ℕ) (x : Ext.{t} OL L n), ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} O₀ N n) (y' : Ext.{t} O₀ N' n),
        x.comp (c₁.comp (Ext.mk₀ (j.map φ)) (add_zero 1)) rfl =
            γ.comp (y.mapExactFunctor j) (add_comm 1 n) → R' n x' y' →
          y.comp (Ext.mk₀ φ₁) (add_zero n) = S n y') ∧ E n x x' := by
  refine ⟨χ ≫ φ₀, fun n x => ?_⟩
  obtain ⟨x', hx', hE⟩ := h n x
  refine ⟨x', fun y y' hy hy' => ?_, hE⟩
  obtain ⟨z, hz⟩ := (hγ n).2 (x.comp c₁ rfl)
  have hyz : y = z.comp (Ext.mk₀ φ) (add_zero n) := (hγ n).1 (hy.symm.trans (by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← hz, Ext.comp_assoc_of_third_deg_zero]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]))
  have hinv : (z.comp (Ext.mk₀ φ) (add_zero n)).comp (Ext.mk₀ χ) (add_zero n) = z := by
    simpa [gradedPost] using congrFun (hχ (Pi.single n z)) n
  subst hyz
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hinv]
  exact hx' z y' hz.symm hy'

end LanglandsSatake
