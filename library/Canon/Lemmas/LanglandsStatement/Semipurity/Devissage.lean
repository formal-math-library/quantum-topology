/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.Devissage
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Vanishing with supports along composition series

Extension by zero is exact, so vanishing of extensions with supports in a given degree passes to
extensions of modules, and holds for a holonomic module once it holds for its simple subquotients.

## Main results

* `Semipurity.subsingleton_ext_extendByZero_of_shortExact`.
* `Semipurity.subsingleton_ext_extendByZero_of_simple`.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement SheafOfModules

noncomputable section

namespace Semipurity

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z : Set X.left}
  (hZ : IsLocallyClosed Z) (O : SheafOfModules.{u} (differentialOperatorSheaf X)) (q : ℕ)

/-- Vanishing with supports passes to extensions. -/
theorem subsingleton_ext_extendByZero_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (h₁ : Subsingleton (Ext.{u} ((extendByZero hZ).obj S.X₁) O q))
    (h₃ : Subsingleton (Ext.{u} ((extendByZero hZ).obj S.X₃) O q)) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj S.X₂) O q) :=
  subsingleton_of_forall_eq 0 fun α => by
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₂ (shortExact_map_extendByZero hZ hS) O α
      (h₁.elim _ _)
    exact (congrArg (fun b => (Ext.mk₀ _).comp b (zero_add q)) (h₃.elim β 0)).trans
      (Ext.comp_zero _ _ _ _ _)

variable [CharZero k] [Smooth X.hom] [CompactSpace X.left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Vanishing with supports holds for a holonomic module once it does for its simple
subquotients.** -/
theorem subsingleton_ext_extendByZero_of_simple (hM : IsHolonomicDModule M)
    (h : ∀ (E T : SheafOfModules.{u} (differentialOperatorSheaf X)) (π : M ⟶ E) (t : T ⟶ E),
      Epi π → Mono t → IsHolonomicDModule E → IsHolonomicDModule T → IsSimpleDModule T →
        Subsingleton (Ext.{u} ((extendByZero hZ).obj T) O q)) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) O q) :=
  hM.devissage (p := fun M => Subsingleton (Ext.{u} ((extendByZero hZ).obj M) O q))
    (fun E hE => subsingleton_of_forall_eq 0 fun α => by
      rw [← Ext.mk₀_id_comp α,
        (((extendByZero hZ).map_isZero hE)).eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp])
    (fun _ hS h₁ h₃ => subsingleton_ext_extendByZero_of_shortExact hZ O q hS h₁ h₃) h

end Semipurity
