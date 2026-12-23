/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.CouponBraid

/-!
# Coloured braids on two pages

The value of a coloured braid with coupons depends on the rows of labels and the colours on its page
alone.

## Main results

* `FurtherTheory.GraphHQFT.couponBraidHom_congr`: pages with the same labels and colours.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

universe w w' v u

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {V : ι → C} {κ κ' : Type*} {inputs outputs : κ → List (G × ι)}
  {inputs' outputs' : κ' → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
  (f' : ∀ c, rowObj S V (inputs' c) ⟶ rowObj S V (outputs' c))

/-- The morphism of a coupon or of a strand on a page. -/
def itemHom : ∀ a : κ ⊕ (G × ι),
    rowObj S V (Sum.elim inputs (fun a => [a]) a) ⟶ rowObj S V (Sum.elim outputs (fun a => [a]) a)
  | .inl c => f c
  | .inr _ => 𝟙 _

theorem pageHom_cons : ∀ (a : κ ⊕ (G × ι)) (r), pageHom f (a :: r) =
    (rowAppendIso S V _ (pageLabels inputs r)).hom ≫ (itemHom f a ⊗ₘ pageHom f r) ≫
      (rowAppendIso S V _ (pageLabels outputs r)).inv
  | .inl _, _ => rfl
  | .inr a, r => by
    have h : ∀ {X R T : C} (l : R ⟶ T), X ◁ l =
        (X ◁ (λ_ R).inv ≫ (α_ X (𝟙_ C) R).inv) ≫ (𝟙 (X ⊗ 𝟙_ C) ⊗ₘ l) ≫
          (α_ X (𝟙_ C) T).hom ≫ X ◁ (λ_ T).hom := by
      simp
    exact h _

/-- Coupons or strands on two pages with the same labels and the same colour. -/
def SameItem (a : κ ⊕ (G × ι)) (a' : κ' ⊕ (G × ι)) : Prop :=
  Sum.elim inputs (fun a => [a]) a = Sum.elim inputs' (fun a => [a]) a' ∧
    Sum.elim outputs (fun a => [a]) a = Sum.elim outputs' (fun a => [a]) a' ∧
      itemHom f a ≍ itemHom f' a'

variable {f f'}

theorem pageHom_heq : ∀ {page page'}, List.Forall₂ (SameItem f f') page page' →
    pageLabels inputs page = pageLabels inputs' page' ∧
      pageLabels outputs page = pageLabels outputs' page' ∧ pageHom f page ≍ pageHom f' page'
  | [], [], .nil => ⟨rfl, rfl, .rfl⟩
  | a :: r, a' :: r', .cons ⟨hi, ho, hf⟩ hr => by
    obtain ⟨hi', ho', hf'⟩ := pageHom_heq hr
    refine ⟨congrArg₂ (· ++ ·) hi hi', congrArg₂ (· ++ ·) ho ho', ?_⟩
    rw [pageHom_cons, pageHom_cons]
    have key : ∀ {A A' B B' s s' t t' : List (G × ι)} (_ : A = A') (_ : B = B') (_ : s = s')
        (_ : t = t') {m : rowObj S V A ⟶ rowObj S V B} {m' : rowObj S V A' ⟶ rowObj S V B'}
        (_ : m ≍ m') {p : rowObj S V s ⟶ rowObj S V t} {p' : rowObj S V s' ⟶ rowObj S V t'}
        (_ : p ≍ p'), (rowAppendIso S V A s).hom ≫ (m ⊗ₘ p) ≫ (rowAppendIso S V B t).inv ≍
          (rowAppendIso S V A' s').hom ≫ (m' ⊗ₘ p') ≫ (rowAppendIso S V B' t').inv := by
      rintro A _ B _ s _ t _ rfl rfl rfl rfl m _ rfl p _ rfl
      rfl
    exact key hi ho hi' ho' hf hf'

/-- Two pages with the same labels and the same colours have the same coloured braid. -/
theorem couponBraidHom_congr {d : ι → G} (hV : ∀ a, S.grading.component (d a) (V a)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) {page page'} (h : List.Forall₂ (SameItem f f') page page')
    (label : Fin n → G × ι) (h₁ h₂ h₃ h₄) :
    couponBraidHom hV f w page label h₁ h₂ = couponBraidHom hV f' w page' label h₃ h₄ := by
  obtain ⟨hi, ho, hf⟩ := pageHom_heq h
  have key : ∀ {l s s' t t' : List (G × ι)} (hs : s = l) (hs' : s' = l) (_ : t = t')
      (ht : wordRow d w t = l) (ht' : wordRow d w t' = l) {p : rowObj S V s ⟶ rowObj S V t}
      {p' : rowObj S V s' ⟶ rowObj S V t'} (_ : p ≍ p'),
      eqToHom (congrArg (rowObj S V) hs.symm) ≫ p ≫ wordHom S d V hV w t ≫
          eqToHom (congrArg (rowObj S V) ht) =
        eqToHom (congrArg (rowObj S V) hs'.symm) ≫ p' ≫ wordHom S d V hV w t' ≫
          eqToHom (congrArg (rowObj S V) ht') := by
    rintro l _ _ t _ rfl rfl rfl _ _ p _ rfl
    rfl
  exact key h₁ h₃ ho h₂ h₄ hf

end FurtherTheory.GraphHQFT
