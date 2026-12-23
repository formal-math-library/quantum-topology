/-
Isomorphisms between dual objects whose evaluations agree.
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Isomorphisms between dual objects

In a pivotal category an isomorphism `w : V ≅ Wᘁ` determines an isomorphism `w' : W ≅ Vᘁ` for
which the evaluation of `V` and the other evaluation of `W` give one pairing of `W` with `V`.

## Main results

* `FurtherTheory.familyIso_iff`: the pairings agree exactly when `w'` is the mate of `w`.
* `FurtherTheory.familyIso_symm`: then so do those of `V` with `W`.
* `FurtherTheory.existsUnique_familyIso`: there is exactly one `w'`.
* `FurtherTheory.exists_symmetric_choice`: choices for ordered pairs that fit their reverses.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The pairings of two dual objects agree when one isomorphism is the mate of the other. -/
theorem familyIso_iff {V W : C} (w : V ≅ (Wᘁ : C)) (w' : W ≅ (Vᘁ : C)) :
    w'.hom ▷ V ≫ ε_ V (Vᘁ : C) =
        W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
          ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) ↔
      w'.hom = (PivotalCategoryB.pivotalIso W).hom ≫ rightAdjointMate w.hom := by
  have key : ((PivotalCategoryB.pivotalIso W).hom ≫ rightAdjointMate w.hom) ▷ V ≫
      ε_ V (Vᘁ : C) = W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
        ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      whisker_exchange_assoc]
  refine ⟨fun h => ?_, fun h => by rw [h, key]⟩
  have := congrArg (tensorRightHomEquiv W V (Vᘁ : C) (𝟙_ C)) (h.trans key.symm)
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at this
  exact (cancel_mono _).1 this

/-- The relation is symmetric. -/
theorem familyIso_symm {V W : C} {w : V ≅ (Wᘁ : C)} {w' : W ≅ (Vᘁ : C)}
    (h : w'.hom ▷ V ≫ ε_ V (Vᘁ : C) =
      W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
        ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C)) :
    w.hom ▷ W ≫ ε_ W (Wᘁ : C) =
      V ◁ w'.hom ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫
        ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
  rw [familyIso_iff] at h ⊢
  rw [h, comp_rightAdjointMate, ← Category.assoc, ← PivotalCategoryB.pivotalIso_naturality,
    Category.assoc, PivotalCategoryB.pivotalIso_rightDual_hom_comp, Category.comp_id]

/-- Every isomorphism `V ≅ Wᘁ` has exactly one isomorphism `W ≅ Vᘁ` with the same pairing. -/
theorem existsUnique_familyIso {V W : C} (w : V ≅ (Wᘁ : C)) :
    ∃! w' : W ≅ (Vᘁ : C), w'.hom ▷ V ≫ ε_ V (Vᘁ : C) =
      W ◁ w.hom ≫ (PivotalCategoryB.pivotalIso W).hom ▷ (Wᘁ : C) ≫
        ε_ (Wᘁ : C) ((Wᘁ : C)ᘁ : C) := by
  have : IsIso (rightAdjointMate w.hom) :=
    ⟨⟨rightAdjointMate w.inv, by rw [← comp_rightAdjointMate, w.inv_hom_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, w.hom_inv_id, rightAdjointMate_id]⟩⟩
  exact ⟨PivotalCategoryB.pivotalIso W ≪≫ asIso (rightAdjointMate w.hom),
    (familyIso_iff _ _).2 rfl, fun w' h => Iso.ext (((familyIso_iff _ _).1 h).trans rfl)⟩

/-- Choices for ordered pairs can be made so that those for `(a, b)` and `(b, a)` fit together, and
so that the one for `(a, a)` fits itself if one does. -/
theorem exists_symmetric_choice {α : Type*} {r : α → α → Prop} {T : α → α → Type*}
    (P : ∀ a b, T a b → T b a → Prop) (hP : ∀ a b s t, P a b s t → P b a t s)
    (h : ∀ a b, r a b → ∃ s t, P a b s t) :
    ∃ f : ∀ a b, r a b → T a b, ∀ a b (h₁ : r a b) (h₂ : r b a),
      (a = b → ∃ s, P a a s s) → P a b (f a b h₁) (f b a h₂) := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  have key (a b : α) (hab : r a b) : ∃ p : T a b × T b a, P a b p.1 p.2 ∧
      (a = b → (∃ s, P a a s s) → p.1 ≍ p.2) := by
    obtain ⟨s, t, hst⟩ := h a b hab
    by_cases hs : a = b ∧ ∃ s, P a a s s
    · obtain ⟨rfl, s, hs⟩ := hs
      exact ⟨(s, s), hs, fun _ _ => HEq.rfl⟩
    · exact ⟨(s, t), hst, fun e h => absurd ⟨e, h⟩ hs⟩
  choose p hp hself using key
  refine ⟨fun a b h₁ => if h₂ : b < a ∧ r b a then (p b a h₂.2).2 else (p a b h₁).1,
    fun a b h₁ h₂ hab => ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simpa [hlt, hlt.not_gt, h₁] using hp a b h₁
  · have := hp a a h₁
    rw [← eq_of_heq (hself a a h₁ rfl (hab rfl))] at this
    simpa using this
  · simpa [hgt, hgt.not_gt, h₂] using hP _ _ _ _ (hp b a h₂)

end FurtherTheory
