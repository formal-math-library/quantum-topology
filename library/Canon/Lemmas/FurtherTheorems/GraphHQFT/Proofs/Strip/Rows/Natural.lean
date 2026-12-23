/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GCentre.EnhancedBraiding

/-!
# Strands behind faces

A strand whose colour is an object of the centre goes behind a face of the degree `g` by a morphism
of colours and the enhanced braiding, and by zero behind other faces. This is natural in morphisms
between the objects on homogeneous faces.

## Main results

* `FurtherTheorems.GraphHQFT.passBehind_natural`: the naturality.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} {S : BraidedGCrossed k G γ.GCentre}

open scoped Classical in
/-- **The way of a strand behind a face is natural** in morphisms of homogeneous objects on it. -/
theorem passBehind_natural (hS : IsGCentreConstruction γ S) {g : G} {V U : γ.GCentre}
    (ψ : V ⟶ (S.action.F g⁻¹).obj U) {p : G} {A B : C} (hA : γ.component p A)
    (hB : γ.component p B) (a : A ⟶ B) :
    a ▷ V.1 ≫ (if h : γ.component g B then B ◁ ψ.f ≫ (hS.enhancedBraiding h U).inv else 0) =
      (if h : γ.component g A then A ◁ ψ.f ≫ (hS.enhancedBraiding h U).inv else 0) ≫ U.1 ◁ a := by
  have h0 (h : g ≠ p) (h' : γ.component g A ∨ γ.component g B) : a = 0 :=
    h'.elim (fun h' => γ.eq_zero_of_ne h h' hB a) fun h' => γ.eq_zero_of_ne h.symm hA h' a
  by_cases h : g = p
  · cases h
    rw [dif_pos hA, dif_pos hB, ← whisker_exchange_assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (hS.enhancedBraiding_naturality_right hA hB a U).symm
  by_cases h' : γ.component g A ∨ γ.component g B
  · rw [h0 h h', MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, Limits.comp_zero]
  · rw [not_or] at h'
    rw [dif_neg h'.1, dif_neg h'.2, Limits.zero_comp, Limits.comp_zero]

end FurtherTheorems.GraphHQFT

end
