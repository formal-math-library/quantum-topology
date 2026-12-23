import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Squares on 1-morphisms isomorphic to identities

A square between two 1-morphisms isomorphic to identities is an identity square under given
isomorphisms when it reduces to the unitors.

## Main results

* `HigherFusion.IsIdSquare.paste`, `HigherFusion.IsIdSquare.map`: identity squares are closed
  under pasting and pseudofunctors.
* `HigherFusion.IsIdSquare.natural`: two identity squares on the same 1-morphisms differ by the
  comparison of the isomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- The square `n` becomes the unitors under the isomorphisms of `t` and `t'` with identities. -/
def IsIdSquare {a b : Q} {f : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b} (n : f ≫ t' ⟶ t ≫ f)
    (u : t ≅ 𝟙 a) (u' : t' ≅ 𝟙 b) : Prop :=
  n ≫ u.hom ▷ f ≫ (λ_ f).hom = f ◁ u'.hom ≫ (ρ_ f).hom

namespace IsIdSquare

variable {a b : Q} {f : a ⟶ b}

/-- The identity square. -/
theorem refl (f : a ⟶ b) :
    IsIdSquare ((ρ_ f).hom ≫ (λ_ f).inv) (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) := by
  simp [IsIdSquare]

/-- Identity squares paste. -/
theorem paste {t t₂ : a ⟶ a} {t' t₂' : b ⟶ b} {n : f ≫ t' ≅ t ≫ f} {n₂ : f ≫ t₂' ≅ t₂ ≫ f}
    {u : t ≅ 𝟙 a} {u₂ : t₂ ≅ 𝟙 a} {u' : t' ≅ 𝟙 b} {u₂' : t₂' ≅ 𝟙 b}
    (h : IsIdSquare n.hom u u') (h₂ : IsIdSquare n₂.hom u₂ u₂') :
    IsIdSquare (pasteNat n n₂).hom (whiskerRightIso u t₂ ≪≫ λ_ t₂ ≪≫ u₂)
      (whiskerRightIso u' t₂' ≪≫ λ_ t₂' ≪≫ u₂') := by
  unfold IsIdSquare at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, pasteNat, Iso.symm_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ n.hom ▷ t₂' ⊗≫ (t ◁ n₂.hom ≫ u.hom ▷ (t₂ ≫ f)) ⊗≫ u₂.hom ▷ f ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (n.hom ≫ u.hom ▷ f ≫ (λ_ f).hom) ▷ t₂' ⊗≫
          (n₂.hom ≫ u₂.hom ▷ f ≫ (λ_ f).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [h, h₂]; bicategory

/-- Pseudofunctors carry identity squares to identity squares. -/
theorem map {P : Type u₂} [Bicategory.{w₂, v₂} P] (K : P ⥤ᵖ Q) {p q : P} {g : p ⟶ q}
    {s : p ⟶ p} {s' : q ⟶ q} {n : g ≫ s' ≅ s ≫ g} {u : s ≅ 𝟙 p} {u' : s' ≅ 𝟙 q}
    (h : IsIdSquare n.hom u u') :
    IsIdSquare (K.mapSquare n).hom (K.map₂Iso u ≪≫ K.mapId p) (K.map₂Iso u' ≪≫ K.mapId q) := by
  unfold IsIdSquare at *
  have h₂ := congrArg K.map₂ h
  simp only [PrelaxFunctor.map₂_comp, K.map₂_whisker_right, K.map₂_whisker_left,
    K.map₂_left_unitor, K.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at h₂
  rw [← cancel_epi (K.mapComp g s').hom]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
  exact h₂

/-- Two identity squares on the same 1-morphism differ by the comparison of the isomorphisms. -/
theorem natural {t t₂ : a ⟶ a} {t' t₂' : b ⟶ b} {n : f ≫ t' ⟶ t ≫ f} {n₂ : f ≫ t₂' ⟶ t₂ ≫ f}
    {u : t ≅ 𝟙 a} {u₂ : t₂ ≅ 𝟙 a} {u' : t' ≅ 𝟙 b} {u₂' : t₂' ≅ 𝟙 b}
    (h : IsIdSquare n u u') (h₂ : IsIdSquare n₂ u₂ u₂') :
    f ◁ (u' ≪≫ u₂'.symm).hom ≫ n₂ = n ≫ (u ≪≫ u₂.symm).hom ▷ f := by
  unfold IsIdSquare at *
  rw [← cancel_mono (whiskerRightIso u₂ f ≪≫ λ_ f).hom]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [h₂, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

end IsIdSquare

end HigherFusion
