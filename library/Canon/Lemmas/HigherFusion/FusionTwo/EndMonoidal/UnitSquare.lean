import Canon.Lemmas.HigherFusion.FusionTwo.Module.IdentitySquare

/-!
# Unit squares

A square `n : u ≫ t' ⟶ t ≫ w` on 1-morphisms `t`, `t'` isomorphic to identities is a unit square
along `κ : u ⟶ w` when the isomorphisms carry it to `κ`.

## Main results

* `HigherFusion.IsUnitSquare.paste`, `HigherFusion.IsUnitSquare.map`: unit squares are closed under
  pasting and pseudofunctors.
* `HigherFusion.IsUnitSquare.natural`: two unit squares along the same 2-morphism differ by the
  comparison of the isomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- The square `n` becomes `κ` under the isomorphisms of `t` and `t'` with identities. -/
def IsUnitSquare {a b : Q} {u w : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b} (n : u ≫ t' ⟶ t ≫ w)
    (κ : u ⟶ w) (e : t ≅ 𝟙 a) (e' : t' ≅ 𝟙 b) : Prop :=
  n ≫ e.hom ▷ w ≫ (λ_ w).hom = u ◁ e'.hom ≫ (ρ_ u).hom ≫ κ

namespace IsUnitSquare

variable {a b : Q} {u v w : a ⟶ b}

/-- The unitors around a 2-morphism form a unit square along it. -/
theorem mk (κ : u ⟶ w) :
    IsUnitSquare ((ρ_ u).hom ≫ κ ≫ (λ_ w).inv) κ (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) := by
  simp [IsUnitSquare]

/-- The identity square. -/
theorem refl (f : a ⟶ b) :
    IsUnitSquare ((ρ_ f).hom ≫ (λ_ f).inv) (𝟙 f) (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) := by
  simp [IsUnitSquare]

/-- An identity square is a unit square along the identity. -/
theorem of_isIdSquare {t : a ⟶ a} {t' : b ⟶ b} {n : u ≫ t' ⟶ t ≫ u} {e : t ≅ 𝟙 a} {e' : t' ≅ 𝟙 b}
    (h : IsIdSquare n e e') : IsUnitSquare n (𝟙 u) e e' := by
  simpa [IsUnitSquare, IsIdSquare] using h

/-- A square equal to a unit square is one, along an equal 2-morphism. -/
theorem of_eq {t : a ⟶ a} {t' : b ⟶ b} {n m : u ≫ t' ⟶ t ≫ w} {κ κ' : u ⟶ w} {e : t ≅ 𝟙 a}
    {e' : t' ≅ 𝟙 b} (h : IsUnitSquare n κ e e') (hn : m = n) (hκ : κ = κ') :
    IsUnitSquare m κ' e e' :=
  hn ▸ hκ ▸ h

/-- Only the underlying 2-morphisms of the isomorphisms and the 2-morphism matter. -/
theorem congr {t : a ⟶ a} {t' : b ⟶ b} {n : u ≫ t' ⟶ t ≫ w} {κ κ₁ : u ⟶ w} {e e₁ : t ≅ 𝟙 a}
    {e' e₁' : t' ≅ 𝟙 b} (h : IsUnitSquare n κ e e') (hκ : κ = κ₁) (he : e.hom = e₁.hom)
    (he' : e'.hom = e₁'.hom) : IsUnitSquare n κ₁ e₁ e₁' :=
  Iso.ext he ▸ Iso.ext he' ▸ hκ ▸ h

/-- A whiskered 2-morphism followed by the unitors is a unit square along it. -/
theorem mk_whiskerRight (κ : u ⟶ w) :
    IsUnitSquare (κ ▷ 𝟙 b ≫ (ρ_ w).hom ≫ (λ_ w).inv) κ (Iso.refl (𝟙 a)) (Iso.refl (𝟙 b)) := by
  simp [IsUnitSquare]

/-- Unit squares paste. -/
theorem paste {t t₂ : a ⟶ a} {t' t₂' : b ⟶ b} {n : u ≫ t' ≅ t ≫ v} {n₂ : v ≫ t₂' ≅ t₂ ≫ w}
    {κ : u ⟶ v} {κ₂ : v ⟶ w} {e : t ≅ 𝟙 a} {e₂ : t₂ ≅ 𝟙 a} {e' : t' ≅ 𝟙 b} {e₂' : t₂' ≅ 𝟙 b}
    (h : IsUnitSquare n.hom κ e e') (h₂ : IsUnitSquare n₂.hom κ₂ e₂ e₂') :
    IsUnitSquare (pasteNat n n₂).hom (κ ≫ κ₂) (whiskerRightIso e t₂ ≪≫ λ_ t₂ ≪≫ e₂)
      (whiskerRightIso e' t₂' ≪≫ λ_ t₂' ≪≫ e₂') := by
  unfold IsUnitSquare at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, pasteNat, Iso.symm_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ n.hom ▷ t₂' ⊗≫ (t ◁ n₂.hom ≫ e.hom ▷ (t₂ ≫ w)) ⊗≫ e₂.hom ▷ w ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (n.hom ≫ e.hom ▷ v ≫ (λ_ v).hom) ▷ t₂' ⊗≫
          (n₂.hom ≫ e₂.hom ▷ w ≫ (λ_ w).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ e'.hom ▷ t₂' ⊗≫ (κ ▷ t₂' ≫ v ◁ e₂'.hom) ⊗≫ κ₂ ⊗≫ 𝟙 _ := by
      rw [h, h₂]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- Two unit squares along the same 2-morphism differ by the comparison of the isomorphisms. -/
theorem natural {t t₂ : a ⟶ a} {t' t₂' : b ⟶ b} {n : u ≫ t' ⟶ t ≫ w} {n₂ : u ≫ t₂' ⟶ t₂ ≫ w}
    {κ : u ⟶ w} {e : t ≅ 𝟙 a} {e₂ : t₂ ≅ 𝟙 a} {e' : t' ≅ 𝟙 b} {e₂' : t₂' ≅ 𝟙 b}
    (h : IsUnitSquare n κ e e') (h₂ : IsUnitSquare n₂ κ e₂ e₂') :
    u ◁ (e' ≪≫ e₂'.symm).hom ≫ n₂ = n ≫ (e ≪≫ e₂.symm).hom ▷ w := by
  unfold IsUnitSquare at *
  rw [← cancel_mono (whiskerRightIso e₂ w ≪≫ λ_ w).hom]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [h₂, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

/-- Pseudofunctors carry unit squares to unit squares. -/
theorem map {P : Type u₂} [Bicategory.{w₂, v₂} P] (K : P ⥤ᵖ Q) {p q : P} {g g' : p ⟶ q}
    {s : p ⟶ p} {s' : q ⟶ q} {n : g ≫ s' ≅ s ≫ g'} {κ : g ⟶ g'} {e : s ≅ 𝟙 p} {e' : s' ≅ 𝟙 q}
    (h : IsUnitSquare n.hom κ e e') :
    IsUnitSquare (K.mapSquare n).hom (K.map₂ κ) (K.map₂Iso e ≪≫ K.mapId p)
      (K.map₂Iso e' ≪≫ K.mapId q) := by
  unfold IsUnitSquare at *
  have h₂ := congrArg K.map₂ h
  simp only [PrelaxFunctor.map₂_comp, K.map₂_whisker_right, K.map₂_whisker_left,
    K.map₂_left_unitor, K.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at h₂
  rw [← cancel_epi (K.mapComp g s').hom]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
  exact h₂

end IsUnitSquare

/-- The naturality of a transformation at a 1-morphism isomorphic to an identity. -/
theorem naturality_of_iso_id {P : Type u₂} [Bicategory.{w₂, v₂} P] {K K' : P ⥤ᵖ Q} (ξ : K ⟶ K')
    {p : P} {t : p ⟶ p} (e : t ≅ 𝟙 p) :
    (ξ.naturality t).hom ≫ ξ.app p ◁ (K'.map₂ e.hom ≫ (K'.mapId p).hom) ≫ (ρ_ (ξ.app p)).hom =
      (K.map₂ e.hom ≫ (K.mapId p).hom) ▷ ξ.app p ≫ (λ_ (ξ.app p)).hom := by
  rw [whiskerLeft_comp, Category.assoc, ← ξ.naturality_naturality_assoc, comp_whiskerRight,
    Category.assoc, ξ.naturality_id_assoc, Iso.inv_hom_id, Category.comp_id]

end HigherFusion
