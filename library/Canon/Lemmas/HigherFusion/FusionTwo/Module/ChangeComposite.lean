import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCoherence

/-!
# Comparisons of identity-like transformations

A comparison `κ : χ ≫ t₁ ⟶ T t₀ ≫ χ'` on 1-morphisms isomorphic to identities is a change along
`e : χ ⟶ χ'` when the isomorphisms carry it to `e`. Changes compose, are carried by pseudofunctors,
and two changes along the same `e` differ by the comparison of the isomorphisms.

## Main results

* `HigherFusion.IsChange.comp`, `HigherFusion.IsChange.pre`, `HigherFusion.IsChange.post`:
  changes compose and whisker.
* `HigherFusion.IsChange.mem`: two changes along the same 2-morphism satisfy the equation of a
  module modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- The comparison `κ` becomes `e` under the isomorphisms of `t₀` and `t₁` with identities. -/
def IsChange (T : Q ⥤ᵖ Q) {o o' : Q} {χ χ' : T.obj o ⟶ o'} {t₀ : o ⟶ o} {t₁ : o' ⟶ o'}
    (κ : χ ≫ t₁ ⟶ T.map t₀ ≫ χ') (e : χ ⟶ χ') (u₀ : t₀ ≅ 𝟙 o) (u₁ : t₁ ≅ 𝟙 o') : Prop :=
  κ ≫ (T.map₂ u₀.hom ≫ (T.mapId o).hom) ▷ χ' ≫ (λ_ χ').hom = χ ◁ u₁.hom ≫ (ρ_ χ).hom ≫ e

namespace IsChange

variable {T : Q ⥤ᵖ Q} {o o' : Q}

/-- The comparison read from a change. -/
theorem eq_change {χ χ' : T.obj o ⟶ o'} (e : χ ⟶ χ') :
    IsChange T (e ▷ 𝟙 o' ≫ (ρ_ χ').hom ≫ (λ_ χ').inv ≫ (T.mapId o).inv ▷ χ') e (Iso.refl (𝟙 o))
      (Iso.refl (𝟙 o')) := by
  unfold IsChange
  rw [Iso.refl_hom, Iso.refl_hom, T.map₂_id, Category.id_comp]
  simp

/-- A comparison equal to a change is one. -/
theorem of_eq {χ χ' : T.obj o ⟶ o'} {t₀ : o ⟶ o} {t₁ : o' ⟶ o'}
    {κ κ' : χ ≫ t₁ ⟶ T.map t₀ ≫ χ'} {e : χ ⟶ χ'} {u₀ : t₀ ≅ 𝟙 o} {u₁ : t₁ ≅ 𝟙 o'}
    (h : IsChange T κ e u₀ u₁) (hκ : κ' = κ) : IsChange T κ' e u₀ u₁ :=
  hκ ▸ h

/-- Changes compose. -/
theorem comp {χ χ' χ'' : T.obj o ⟶ o'} {t₀ t₀' : o ⟶ o} {t₁ t₁' : o' ⟶ o'}
    {κ : χ ≫ t₁ ≅ T.map t₀ ≫ χ'} {κ' : χ' ≫ t₁' ≅ T.map t₀' ≫ χ''} {e : χ ⟶ χ'} {e' : χ' ⟶ χ''}
    {u₀ : t₀ ≅ 𝟙 o} {u₀' : t₀' ≅ 𝟙 o} {u₁ : t₁ ≅ 𝟙 o'} {u₁' : t₁' ≅ 𝟙 o'}
    (h : IsChange T κ.hom e u₀ u₁) (h' : IsChange T κ'.hom e' u₀' u₁') :
    IsChange T ((pasteNat κ κ').hom ≫ (T.mapComp t₀ t₀').inv ▷ χ'') (e ≫ e')
      (whiskerRightIso u₀ t₀' ≪≫ λ_ t₀' ≪≫ u₀') (whiskerRightIso u₁ t₁' ≪≫ λ_ t₁' ≪≫ u₁') := by
  unfold IsChange at *
  have hm : (T.mapComp t₀ t₀').inv ≫ T.map₂ (u₀.hom ▷ t₀' ≫ (λ_ t₀').hom ≫ u₀'.hom) ≫
      (T.mapId o).hom = (T.map₂ u₀.hom ≫ (T.mapId o).hom) ▷ T.map t₀' ≫
        (λ_ (T.map t₀')).hom ≫ T.map₂ u₀'.hom ≫ (T.mapId o).hom := by
    simp only [PrelaxFunctor.map₂_comp, T.map₂_whisker_right, T.map₂_left_unitor, Category.assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight]
  simp only [Iso.trans_hom, whiskerRightIso_hom, pasteNat, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← comp_whiskerRight_assoc, hm]
  calc
    _ = 𝟙 _ ⊗≫ κ.hom ▷ t₁' ⊗≫
          (T.map t₀ ◁ κ'.hom ≫ (T.map₂ u₀.hom ≫ (T.mapId o).hom) ▷ (T.map t₀' ≫ χ'')) ⊗≫
          (T.map₂ u₀'.hom ≫ (T.mapId o).hom) ▷ χ'' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (κ.hom ≫ (T.map₂ u₀.hom ≫ (T.mapId o).hom) ▷ χ' ≫ (λ_ χ').hom) ▷ t₁' ⊗≫
          (κ'.hom ≫ (T.map₂ u₀'.hom ≫ (T.mapId o).hom) ▷ χ'' ≫ (λ_ χ'').hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ u₁.hom ▷ t₁' ⊗≫ (e ▷ t₁' ≫ χ' ◁ u₁'.hom) ⊗≫ e' ⊗≫ 𝟙 _ := by
      rw [h, h']; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- Two changes along the same 2-morphism differ by the comparison of their isomorphisms. -/
theorem mem {χ χ' : T.obj o ⟶ o'} {t₀ t₀' : o ⟶ o} {t₁ t₁' : o' ⟶ o'}
    {κ : χ ≫ t₁ ⟶ T.map t₀ ≫ χ'} {κ' : χ ≫ t₁' ⟶ T.map t₀' ≫ χ'} {e : χ ⟶ χ'}
    {u₀ : t₀ ≅ 𝟙 o} {u₀' : t₀' ≅ 𝟙 o} {u₁ : t₁ ≅ 𝟙 o'} {u₁' : t₁' ≅ 𝟙 o'}
    (h : IsChange T κ e u₀ u₁) (h' : IsChange T κ' e u₀' u₁') :
    χ ◁ (u₁ ≪≫ u₁'.symm).hom ≫ κ' = κ ≫ T.map₂ (u₀ ≪≫ u₀'.symm).hom ▷ χ' := by
  unfold IsChange at *
  rw [← cancel_mono (whiskerRightIso (T.map₂Iso u₀' ≪≫ T.mapId o) χ' ≪≫ λ_ χ').hom]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [h', ← whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← h,
    ← comp_whiskerRight_assoc, ← Category.assoc (T.map₂ _), ← PrelaxFunctor.map₂_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Restricting a change along a 1-morphism. -/
theorem pre {o'' : Q} {χ χ' : T.obj o ⟶ o'} {t₀ : o ⟶ o} {t₁ : o' ⟶ o'} {t : o'' ⟶ o''}
    {κ : χ ≫ t₁ ≅ T.map t₀ ≫ χ'} {e : χ ⟶ χ'} {u₀ : t₀ ≅ 𝟙 o} {u₁ : t₁ ≅ 𝟙 o'} {u : t ≅ 𝟙 o''}
    {y : o' ⟶ o''} (n : y ≫ t ≅ t₁ ≫ y) (hn : n.hom ≫ u₁.hom ▷ y ≫ (λ_ y).hom = y ◁ u.hom
        ≫ (ρ_ y).hom)
    (h : IsChange T κ.hom e u₀ u₁) :
    IsChange T ((α_ χ y t).hom ≫ χ ◁ n.hom ≫ (α_ χ t₁ y).inv ≫ κ.hom ▷ y ≫ (α_ _ _ _).hom)
      (e ▷ y) u₀ u := by
  unfold IsChange at *
  calc
    _ = 𝟙 _ ⊗≫ χ ◁ n.hom ⊗≫
          (κ.hom ≫ (T.map₂ u₀.hom ≫ (T.mapId o).hom) ▷ χ' ≫ (λ_ χ').hom) ▷ y ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ χ ◁ (n.hom ≫ u₁.hom ▷ y ≫ (λ_ y).hom) ⊗≫ e ▷ y ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by
      rw [hn]; bicategory

/-- The image of a change. -/
theorem post {P : Type u₂} [Bicategory.{w₂, v₂} P] (K : P ⥤ᵖ Q) (S : P ⥤ᵖ P) {p p' : P}
    {χ χ' : S.obj p ⟶ p'} {t₀ : p ⟶ p} {t₁ : p' ⟶ p'} {κ : χ ≫ t₁ ≅ S.map t₀ ≫ χ'}
    {e : χ ⟶ χ'} {u₀ : t₀ ≅ 𝟙 p} {u₁ : t₁ ≅ 𝟙 p'} (g : T.obj (K.obj p) ⟶ K.obj (S.obj p))
    (n : g ≫ K.map (S.map t₀) ≅ T.map (K.map t₀) ≫ g)
    (hn : n.hom ≫ (T.map₂ (K.map₂ u₀.hom ≫ (K.mapId p).hom) ≫ (T.mapId (K.obj p)).hom) ▷ g ≫
        (λ_ g).hom =
      g ◁ (K.map₂ (S.map₂ u₀.hom ≫ (S.mapId p).hom) ≫ (K.mapId (S.obj p)).hom) ≫ (ρ_ g).hom)
    (h : IsChange S κ.hom e u₀ u₁) :
    IsChange T ((α_ g (K.map χ) (K.map t₁)).hom ≫
        g ◁ ((K.mapComp χ t₁).inv ≫ K.map₂ κ.hom ≫ (K.mapComp (S.map t₀) χ').hom) ≫
        (α_ _ _ _).inv ≫ n.hom ▷ K.map χ' ≫ (α_ _ _ _).hom)
      (g ◁ K.map₂ e) (K.map₂Iso u₀ ≪≫ K.mapId p) (K.map₂Iso u₁ ≪≫ K.mapId p') := by
  unfold IsChange at *
  have h₂ := congrArg K.map₂ h
  simp only [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc, K.map₂_whisker_right,
    K.map₂_whisker_left, K.map₂_left_unitor, K.map₂_right_unitor, Iso.inv_hom_id_assoc] at h₂
  have h₃ : (K.mapComp χ t₁).inv ≫ K.map₂ κ.hom ≫ (K.mapComp (S.map t₀) χ').hom ≫
        (K.map₂ (S.map₂ u₀.hom ≫ (S.mapId p).hom) ≫ (K.mapId (S.obj p)).hom) ▷ K.map χ' ≫
          (λ_ (K.map χ')).hom =
      K.map χ ◁ (K.map₂ u₁.hom ≫ (K.mapId p').hom) ≫ (ρ_ (K.map χ)).hom ≫ K.map₂ e := by
    rw [← cancel_epi (K.mapComp χ t₁).hom, Iso.hom_inv_id_assoc]
    simpa [PrelaxFunctor.map₂_comp] using h₂
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ g ◁ ((K.mapComp χ t₁).inv ≫ K.map₂ κ.hom ≫ (K.mapComp (S.map t₀) χ').hom) ⊗≫
          (n.hom ≫ (T.map₂ (K.map₂ u₀.hom ≫ (K.mapId p).hom) ≫ (T.mapId (K.obj p)).hom) ▷ g ≫
            (λ_ g).hom) ▷ K.map χ' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ ((K.mapComp χ t₁).inv ≫ K.map₂ κ.hom ≫ (K.mapComp (S.map t₀) χ').hom ≫
          (K.map₂ (S.map₂ u₀.hom ≫ (S.mapId p).hom) ≫ (K.mapId (S.obj p)).hom) ▷ K.map χ' ≫
          (λ_ (K.map χ')).hom) ⊗≫ 𝟙 _ := by
      rw [hn]; bicategory
    _ = _ := by
      rw [h₃]; bicategory

end IsChange

end HigherFusion
