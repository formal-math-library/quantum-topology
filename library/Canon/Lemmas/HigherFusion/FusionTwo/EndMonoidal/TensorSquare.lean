import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.UnitSquare
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Tensor

/-!
# Tensors of unit squares

A horizontal composite of a square of transformations with an identity square is, component by
component, a unit square when the components of the first square are.

## Main results

* `HigherFusion.isUnitSquare_tensor_right`, `HigherFusion.isUnitSquare_tensor_left`: the two cases.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {P : Type u₂} [Bicategory.{w₂, v₂} P]
  {K K' : P ⥤ᵖ Q} (ξ : K ⟶ K')

/-- A unit square tensored with the identity square of a transformation. -/
theorem isUnitSquare_tensor_right {p q : P} {u w : p ⟶ q} {t : p ⟶ p} {t' : q ⟶ q}
    {S : u ≫ t' ⟶ t ≫ w} {κ : u ⟶ w} {e : t ≅ 𝟙 p} {e' : t' ≅ 𝟙 q}
    (h : IsUnitSquare S κ e e')
    {n : (K.map u ≫ ξ.app q) ≫ (K'.map t' ≫ 𝟙 (K'.obj q)) ⟶
      (K.map t ≫ 𝟙 (K.obj p)) ≫ (K.map w ≫ ξ.app q)}
    (hn : ((K.mapComp u t').hom ▷ (ξ.app q ≫ 𝟙 _) ≫ (α_ _ _ _).hom ≫
          K.map u ◁ ((α_ _ _ _).inv ≫ (ξ.naturality t').hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv) ≫ n =
      (K.map₂ S ▷ (ξ.app q ≫ 𝟙 _) ≫
          K.map (t ≫ w) ◁ ((ρ_ (ξ.app q)).hom ≫ (λ_ (ξ.app q)).inv)) ≫
        (K.mapComp t w).hom ▷ (𝟙 _ ≫ ξ.app q) ≫ (α_ _ _ _).hom ≫
          K.map t ◁ ((α_ _ _ _).inv ≫ ((ρ_ (K.map w)).hom ≫ (λ_ (K.map w)).inv) ▷ ξ.app q ≫
            (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) :
    IsUnitSquare n (K.map₂ κ ▷ ξ.app q)
      (whiskerRightIso (K.map₂Iso e ≪≫ K.mapId p) (𝟙 _) ≪≫ λ_ (𝟙 _))
      (whiskerRightIso (K'.map₂Iso e' ≪≫ K'.mapId q) (𝟙 _) ≪≫ λ_ (𝟙 _)) := by
  unfold IsUnitSquare at *
  have h₂ := congrArg K.map₂ h
  simp only [PrelaxFunctor.map₂_comp, K.map₂_whisker_right, K.map₂_whisker_left,
    K.map₂_left_unitor, K.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc] at h₂
  rw [← cancel_epi ((whiskerRightIso (K.mapComp u t') (ξ.app q ≫ 𝟙 _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (K.map u) ((α_ _ _ _).symm ≪≫ whiskerRightIso (ξ.naturality t') (𝟙 _) ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom)]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom]
  rw [← Category.assoc, hn]
  calc
    _ = 𝟙 _ ⊗≫ (K.map₂ S ≫ (K.mapComp t w).hom ≫ K.map₂ e.hom ▷ K.map w ≫
          (K.mapId p).hom ▷ K.map w ≫ (λ_ (K.map w)).hom) ▷ ξ.app q ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (K.mapComp u t').hom ▷ ξ.app q ⊗≫
          K.map u ◁ ((K.map₂ e'.hom ≫ (K.mapId q).hom) ▷ ξ.app q ≫ (λ_ (ξ.app q)).hom) ⊗≫
          K.map₂ κ ▷ ξ.app q ⊗≫ 𝟙 _ := by
      rw [h₂]; bicategory
    _ = _ := by
      rw [← naturality_of_iso_id ξ e']; bicategory

/-- The identity square of a 1-morphism tensored with a unit square of components. -/
theorem isUnitSquare_tensor_left {p q : P} {s : p ⟶ q} {v : K.obj p ⟶ K.obj q}
    {y : K.obj p ⟶ K.obj p} {y₁ : K.obj q ⟶ K.obj q} {y' : K'.obj q ⟶ K'.obj q}
    {w : K.obj q ⟶ K'.obj q} {N : K.map s ≫ y₁ ⟶ y ≫ v} {κ : K.map s ⟶ v} {e : y ≅ 𝟙 _}
    {e₁ : y₁ ≅ 𝟙 _} (hN : IsUnitSquare N κ e e₁)
    {S : ξ.app q ≫ y' ⟶ y₁ ≫ w} {κ' : ξ.app q ⟶ w} {e' : y' ≅ 𝟙 _}
    (h : IsUnitSquare S κ' e₁ e')
    {n : (K.map s ≫ ξ.app q) ≫ (K'.map (𝟙 q) ≫ y') ⟶ (K.map (𝟙 p) ≫ y) ≫ (v ≫ w)}
    (hn : ((K.mapComp s (𝟙 q)).hom ▷ (ξ.app q ≫ y') ≫ (α_ _ _ _).hom ≫
          K.map s ◁ ((α_ _ _ _).inv ≫ (ξ.naturality (𝟙 q)).hom ▷ y' ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv) ≫ n =
      (K.map₂ ((ρ_ s).hom ≫ (λ_ s).inv) ▷ (ξ.app q ≫ y') ≫ K.map (𝟙 p ≫ s) ◁ S) ≫
        (K.mapComp (𝟙 p) s).hom ▷ (y₁ ≫ w) ≫ (α_ _ _ _).hom ≫
          K.map (𝟙 p) ◁ ((α_ _ _ _).inv ≫ N ▷ w ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) :
    IsUnitSquare n (κ ▷ ξ.app q ≫ v ◁ κ')
      (whiskerRightIso (K.mapId p) y ≪≫ λ_ y ≪≫ e)
      (whiskerRightIso (K'.mapId q) y' ≪≫ λ_ y' ≪≫ e') := by
  unfold IsUnitSquare at *
  rw [← cancel_epi ((whiskerRightIso (K.mapComp s (𝟙 q)) (ξ.app q ≫ y') ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (K.map s) ((α_ _ _ _).symm ≪≫ whiskerRightIso (ξ.naturality (𝟙 q)) y' ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm).hom)]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← Category.assoc, hn]
  calc
    _ = 𝟙 _ ⊗≫ ((K.map₂ ((ρ_ s).hom ≫ (λ_ s).inv)) ▷ (ξ.app q ≫ y') ≫
            K.map (𝟙 p ≫ s) ◁ S) ⊗≫
          (K.mapComp (𝟙 p) s).hom ▷ (y₁ ≫ w) ⊗≫
          (K.map (𝟙 p) ◁ (N ▷ w) ≫ (K.mapId p).hom ▷ ((y ≫ v) ≫ w)) ⊗≫
          e.hom ▷ (v ≫ w) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ K.map₂ ((ρ_ s).hom ≫ (λ_ s).inv) ▷ (ξ.app q ≫ y') ⊗≫
          (K.map (𝟙 p ≫ s) ◁ S ≫
            ((K.mapComp (𝟙 p) s).hom ≫ (K.mapId p).hom ▷ K.map s ≫ (λ_ (K.map s)).hom) ▷
              (y₁ ≫ w)) ⊗≫
          (N ≫ e.hom ▷ v ≫ (λ_ v).hom) ▷ w ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (K.map₂ ((ρ_ s).hom ≫ (λ_ s).inv) ≫ (K.mapComp (𝟙 p) s).hom ≫
            (K.mapId p).hom ▷ K.map s ≫ (λ_ (K.map s)).hom) ▷ (ξ.app q ≫ y') ⊗≫
          K.map s ◁ (S ≫ e₁.hom ▷ w ≫ (λ_ w).hom) ⊗≫ κ ▷ w ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hN]; bicategory
    _ = 𝟙 _ ⊗≫ (K.map₂ (ρ_ s).hom) ▷ (ξ.app q ≫ y') ⊗≫
          K.map s ◁ ξ.app q ◁ e'.hom ⊗≫ (K.map s ◁ κ' ≫ κ ▷ w) ⊗≫ 𝟙 _ := by
      have e₂ : K.map₂ (λ_ s).inv ≫ (K.mapComp (𝟙 p) s).hom ≫
          (K.mapId p).hom ▷ K.map s ≫ (λ_ (K.map s)).hom = 𝟙 _ := by
        rw [← K.map₂_left_unitor, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, K.map₂_id]
      rw [h, K.map₂_comp, Category.assoc, e₂]; bicategory
    _ = 𝟙 _ ⊗≫ (K.mapComp s (𝟙 q)).hom ▷ (ξ.app q ≫ y') ⊗≫
          K.map s ◁ ((K.mapId q).hom ▷ ξ.app q ≫ (λ_ (ξ.app q)).hom) ▷ y' ⊗≫
          K.map s ◁ ξ.app q ◁ e'.hom ⊗≫ (κ ▷ ξ.app q ≫ v ◁ κ') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, K.map₂_right_unitor]; bicategory
    _ = _ := by
      have h₁ := naturality_of_iso_id ξ (Iso.refl (𝟙 q))
      simp only [Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp] at h₁
      rw [← h₁]; bicategory

end HigherFusion
