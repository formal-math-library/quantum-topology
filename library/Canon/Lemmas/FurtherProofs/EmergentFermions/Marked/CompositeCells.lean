/-
Composites of single cells between half-braidings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCommute

/-!
# Composites of single cells

The composites of cells at one object commute with the 1-morphisms with which the cells commute, and
composites of pasted cells are pasted from the composites.

## Main results

* `FurtherProofs.EmergentFermions.CellsCommute.compCellAt`
* `FurtherProofs.EmergentFermions.CellsPaste.compCellAt`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' a'' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {h'' : BraidFamily S a''}
  {n : FamilySquares S h} {n' : FamilySquares S h'} {n'' : FamilySquares S h''}
  {f : a ⟶ a'} {f' : a' ⟶ a''} {x y : D}

/-- Composites of cells commute with the 1-morphisms with which the cells commute. -/
theorem CellsCommute.compCellAt {g : x ⟶ y} {γ : CellAt h h' f x} {γ' : CellAt h h' f y}
    {δ : CellAt h' h'' f' x} {δ' : CellAt h' h'' f' y} (hγ : CellsCommute n n' g γ γ')
    (hδ : CellsCommute n' n'' g δ δ') :
    CellsCommute n n'' g (EmergentFermions.compCellAt γ δ)
      (EmergentFermions.compCellAt γ' δ') :=
  squareComm_compCellAt hγ hδ

/-- Composites of pasted cells are pasted from the composites. -/
theorem CellsPaste.compCellAt {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} {R'' : ∀ x y, MonoidalityCell S h'' x y}
    {γ : CellAt h h' f x} {δ : CellAt h h' f y} {ε : CellAt h h' f (S.tensorObj x y)}
    {γ' : CellAt h' h'' f' x} {δ' : CellAt h' h'' f' y} {ε' : CellAt h' h'' f' (S.tensorObj x y)}
    (H : CellsPaste R R' γ δ ε) (H' : CellsPaste R' R'' γ' δ' ε') :
    CellsPaste R R'' (EmergentFermions.compCellAt γ γ') (EmergentFermions.compCellAt δ δ')
      (EmergentFermions.compCellAt ε ε') := by
  have hH : SquareComm _ _ _ _ := H
  have hH' : SquareComm _ _ _ _ := H'
  have hv := hH.sqVPaste hH'
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at hv
  have hx := legsComm_sqVPaste_compCellAt γ γ'
  have hy := legsComm_sqVPaste_compCellAt δ δ'
  have hε := legsComm_sqVPaste_compCellAt ε ε'
  rw [rightComp_inv_eq, leftComp_inv_eq] at hx hy hε
  have hA := legsComm_assocNat_comp (S := S) (𝟙 (f ≫ f')) (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom
  have hC := legsComm_assocNat_comp (S := S) (λ_ (𝟙 x)).hom (λ_ (𝟙 y)).hom (𝟙 (f ≫ f'))
  have hM := legsComm_assocNat_comp (S := S) (λ_ (𝟙 x)).hom (𝟙 (f ≫ f')) (λ_ (𝟙 y)).hom
  have hN := LegsComm.comp (S.tensorNat_sqVPaste γ γ' (idNat (𝟙 y)) (idNat (𝟙 y)))
    (S.tensorNat_legs hx (legsComm_idNat_sqVPaste y))
  have hP := LegsComm.comp (S.tensorNat_sqVPaste (idNat (𝟙 x)) (idNat (𝟙 x)) δ δ')
    (S.tensorNat_legs (legsComm_idNat_sqVPaste x) hy)
  let i := S.tensorIdIso x y
  let c := (tensorator S.tensor (𝟙 x) (𝟙 x) (𝟙 y) (𝟙 y)).hom ≫
    S.tensor.map₂ ((λ_ (𝟙 x)).hom ×ₘ (λ_ (𝟙 y)).hom)
  have hi : (i.hom ▷ _ ≫ _ ◁ i.hom) ≫ (λ_ _).hom ≫ i.inv = c := by
    have h₁ {p : D} {u v : p ⟶ p} (j : u ≅ v) :
        (j.hom ▷ u ≫ v ◁ j.hom) ≫ j.inv ▷ v ≫ u ◁ j.inv = 𝟙 _ := by
      simp [whisker_exchange_assoc]
    rw [← tensorIdIso_inv_comp (S := S) x y, ← Category.assoc]
    exact (congrArg (· ≫ c) (h₁ i)).trans (Category.id_comp _)
  have e : (𝟙 f ▷ f' ≫ f ◁ 𝟙 f') ≫ 𝟙 (f ≫ f') ≫ 𝟙 (f ≫ f') = 𝟙 _ := by simp
  have hT := (((LegsComm.inv (S.tensorHomIso (Iso.refl f) i.symm)
    (S.tensorHomIso i.symm (Iso.refl f)) (legsComm_atTensor ε)).sqVPaste
      (LegsComm.inv (S.tensorHomIso (Iso.refl f') i.symm) (S.tensorHomIso i.symm (Iso.refl f'))
        (legsComm_atTensor ε'))).comp hε).comp
          (legsComm_atTensor (EmergentFermions.compCellAt ε ε'))
  have hr := (map₂_legs S.tensor (p := f ×ₘ S.tensorHom (𝟙 x) (𝟙 y))
    (q := f' ×ₘ S.tensorHom (𝟙 x) (𝟙 y)) (𝟙 f ×ₘ i.hom) (𝟙 f' ×ₘ i.hom)
    (𝟙 (f ≫ f') ×ₘ (λ_ (𝟙 (S.tensorObj x y))).hom) (𝟙 (f ≫ f') ×ₘ i.inv)).trans
      (congrArg (fun u => _ ≫ S.tensor.map₂ u)
        (show _ = (𝟙 (f ≫ f') ×ₘ c) from Prod.ext e hi))
  have hl := (map₂_legs S.tensor (p := S.tensorHom (𝟙 x) (𝟙 y) ×ₘ f)
    (q := S.tensorHom (𝟙 x) (𝟙 y) ×ₘ f') (i.hom ×ₘ 𝟙 f) (i.hom ×ₘ 𝟙 f')
    ((λ_ (𝟙 (S.tensorObj x y))).hom ×ₘ 𝟙 (f ≫ f')) (i.inv ×ₘ 𝟙 (f ≫ f'))).trans
      (congrArg (fun u => _ ≫ S.tensor.map₂ u)
        (show _ = (c ×ₘ 𝟙 (f ≫ f')) from Prod.ext hi e))
  have hT' : LegsComm _ _ _ _ := (congrArg (fun u => u ▷ _ ≫ _) hr.symm).trans
    (hT.trans (congrArg (fun u => _ ≫ _ ◁ u) hl))
  let r : S.tensorHom (S.tensorHom f (𝟙 x)) (𝟙 y) ≫ S.tensorHom (S.tensorHom f' (𝟙 x)) (𝟙 y) ≅
      S.tensorHom (S.tensorHom (f ≫ f') (𝟙 x)) (𝟙 y) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (Iso.refl _) (λ_ _)) (λ_ _)
  let t : S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f) ≫ S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) f') ≅
      S.tensorHom (𝟙 x) (S.tensorHom (𝟙 y) (f ≫ f')) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ _) (tensorator S.tensor _ _ _ _ ≪≫
      S.tensorHomIso (λ_ _) (Iso.refl _))
  exact hv.of_legsComm_iso r t (hA.pasteNat (hT'.pasteNat hC))
    (LegsComm.pasteNat hN (hM.pasteNat hP))

end FurtherProofs.EmergentFermions
