/-
The exchange with the action of a tensor product of endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationUnits

/-!
# The exchange with a tensor product

The exchange of a composite of endofunctors with the action is pasted from those of the factors.

* `FurtherProofs.EmergentFermions.legsComm_passActNat_tensor`: the comparison at 1-morphisms.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The comparison of an image, read on the inverse squares. -/
theorem core_postComparison (G : B ⥤ᵖ Q) {o p : Q} {a b c d : B} {χ : o ⟶ G.obj a}
    {χ' : p ⟶ G.obj b} {u : o ⟶ p} {x : a ⟶ b} {s : a ⟶ c} {t : b ⟶ d} {y : c ⟶ d}
    (n : u ≫ χ' ≅ χ ≫ G.map x) (κ : s ≫ y ≅ x ≫ t) :
    (α_ χ (G.map s) (G.map y) ≪≫ whiskerLeftIso χ
        ((G.mapComp s y).symm ≪≫ G.map₂Iso κ ≪≫ G.mapComp x t) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso n.symm _ ≪≫ α_ _ _ _).symm = pasteNat n (G.mapSquare κ.symm) := by
  ext
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Category.assoc]

/-- The comparison of a value at an image, read on the inverse squares. -/
theorem core_preComparison {o p q r s t : Q} {χ : o ⟶ p} {χ' : q ⟶ r} {u : o ⟶ q} {x : p ⟶ r}
    {y : p ⟶ s} {z : s ⟶ t} {w : r ⟶ t} (n : χ ≫ x ≅ u ≫ χ') (m : y ≫ z ≅ x ≫ w) :
    (α_ χ y z ≪≫ whiskerLeftIso χ m ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n w ≪≫
      α_ _ _ _).symm = pasteNat n.symm m.symm := by
  ext
  simp [pasteNat]

/-- Squares pasted along legs in pairs and then along ends, in the other order. -/
theorem core_pasteThree {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : Q} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {w₀ : c₀ ⟶ d₀} {w₁ : c₁ ⟶ d₁}
    {w₂ : c₂ ⟶ d₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁}
    {z₂ : c₁ ⟶ c₂} {e₁ : d₀ ⟶ d₁} {e₂ : d₁ ⟶ d₂} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁} {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂}
    {υ₁ : w₀ ≫ e₁ ≅ z₁ ≫ w₁} {υ₂ : w₁ ≫ e₂ ≅ z₂ ≫ w₂} {p : a₀ ⟶ d₀} {q : a₂ ⟶ d₂}
    {n : p ≫ e₁ ≫ e₂ ≅ (x₁ ≫ x₂) ≫ q} {s : p ⟶ u₀ ≫ v₀ ≫ w₀} {t : q ⟶ u₂ ≫ v₂ ≫ w₂}
    (h : LegsComm n (sqVPaste (pasteNat σ₁ σ₂) (sqVPaste (pasteNat τ₁ τ₂) (pasteNat υ₁ υ₂))) s t) :
    LegsComm n (pasteNat (sqVPaste σ₁ (sqVPaste τ₁ υ₁)) (sqVPaste σ₂ (sqVPaste τ₂ υ₂))) s t := by
  rwa [pasteNat_sqVPaste, pasteNat_sqVPaste]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {F F' G G' : LinearModuleEnd k A} {m m' : M}

/-- The exchange with a tensor product of transformations is pasted from the exchanges with its
factors. -/
theorem legsComm_passActNat_tensor (f : F ⟶ F') (g : G ⟶ G') (c : C) (x : m ⟶ m') :
    LegsComm (passActNat ((OppEnd.monoidal k A).tensorHom f g) (𝟙 c) x)
      (pasteNat (passActNat f (𝟙 c) (G.1.map x ≫ g.hom.trans.app m'))
        (sqVPaste (F.1.toPseudofunctor.mapSquare (passActNat g (𝟙 c) x))
          (f.hom.trans.naturality (G'.1.χApp c m')).symm))
      (A.act.map₂ (𝟙 (𝟙 c) ×ₘ (evalAssocIso k A f g x).hom))
      (evalAssocIso k A f g (A.actHom (𝟙 c) x)).hom := by
  let L : (OppEnd.monoidal k A).tensorObj F G ⟶ (OppEnd.monoidal k A).tensorObj F G' :=
    InducedBicategory.mkHom (ModuleTwoFunctor.Transformation.postWhisker g.hom F.1)
  let R : (OppEnd.monoidal k A).tensorObj F G' ⟶ (OppEnd.monoidal k A).tensorObj F' G' :=
    InducedBicategory.mkHom (ModuleTwoFunctor.Transformation.preWhisker G'.1 f.hom)
  have eL : (L.hom.comparison c m').symm = pasteNat (F.1.χNat (𝟙 c) (g.hom.trans.app m'))
      (F.1.toPseudofunctor.mapSquare (g.hom.comparison c m').symm) :=
    core_postComparison F.1.toPseudofunctor _ _
  have eR : (R.hom.comparison c m').symm = pasteNat (f.hom.comparison c (G'.1.obj m')).symm
      (f.hom.trans.naturality (G'.1.χApp c m')).symm := core_preComparison (Q := M) _ _
  have h := (legsComm_passActNat (L ≫ R) (𝟙 c) x).comp
    (legsComm_sqVPaste_right _ (legsComm_comparison_comp L R c m'))
  rw [eL, eR] at h
  have h₀ := core_pasteThree (Q := M) (σ₁ := F.1.χNat (𝟙 c) (G.1.map x))
    (σ₂ := F.1.toPseudofunctor.mapSquare (G.1.χNat (𝟙 c) x)) h
  let T : A.actHom (𝟙 c) (F.1.map (G.1.map x ≫ g.hom.trans.app m') ≫
      f.hom.trans.app (G'.1.obj m')) ≅ A.actHom (𝟙 c) (F.1.map (G.1.map x)) ≫
        A.actHom (𝟙 c) (F.1.map (g.hom.trans.app m')) ≫
          A.actHom (𝟙 c) (f.hom.trans.app (G'.1.obj m')) :=
    actSplit A (𝟙 c) _ _ ≪≫ whiskerRightIso (A.actHomIso (Iso.refl _) (F.1.mapComp _ _) ≪≫
      (A.mergeRight c _ _).symm) _ ≪≫ α_ _ _ _
  let S : F.1.map (A.actHom (𝟙 c) (G.1.map x ≫ g.hom.trans.app m')) ≫
      f.hom.trans.app (A.actObj c (G'.1.obj m')) ≅ F.1.map (A.actHom (𝟙 c) (G.1.map x)) ≫
        F.1.map (A.actHom (𝟙 c) (g.hom.trans.app m')) ≫
          f.hom.trans.app (A.actObj c (G'.1.obj m')) :=
    whiskerRightIso (F.1.map₂Iso (A.mergeRight c _ _).symm ≪≫ F.1.mapComp _ _) _ ≪≫ α_ _ _ _
  have h₁ : LegsComm (passActNat f (𝟙 c) (G.1.map x ≫ g.hom.trans.app m'))
      (sqVPaste (F.1.χNat (𝟙 c) (G.1.map x)) (sqVPaste (F.1.χNat (𝟙 c) (g.hom.trans.app m'))
        (f.hom.comparison c (G'.1.obj m')).symm)) T.hom S.hom := by
    have hc := LegsComm.inv (A.mergeRight c _ _ ≪≫ A.actHomIso (Iso.refl _) (F.1.mapComp _ _).symm)
      ((F.1.mapComp _ _).symm ≪≫ F.1.map₂Iso (A.mergeRight c _ _))
      (ModuleTwoFunctor.χNat_comp F.1 c (G.1.map x) (g.hom.trans.app m'))
    exact ((legsComm_passActNat f (𝟙 c) (G.1.map x ≫ g.hom.trans.app m')).comp
      ((legsComm_sqVPaste_left hc (f.hom.comparison c (G'.1.obj m')).symm).comp
        (legsComm_sqVPaste_assoc _ _ _))).of_eq rfl (Category.id_comp _)
  have h₂ : LegsComm (sqVPaste (F.1.toPseudofunctor.mapSquare (passActNat g (𝟙 c) x))
        (f.hom.trans.naturality (G'.1.χApp c m')).symm)
      (sqVPaste (F.1.toPseudofunctor.mapSquare (G.1.χNat (𝟙 c) x))
        (sqVPaste (F.1.toPseudofunctor.mapSquare (g.hom.comparison c m').symm)
          (f.hom.trans.naturality (G'.1.χApp c m')).symm)) S.hom
      (evalAssocIso k A f g (A.actHom (𝟙 c) x)).inv := by
    have hc := (F.1.toPseudofunctor.mapSquare_legsComm (legsComm_passActNat g (𝟙 c) x)).comp
      (LegsComm.inv (F.1.mapComp _ _).symm (F.1.mapComp _ _).symm
        (F.1.toPseudofunctor.mapSquare_sqVPaste (G.1.χNat (𝟙 c) x) (g.hom.comparison c m').symm))
    refine ((legsComm_sqVPaste_left hc (f.hom.trans.naturality (G'.1.χApp c m')).symm).comp
        (legsComm_sqVPaste_assoc _ _ _)).of_eq ?_ ?_
    · exact congrArg (fun i => (F.1.map₂ i ≫ _) ▷ _ ≫ _) (actSplit_identity A c _ _)
    · exact congrArg (fun i => (i ≫ _) ▷ _ ≫ _) (F.1.map₂_id _) |>.trans
        (congrArg (fun i => i ▷ _ ≫ _) (Category.id_comp _))
  exact (h₀.comp ((h₁.pasteNat h₂).inv T (evalAssocIso k A f g (A.actHom (𝟙 c) x)).symm)).of_eq
    ((Iso.comp_inv_eq _).2 (actSplit_assoc A c _ (F.1.mapComp _ _)))
    ((congrArg (· ≫ _) ((Category.id_comp _).trans (whiskerLeft_id _ _))).trans
      (Category.id_comp _))

end FurtherProofs.EmergentFermions

end
