/-
Cells over tensor products of transformations of endofunctors, read at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionNatural

/-!
# Cells over tensor products of transformations of endofunctors

Cells over half-braidings of endofunctors of a module 2-category are squares at an object. The cell
over a tensor product of two transformations is pasted from the squares of the factors and from
naturality squares, along the composite half-braidings.

* `FurtherProofs.EmergentFermions.endCellSquare`: the square of a cell.
* `FurtherProofs.EmergentFermions.endCellSquare_tensorCell`: the square over a tensor product.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellIso tensorAssociator)
open FarTopology.Fusion.OppEnd (readLeft readRight core_unitSquareRefl core_invReading
  core_conjReads core_legsConj core_readsLegs core_invNat assocRebracket assocRebracket_inner
  assocRebracket_middle assocRebracket_outer)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p p' q q' r r' : Q}

/-- An inverse rebracketing reads as the inverse of the reading. -/
theorem core_invReadingIso {v v' w w' : p ⟶ q} (φ : v' ≅ v) (e : v ≅ w) (e' : v' ≅ w')
    (μ : w ≅ w') (h : φ.hom ≫ e.hom = e'.hom ≫ μ.symm.hom) :
    φ.symm.hom ≫ e'.hom = e.hom ≫ μ.hom := by
  rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id, Category.comp_id]

/-- A square of identities with an inverse rebracketing reads as an identity. -/
theorem core_unitSquareInverse {v v' w : p ⟶ q} (e : v ≅ w) (e' : v' ≅ w) (φ : v' ≅ v)
    (h : φ.hom ≫ e.hom = e'.hom ≫ (Iso.refl w).hom) {P : v ≫ 𝟙 q ⟶ 𝟙 p ≫ v'}
    (hP : P = (ρ_ v).hom ≫ φ.symm.hom ≫ (λ_ v').inv) :
    Reads P (readComp e (Iso.refl _)) (readComp (Iso.refl _) e') ((ρ_ w).hom ≫ (λ_ w).inv) :=
  (core_unitSquareRefl e e' φ.symm (Iso.refl w) (core_invReading φ e e' h) hP).of_eq rfl
    (by simp)

/-- Unit squares around two squares drop out of a pasting, with the sides read. -/
theorem core_pasteUnitsFirst {w₁ w : p ⟶ p'} {z : q ⟶ q'} {y : r ⟶ r'} {x : p ⟶ q} {x' : p' ⟶ q'}
    {k : q ⟶ r} {k' : q' ⟶ r'} {F : p ⟶ r} {F' : p' ⟶ r'} (R : F ≅ 𝟙 p ≫ x ≫ 𝟙 q ≫ k ≫ 𝟙 r)
    (R' : F' ≅ 𝟙 p' ≫ x' ≫ 𝟙 q' ≫ k' ≫ 𝟙 r') (μ : w₁ ≅ w) (N : w ≫ x' ≅ x ≫ z)
    (N' : z ≫ k' ≅ k ≫ y) :
    w₁ ◁ R'.hom ≫ (Bicategory.pasteNat (ρ_ w₁ ≪≫ μ ≪≫ (λ_ w).symm)
      (Bicategory.pasteNat N (Bicategory.pasteNat (ρ_ z ≪≫ (λ_ z).symm)
        (Bicategory.pasteNat N' (ρ_ y ≪≫ (λ_ y).symm))))).hom ≫ R.inv ▷ y =
      (whiskerLeftIso w₁ (R' ≪≫ readDrop x' k') ≪≫
        (whiskerRightIso μ (x' ≫ k') ≪≫ Bicategory.pasteNat N N') ≪≫
          whiskerRightIso (R ≪≫ readDrop x k).symm y).hom := by
  have h : (Bicategory.pasteNat (ρ_ w₁ ≪≫ μ ≪≫ (λ_ w).symm)
      (Bicategory.pasteNat N (Bicategory.pasteNat (ρ_ z ≪≫ (λ_ z).symm)
        (Bicategory.pasteNat N' (ρ_ y ≪≫ (λ_ y).symm))))).hom =
      w₁ ◁ (readDrop x' k').hom ≫
        (whiskerRightIso μ (x' ≫ k') ≪≫ Bicategory.pasteNat N N').hom ≫
          (readDrop x k).inv ▷ y := by
    simp only [Bicategory.pasteNat, readDrop, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv]
    calc
      _ = 𝟙 _ ⊗≫ μ.hom ▷ (x' ≫ k') ⊗≫ N.hom ▷ k' ⊗≫ x ◁ N'.hom ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory
  rw [h]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {a a' b b' : LinearModuleEnd k A}
  {h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator a}
  {h' : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator a'}
  {g : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator b}
  {g' : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator b'} {φ : a ⟶ a'} {ψ : b ⟶ b'}

/-- The square of a cell over a transformation of endofunctors, at an object. -/
def endCellSquare (γ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator h h' φ)
    (G : LinearModuleEnd k A) (m : M) :
    G.1.map (φ.hom.trans.app m) ≫ (h' G).hom.trans.app m ≅
      (h G).hom.trans.app m ≫ φ.hom.trans.app (G.1.obj m) :=
  whiskerRightIso (readLeft k A G φ m).symm _ ≪≫ cellIso k A (γ G) m ≪≫
    whiskerLeftIso _ (readRight k A φ G m)

/-- The square of a cell commutes with the readings. -/
theorem legsComm_endCellSquare
    (γ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator h h' φ)
    (G : LinearModuleEnd k A) (m : M) :
    LegsComm (cellIso k A (γ G) m) (endCellSquare γ G m) (readLeft k A G φ m).hom
      (readRight k A φ G m).hom :=
  core_legsConj (Q := M) _ _ _

/-- The tensor product of a transformation with a cell reads as a naturality square next to the
square of the cell. -/
theorem reads_endTensorNat_inner (φ : a ⟶ a')
    (δ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator g g' ψ)
    (G : LinearModuleEnd k A) (m : M) :
    Reads (cellIso k A ((tensorAssociator k A).tensorNat (idNat φ) (δ G)) m).hom
      (readComp (whiskerLeftIso _ (readLeft k A G ψ (a'.1.obj m))) (readRight k A (g' G) a' m))
      (readComp (readRight k A (g G) a m) (whiskerLeftIso _ (readRight k A ψ G (a'.1.obj m))))
      (sqVPaste ((g G).hom.trans.naturality (φ.hom.trans.app m))
        (endCellSquare δ G (a'.1.obj m))).hom :=
  core_readsLegs (Q := M) (OppEnd.reads_tensorNat_idRight k A (δ G) φ m)
    (LegsComm.of_eq ((LegsComm.refl ((g G).hom.trans.naturality (φ.hom.trans.app m))).sqVPaste
      (legsComm_endCellSquare δ G (a'.1.obj m)))
      ((congrArg (· ≫ _) (id_whiskerRight (B := M) _ _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (id_whiskerRight (B := M) _ _)).trans (Category.id_comp _)))

/-- The tensor product of a cell with a transformation reads as the image of the square of the cell
next to a naturality square. -/
theorem reads_endTensorNat_outer
    (γ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator h h' φ) (ψ : b ⟶ b')
    (G : LinearModuleEnd k A) (m : M) :
    Reads (cellIso k A ((tensorAssociator k A).tensorNat (γ G) (idNat ψ)) m).hom
      (readComp (whiskerRightIso (b.1.toPseudofunctor.map₂Iso (readLeft k A G φ m)) _)
        (readLeft k A b' (h' G) m))
      (readComp (readLeft k A b (h G) m)
        (whiskerRightIso (b.1.toPseudofunctor.map₂Iso (readRight k A φ G m)) _))
      (sqVPaste (b.1.toPseudofunctor.mapSquare (endCellSquare γ G m))
        (ψ.hom.trans.naturality ((h' G).hom.trans.app m)).symm).hom :=
  core_readsLegs (Q := M) (OppEnd.reads_tensorNat_idLeft k A ψ (γ G) m)
    (LegsComm.of_eq ((b.1.toPseudofunctor.mapSquare_legsComm (legsComm_endCellSquare γ G m)
      ).sqVPaste (LegsComm.refl (ψ.hom.trans.naturality ((h' G).hom.trans.app m)).symm))
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id (B := M) _ _)).trans (Category.comp_id _))
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id (B := M) _ _)).trans (Category.comp_id _)))

/-- **The square of a cell over a tensor product** is pasted from the squares of the factors. -/
theorem endCellSquare_tensorCell
    (γ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator h h' φ)
    (δ : CellOver (LinearModuleEnd.monoidal k A).toTensorAssociator g g' ψ)
    (G : LinearModuleEnd k A) (m : M) :
    endCellSquare (tensorCell γ δ) G m =
      whiskerLeftIso _ (readEndFamily k A h' g' G m) ≪≫
        (whiskerRightIso (G.1.mapComp (b.1.map (φ.hom.trans.app m)) (ψ.hom.trans.app (a'.1.obj m)))
            _ ≪≫
          Bicategory.pasteNat (sqVPaste ((g G).hom.trans.naturality (φ.hom.trans.app m))
              (endCellSquare δ G (a'.1.obj m)))
            (sqVPaste (b.1.toPseudofunctor.mapSquare (endCellSquare γ G m))
              (ψ.hom.trans.naturality ((h' G).hom.trans.app m)).symm)) ≪≫
        whiskerRightIso (readEndFamily k A h g G m).symm _ := by
  let S := (LinearModuleEnd.monoidal k A).toTensorAssociator
  let W := readLeft k A G (S.tensorHom φ ψ) m
  let E₁ := whiskerLeftIso (G.1.map (b.1.map (φ.hom.trans.app m))) (readLeft k A G ψ (a'.1.obj m))
  let E₂ := whiskerRightIso (b.1.toPseudofunctor.map₂Iso (readLeft k A G φ m))
    (ψ.hom.trans.app (G.1.obj (a'.1.obj m)))
  let E₃ := whiskerLeftIso (b.1.map (G.1.map (φ.hom.trans.app m)))
    (readRight k A ψ G (a'.1.obj m))
  let E₄ := whiskerRightIso (b.1.toPseudofunctor.map₂Iso (readRight k A φ G m))
    (ψ.hom.trans.app (a'.1.obj (G.1.obj m)))
  let E₅ := readRight k A (S.tensorHom φ ψ) G m
  have h₁ : Reads (cellIso k A (S.assocNat φ ψ (𝟙 G)) m).hom
      (readComp W (readEndAssoc k A a' b' G m)) (readComp (readEndAssoc k A a b G m) E₁) _ :=
    core_unitSquareRefl (Q := M) W E₁ (assocRebracket k A (𝟙 G) ψ φ m).symm (G.1.mapComp _ _)
      (core_invReadingIso (Q := M) _ W E₁ (G.1.mapComp _ _) (assocRebracket_outer k A ψ φ G m))
      (cellApp_endAssocNat φ ψ (𝟙 G) m)
  have h₃ : Reads (cellIso k A (S.assocInvNat φ (𝟙 G) ψ) m).hom
      (readComp E₃ (readInvAssoc k A a' G b' m)) (readComp (readInvAssoc k A a G b m) E₂)
      (ρ_ _ ≪≫ (λ_ _).symm).hom :=
    core_invNat (Q := M) (cellIso k A (S.assocNat φ (𝟙 G) ψ) m)
      (cellIso k A (S.assocInvNat φ (𝟙 G) ψ) m) _ _
      (squareComm_endAssocUnit k A φ (𝟙 G) ψ m) (readEndAssoc k A a G b m) _
      (readEndAssoc k A a' G b' m) _ E₂ E₃
      (core_unitSquareInverse (Q := M) E₂ E₃ (assocRebracket k A ψ (𝟙 G) φ m)
        (assocRebracket_middle k A ψ φ G m) (cellApp_endAssocNat φ (𝟙 G) ψ m))
      (reads_endAssocUnit k A a G b m) (reads_endAssocUnit k A a' G b' m)
  have h₅ : Reads (cellIso k A (S.assocNat (𝟙 G) φ ψ) m).hom
      (readComp E₄ (readEndAssoc k A G a' b' m)) (readComp (readEndAssoc k A G a b m) E₅)
      (ρ_ _ ≪≫ (λ_ _).symm).hom :=
    core_unitSquareInverse (Q := M) E₄ E₅ (assocRebracket k A ψ φ (𝟙 G) m)
      (assocRebracket_inner k A ψ φ G m) (cellApp_endAssocNat (𝟙 G) φ ψ m)
  have htotal := h₁.pasteNat ((reads_endTensorNat_inner φ δ G m).pasteNat
    (h₃.pasteNat ((reads_endTensorNat_outer γ ψ G m).pasteNat h₅)))
  refine Iso.ext ((core_conjReads (Q := M) _ _ _ _ htotal).trans ?_)
  exact core_pasteUnitsFirst (Q := M) _ _ _ _ _

end FurtherProofs.EmergentFermions

end
