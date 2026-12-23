/-
The associator cell of the Drinfeld centre is natural.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# The associator cell of the Drinfeld centre is natural

`associatorCell_squareComm`: the cells `associatorCell` are natural in all four objects, for any
squares of the three families of 1-morphisms.  At identities of the braided objects this is
naturality in the object they pass, `associatorCell_cellNatural`, so the associator is a
1-morphism of the centre for arbitrary families with naturality squares.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (π : Pentagonator S)
  {a b c a' b' c' x x' : M} {h : BraidFamily S a} {k : BraidFamily S b} {l : BraidFamily S c}
  {h' : BraidFamily S a'} {k' : BraidFamily S b'} {l' : BraidFamily S c'}
  {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} {g : x ⟶ x'}

/-- The associator cell is natural in the three braided objects and in the object they pass. -/
theorem associatorCell_squareComm (σ : S.tensorHom p g ≫ h' x' ≅ h x ≫ S.tensorHom g p)
    (τ : S.tensorHom q g ≫ k' x' ≅ k x ≫ S.tensorHom g q)
    (υ : S.tensorHom r g ≫ l' x' ≅ l x ≫ S.tensorHom g r) :
    SquareComm (pasteNat (S.tensorNat (S.assocNat p q r) (idNat g))
        (tensorSquare σ (tensorSquare τ υ)))
      (pasteNat (tensorSquare (tensorSquare σ τ) υ) (S.tensorNat (idNat g) (S.assocNat p q r)))
      (associatorCell π h k l x).hom (associatorCell π h' k' l' x').hom := by
  simp only [associatorCell, tensorFamily, pentagonLeftIso, pentagonRightIso,
    TensorAssociator.whiskerTensorLeft, TensorAssociator.whiskerTensorRight,
    bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  repeat' first
    | simp only [Iso.symm_hom, Iso.symm_inv, Iso.refl_hom]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact leftComp_squareComm _ _
    | with_reducible exact leftComp_inv_squareComm _ _
    | with_reducible exact rightComp_squareComm _ _
    | with_reducible exact rightComp_inv_squareComm _ _
    | with_reducible exact S.tensorator_squareComm _ _ _ _
    | with_reducible exact S.tensorator_inv_squareComm _ _ _ _
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact S.assocUnitIso_squareComm _ _ _
    | with_reducible exact S.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible apply S.tensorHomIso_squareComm
    | with_reducible apply S.tensorHomIso_inv_squareComm

/-- The associator cell of three half-braided objects is natural in the object they pass. -/
theorem associatorCell_cellNatural (n : FamilySquares S h) (m : FamilySquares S k)
    (o : FamilySquares S l) :
    CellNatural (tensorFamilySquares (tensorFamilySquares n m) o)
      (tensorFamilySquares n (tensorFamilySquares m o)) (associatorCell π h k l) := by
  intro x x' g
  -- the legs `(1_a ⊗ 1_b) ⊗ 1_c` and `1_a ⊗ (1_b ⊗ 1_c)` against the identities
  let eL : S.tensorHom (S.tensorHom (𝟙 a) (𝟙 b)) (𝟙 c) ≅ 𝟙 (S.tensorObj (S.tensorObj a b) c) :=
    S.tensorHomIso (S.tensorIdIso a b) (Iso.refl (𝟙 c)) ≪≫ S.tensorIdIso _ c
  let eR : S.tensorHom (𝟙 a) (S.tensorHom (𝟙 b) (𝟙 c)) ≅ 𝟙 (S.tensorObj a (S.tensorObj b c)) :=
    S.tensorHomIso (Iso.refl (𝟙 a)) (S.tensorIdIso b c) ≪≫ S.tensorIdIso a _
  have hassoc : LegsComm (S.assocNat (𝟙 a) (𝟙 b) (𝟙 c)) (idNat (S.assocApp a b c)).symm
      eL.hom eR.hom := by
    have h := legsComm_naturality_id S.associator.hom ((a, b), c)
    have e₁ : ((tensorLeftAssoc S.tensor).mapId ((a, b), c)).hom = eL.hom := rfl
    have e₂ : ((tensorRightAssoc S.tensor).mapId ((a, b), c)).hom = eR.hom := by
      refine Eq.trans (b := (((Pseudofunctor.id M).prod S.tensor).comp S.tensor).map₂
        (𝟙 ((Prod.reassoc M M M).map (𝟙 ((a, b), c)))) ≫ eR.hom) rfl ?_
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [← e₁, ← e₂]
    exact h
  have hL : LegsComm (tensorSquare (tensorSquare (n g) (m g)) (o g))
      (tensorFamilySquares (tensorFamilySquares n m) o g)
      (S.tensor.map₂ (eL.hom ×ₘ 𝟙 g)) (S.tensor.map₂ (𝟙 g ×ₘ eL.hom)) := by
    have h := (legsComm_tensorSquare (S.tensorIdIso a b).hom (𝟙 (𝟙 c)) (𝟙 g)
      (legsComm_tensorFamilySquares n m g) (legsComm_id (o g))).comp
      (legsComm_tensorFamilySquares (tensorFamilySquares n m) o g)
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp] at h
    convert h using 3 <;> exact Prod.ext (by first | rfl | simp) (by first | rfl | simp)
  have hR : LegsComm (tensorSquare (n g) (tensorSquare (m g) (o g)))
      (tensorFamilySquares n (tensorFamilySquares m o) g)
      (S.tensor.map₂ (eR.hom ×ₘ 𝟙 g)) (S.tensor.map₂ (𝟙 g ×ₘ eR.hom)) := by
    have h := (legsComm_tensorSquare (𝟙 (𝟙 a)) (S.tensorIdIso b c).hom (𝟙 g)
      (legsComm_id (n g)) (legsComm_tensorFamilySquares m o g)).comp
      (legsComm_tensorFamilySquares n (tensorFamilySquares m o) g)
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp] at h
    convert h using 3 <;> exact Prod.ext (by first | rfl | simp) (by first | rfl | simp)
  exact (associatorCell_squareComm π (n g) (m g) (o g)).of_legsComm_iso
    (S.tensorHomIso eL (Iso.refl g)) (S.tensorHomIso (Iso.refl g) eR)
    ((legsComm_interchange _ g eL eR hassoc).pasteNat hR)
    (hL.pasteNat (legsComm_interchange' _ g eL eR hassoc))

end HigherFusion

end
