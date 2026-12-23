/-
The squares of a half-braiding with the endofunctors are natural.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor

/-!
# The squares of a half-braiding with the endofunctors

A half-braiding of a module 2-functor `X` over the endofunctors consists of module transformations
`h_Y`. So `h_Y` has a square with every endofunctor `G`. The naturality cells of the half-braiding
are modifications of module transformations. So these squares are natural in `Y`.

* `FurtherProofs.EmergentFermions.squareComm_natSquare`: the squares are natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (G : P ⥤ᵖ Q)

/-- A cube read on two of its parallel squares. -/
theorem core_squareComm_of_legsComm {a b c d a' b' c' d' : Q} {L : a ⟶ b} {h' : b ⟶ d}
    {h : a ⟶ c} {R : c ⟶ d} {L' : a' ⟶ b'} {h₂' : b' ⟶ d'} {h₂ : a' ⟶ c'} {R' : c' ⟶ d'}
    {ya : a ⟶ a'} {yb : b ⟶ b'} {yc : c ⟶ c'} {yd : d ⟶ d'} {W : L ≫ h' ≅ h ≫ R}
    {W' : L' ≫ h₂' ≅ h₂ ≫ R'} {L₁ : L ≫ yb ≅ ya ≫ L'} {R₂ : R ≫ yd ≅ yc ≫ R'}
    {A : h ≫ yc ≅ ya ≫ h₂} {A' : h' ≫ yd ≅ yb ≫ h₂'}
    (H : LegsComm (sqVPaste L₁ A') (sqVPaste A R₂) W.hom W'.hom) :
    SquareComm (pasteNat W R₂) (pasteNat L₁ W') A.hom A'.hom := by
  unfold LegsComm at H
  unfold SquareComm
  rw [← cancel_epi (α_ L h' yd).hom, ← cancel_mono (α_ ya h₂ R').hom]
  simpa [pasteNat, sqVPaste] using H.symm

/-- The naturality of a square with padded sides, read without the padding. -/
theorem core_naturalLegs {a b c d : P} {L₀ L : a ⟶ b} {h' : b ⟶ d} {h : a ⟶ c} {R₀ R : c ⟶ d}
    (N : L₀ ≫ h' ≅ h ≫ R₀) (l : L₀ ≅ L) (r : R₀ ≅ R) {a' b' c' d' : Q} {K₀ K : a' ⟶ b'}
    {e' : b' ⟶ d'} {e : a' ⟶ c'} {J₀ J : c' ⟶ d'} (N₂ : K₀ ≫ e' ≅ e ≫ J₀) (l₂ : K₀ ≅ K)
    (r₂ : J₀ ≅ J) {ya : G.obj a ⟶ a'} {yb : G.obj b ⟶ b'} {yc : G.obj c ⟶ c'} {yd : G.obj d ⟶ d'}
    {SL : G.map (L₀ ≫ h') ≫ yd ≅ ya ≫ K₀ ≫ e'} {SR : G.map (h ≫ R₀) ≫ yd ≅ ya ≫ e ≫ J₀}
    {AL : G.map L₀ ≫ yb ≅ ya ≫ K₀} {L₁ : G.map L ≫ yb ≅ ya ≫ K} {A' : G.map h' ≫ yd ≅ yb ≫ e'}
    {A : G.map h ≫ yc ≅ ya ≫ e} {AR : G.map R₀ ≫ yd ≅ yc ≫ J₀} {R₂ : G.map R ≫ yd ≅ yc ≫ J}
    (H : LegsComm SL SR (G.map₂ N.hom) N₂.hom)
    (HL : LegsComm SL (sqVPaste AL A') (G.mapComp L₀ h').hom (𝟙 _))
    (HR : LegsComm SR (sqVPaste A AR) (G.mapComp h R₀).hom (𝟙 _))
    (hl : LegsComm AL L₁ (G.map₂ l.hom) l₂.hom) (hr : LegsComm AR R₂ (G.map₂ r.hom) r₂.hom) :
    SquareComm (pasteNat (G.mapSquare (whiskerRightIso l.symm h' ≪≫ N ≪≫ whiskerLeftIso h r)) R₂)
      (pasteNat L₁ (whiskerRightIso l₂.symm e' ≪≫ N₂ ≪≫ whiskerLeftIso e r₂)) A.hom A'.hom := by
  refine core_squareComm_of_legsComm ?_
  have h₁ := (LegsComm.inv (G.mapComp L₀ h') (Iso.refl _) HL).comp (H.comp HR)
  have h₂ : LegsComm (sqVPaste L₁ A') (sqVPaste AL A') (G.map₂ l.inv ▷ G.map h' ≫ G.map L₀ ◁ 𝟙 _)
      (l₂.inv ▷ e' ≫ K₀ ◁ 𝟙 _) :=
    (LegsComm.inv (G.map₂Iso l) l₂ hl).sqVPaste (LegsComm.refl A')
  have h₃ : LegsComm (sqVPaste A AR) (sqVPaste A R₂) (𝟙 _ ▷ G.map R₀ ≫ G.map h ◁ G.map₂ r.hom)
      (𝟙 _ ▷ J₀ ≫ e ◁ r₂.hom) := (LegsComm.refl A).sqVPaste hr
  refine (h₂.comp (h₁.comp h₃)).of_eq ?_ ?_
  · simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂_comp, whiskerRightIso_hom, whiskerLeftIso_hom, G.map₂_whisker_right,
      G.map₂_whisker_left, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.comp_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  · simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Y Y' : LinearModuleEnd k (evalModule k A)}
  {h : BraidFamily (OppEnd.monoidal k (evalModule k A)).toTensorAssociator P}

/-- **The squares of a half-braiding with an endofunctor are natural in the module 2-functor.** -/
theorem squareComm_natSquare
    (n : FamilySquares (OppEnd.monoidal k (evalModule k A)).toTensorAssociator h) (φ : Y ⟶ Y')
    (G : LinearModuleEnd k A) (m : M) : SquareComm
      (pasteNat (G.1.toPseudofunctor.mapSquare (natSquare k (evalModule k A) n φ m))
        (pasteNat (actionSquare φ.hom G (P.1.obj m))
          (φ.hom.trans.naturality (P.1.χApp G m)).symm))
      (pasteNat (pasteNat (exchangeNat P.1 G (φ.hom.trans.app m))
          (P.1.toPseudofunctor.mapSquare (actionSquare φ.hom G m)))
        (natSquare k (evalModule k A) n φ (G.1.obj m)))
      (actionSquare (h Y).hom G m).hom (actionSquare (h Y').hom G m).hom :=
  core_naturalLegs (P := M) (Q := M) G.1.toPseudofunctor (cellIso k (evalModule k A) (n φ) m)
    (OppEnd.readLeft k (evalModule k A) P φ m) (OppEnd.readRight k (evalModule k A) φ P m)
    (cellIso k (evalModule k A) (n φ) (G.1.obj m))
    (OppEnd.readLeft k (evalModule k A) P φ (G.1.obj m))
    (OppEnd.readRight k (evalModule k A) φ P (G.1.obj m))
    ((isModuleModification_iff _).1 (n φ).hom.hom.2 G m)
    (actionSquare_comp _ (h Y').hom G m) (actionSquare_comp (h Y).hom _ G m)
    (actionSquare_tensorLeft P φ G m) (actionSquare_tensorRight φ P G m)

end FurtherProofs.EmergentFermions

end
