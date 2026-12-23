/-
1-morphisms of the Drinfeld centre that commute with a class of endomorphisms of the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# 1-morphisms that commute with endomorphisms of the unit

A half-braiding of an object `a` has a square for every endomorphism `p` of the unit object. Let `N`
be a class of such endomorphisms. A 1-morphism `f : a ⟶ a'` commutes with `N` when it has a cell at
the unit object that is natural for the endomorphisms in `N`: this is a part of the naturality that
a 1-morphism of the Drinfeld centre has.

## Main results

* `CommutesWith`: a 1-morphism commutes with a class of endomorphisms of the unit.
* `CommutesWith.comp`, `CommutesWith.tensor`: such 1-morphisms are closed under composites and
  tensor products.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- A 1-morphism `f` between objects with families of 1-morphisms past all objects **commutes with**
a class `N` of endomorphisms of the unit when it has a cell at the unit that is natural for them. -/
def CommutesWith (N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) {a a' : M}
    {h : BraidFamily MC.toTensorAssociator a} {h' : BraidFamily MC.toTensorAssociator a'}
    (n : FamilySquares MC.toTensorAssociator h) (n' : FamilySquares MC.toTensorAssociator h')
    (f : a ⟶ a') : Prop :=
  ∃ γ : MC.tensorHom f (𝟙 MC.tensorUnit.unit) ≫ h' MC.tensorUnit.unit ≅
      h MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) f,
    ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, N p →
      MC.tensorHom (𝟙 a) p ◁ γ.hom ≫ (pasteNat (n p) (MC.tensorInterchange p f)).hom =
        (pasteNat (MC.tensorInterchange f p).symm (n' p)).hom ≫ γ.hom ▷ MC.tensorHom p (𝟙 a')

variable {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} {a a' a'' b b' : M}
  {h : BraidFamily MC.toTensorAssociator a} {h' : BraidFamily MC.toTensorAssociator a'}
  {h'' : BraidFamily MC.toTensorAssociator a''} {l : BraidFamily MC.toTensorAssociator b}
  {l' : BraidFamily MC.toTensorAssociator b'}
  {n : FamilySquares MC.toTensorAssociator h} {n' : FamilySquares MC.toTensorAssociator h'}
  {n'' : FamilySquares MC.toTensorAssociator h''} {m : FamilySquares MC.toTensorAssociator l}
  {m' : FamilySquares MC.toTensorAssociator l'}

/-- A 1-morphism with natural cells commutes with every class. -/
theorem CommutesWith.of_cellNatural {f : a ⟶ a'} {γ : CellOver MC.toTensorAssociator h h' f}
    (hγ : CellNatural n n' γ) : CommutesWith N n n' f :=
  ⟨γ _, fun p _ => hγ p⟩

/-- Composites of 1-morphisms that commute with `N` commute with `N`. -/
theorem CommutesWith.comp {f : a ⟶ a'} {g : a' ⟶ a''} (hf : CommutesWith N n n' f)
    (hg : CommutesWith N n' n'' g) : CommutesWith N n n'' (f ≫ g) := by
  obtain ⟨γ, hγ⟩ := hf
  obtain ⟨δ, hδ⟩ := hg
  refine ⟨whiskerRightIso (rightComp f g _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ δ ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso γ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (leftComp _ f g).symm,
    fun p hp => ?_⟩
  have h₁ : SquareComm (pasteNat (MC.tensorInterchange f p).symm (n' p))
      (pasteNat (n p) (MC.tensorInterchange p f)) γ.hom γ.hom := hγ p hp
  have h₂ : SquareComm (pasteNat (MC.tensorInterchange g p).symm (n'' p))
      (pasteNat (n' p) (MC.tensorInterchange p g)) δ.hom δ.hom := hδ p hp
  have hr := rightComp_squareComm (S := MC.toTensorAssociator) (p := p) (idNat f).symm
    (idNat g).symm
  have hl := leftComp_inv_squareComm (S := MC.toTensorAssociator) (p := p) (idNat f).symm
    (idNat g).symm
  rw [pasteNat_idNat_symm, ← tensorInterchange_symm_eq, ← tensorInterchange_symm_eq,
    ← tensorInterchange_symm_eq] at hr
  rw [pasteNat_idNat_symm, ← tensorInterchange_eq, ← tensorInterchange_eq,
    ← tensorInterchange_eq] at hl
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (hr.whiskerRight (n'' p)).comp <| (SquareComm.associator_hom _ _ _).comp <|
    (h₂.whiskerLeft _).comp <| (SquareComm.associator_inv _ _ _).comp <|
    (h₁.whiskerRight _).comp <| (SquareComm.associator_hom _ _ _).comp (hl.whiskerLeft (n p))

/-- Tensor products of 1-morphisms that commute with `N` commute with `N`. -/
theorem CommutesWith.tensor {f : a ⟶ a'} {g : b ⟶ b'} (hf : CommutesWith N n n' f)
    (hg : CommutesWith N m m' g) :
    CommutesWith N (tensorFamilySquares n m) (tensorFamilySquares n' m') (MC.tensorHom f g) := by
  obtain ⟨γ, hγ⟩ := hf
  obtain ⟨δ, hδ⟩ := hg
  refine ⟨pasteNat (MC.assocNat f g (𝟙 _)) (pasteNat (MC.tensorNat (idNat f) δ)
    (pasteNat (MC.assocInvNat f (𝟙 _) g) (pasteNat (MC.tensorNat γ (idNat g))
      (MC.assocNat (𝟙 _) f g)))), fun p hp => ?_⟩
  have h₁ : SquareComm (pasteNat (MC.tensorInterchange f p).symm (n' p))
      (pasteNat (n p) (MC.tensorInterchange p f)) γ.hom γ.hom := hγ p hp
  have h₂ : SquareComm (pasteNat (MC.tensorInterchange g p).symm (m' p))
      (pasteNat (m p) (MC.tensorInterchange p g)) δ.hom δ.hom := hδ p hp
  rw [tensorInterchange_symm_eq, tensorInterchange_eq] at h₁ h₂
  have hT := (MC.assocNat_squareComm (idNat f).symm (idNat g).symm (idNat p)).pasteNat_cube <|
    (tensorNat_cube (idNat_cube f) h₂).pasteNat_cube <|
    (MC.assocInvNat_squareComm (idNat f).symm (idNat p) (idNat g).symm).pasteNat_cube <|
    (tensorNat_cube h₁ (idNat_cube g)).pasteNat_cube <|
    MC.assocNat_squareComm (idNat p) (idNat f).symm (idNat g).symm
  exact hT.of_legsComm_iso (MC.tensorHomIso (MC.tensorIdIso a b) (Iso.refl p))
    (MC.tensorHomIso (Iso.refl p) (MC.tensorIdIso a' b'))
    ((legsComm_interchange _ p _ _ (legsComm_tensorNat_idNat_symm f g)).pasteNat
      (legsComm_tensorFamilySquares n' m' p))
    ((legsComm_tensorFamilySquares n m p).pasteNat
      (legsComm_interchange' _ p _ _ (legsComm_tensorNat_idNat_symm f g)))

end FurtherProofs.EmergentFermions

end
