/-
Points commute with the transparent endomorphisms of the unit of the Drinfeld centre.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Braided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Transparent
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Commuting

/-!
# Points commute with transparent endomorphisms

Let `f` be an endomorphism of the unit of the Drinfeld centre which is transparent at the unit and
at an object `b`.  Then the 1-morphisms from the unit to `b` commute with the endomorphism of the
unit below `f`.

## Main result

* `FurtherProofs.EmergentFermions.commutesWith_of_isTransparentAt`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- The trivialisation of the double braiding with a transparent endomorphism, below. -/
theorem IsTransparentAt.exists_squareComm {L : CentreLaws MC} {f : L.unitObj ⟶ L.unitObj}
    {b : HalfBraided MC} (hb : IsTransparentAt L.braided f b) :
    ∃ η : L.unitObj.braiding.app b.obj ≫ b.braiding.app L.unitObj.obj ≅ 𝟙 _,
      SquareComm (pasteNat (TwoHalfBraiding.Hom.cell f b.obj)
        (b.braiding.squares (TwoHalfBraiding.Hom.hom f))) (idNat _) η.hom η.hom := by
  obtain ⟨η, hη⟩ := hb
  let ε : L.unitObj.braiding.app b.obj ≫ b.braiding.app L.unitObj.obj ≅
      𝟙 (MC.tensorObj L.unitObj.obj b.obj) :=
    ⟨η.hom.1, η.inv.1, congrArg Subtype.val η.hom_inv_id, congrArg Subtype.val η.inv_hom_id⟩
  have h : (pasteNat (crossSquare L.unitObj.braiding.squares (TwoHalfBraiding.Hom.cell f) (𝟙 b.obj))
      (crossSquare b.braiding.squares (idCell b.braiding.app) (TwoHalfBraiding.Hom.hom f))).hom ≫
        ε.hom ▷ MC.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 b.obj) ≫ (λ_ _).hom =
          MC.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 b.obj) ◁ ε.hom ≫ (ρ_ _).hom :=
    congrArg Subtype.val hη
  rw [crossSquare_id, crossSquare_idCell] at h
  refine ⟨ε, ?_⟩
  unfold SquareComm
  rw [idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact h.symm

/-- Natural cells over `f` pass the squares at a 1-morphism `g`, read along `f`. -/
theorem squareComm_of_cellNatural {a a' x x' : M} {h : BraidFamily MC.toTensorAssociator a}
    {h' : BraidFamily MC.toTensorAssociator a'} {n : FamilySquares MC.toTensorAssociator h}
    {n' : FamilySquares MC.toTensorAssociator h'} {f : a ⟶ a'}
    {γ : CellOver MC.toTensorAssociator h h' f} (hγ : CellNatural n n' γ) (g : x ⟶ x') :
    SquareComm (pasteNat (MC.tensorInterchange f g) (γ x'))
      (pasteNat (γ x) (MC.tensorInterchange g f).symm) (n g).hom (n' g).hom := by
  have h1 := hγ g
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h1
  unfold SquareComm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  rw [← cancel_epi ((α_ _ _ _).inv ≫ (MC.tensorInterchange f g).inv ▷ h' x' ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc]
  rw [← reassoc_of% h1]
  simp

/-- Let `f` be transparent at the unit, and let the double braiding of the unit with `b` have a
trivialisation that commutes with `f` along a 1-morphism `g` from the unit to `b`. Then `g` commutes
with the endomorphism below `f`. -/
theorem commutesWith_of_squareComm (L : CentreLaws MC) {f : L.unitObj ⟶ L.unitObj}
    (hU : IsTransparentAt L.braided f L.unitObj) {b : HalfBraided MC}
    {g : MC.tensorUnit.unit ⟶ b.obj}
    (ε : L.unitObj.braiding.app b.obj ≫ b.braiding.app L.unitObj.obj ≅ 𝟙 _)
    (hε : SquareComm (pasteNat (MC.tensorInterchange (TwoHalfBraiding.Hom.hom f) g)
        (pasteNat (TwoHalfBraiding.Hom.cell f b.obj)
          (b.braiding.squares (TwoHalfBraiding.Hom.hom f))))
      (pasteNat (MC.tensorInterchange (TwoHalfBraiding.Hom.hom f) g) (idNat _))
      (MC.tensorHom (𝟙 _) g ◁ ε.hom) (MC.tensorHom (𝟙 _) g ◁ ε.hom)) :
    CommutesWith (fun p => p = TwoHalfBraiding.Hom.hom f) L.unitObj.braiding.squares
      b.braiding.squares g := by
  obtain ⟨η, hη⟩ := hU.exists_squareComm
  -- the cell at the unit, behind the half-braiding of the unit with itself
  let K := (α_ (L.unitObj.braiding.app L.unitObj.obj) (L.unitObj.braiding.app L.unitObj.obj)
      (MC.tensorHom (𝟙 _) g)).symm ≪≫ whiskerRightIso η _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ ε.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (L.unitObj.braiding.squares g) _ ≪≫
    α_ (L.unitObj.braiding.app L.unitObj.obj) _ _
  let n := MC.tensorInterchange (TwoHalfBraiding.Hom.hom f) g
  have h : SquareComm _ _ K.hom K.hom :=
    (SquareComm.associator_inv (TwoHalfBraiding.Hom.cell f L.unitObj.obj)
      (L.unitObj.braiding.squares (TwoHalfBraiding.Hom.hom f)) n).comp <|
    (hη.whiskerRight n).comp <| (SquareComm.leftUnitor_hom n).comp <|
    ((SquareComm.rightUnitor_hom n).inv (ρ_ _) (ρ_ _)).comp <|
    (hε.inv (whiskerLeftIso _ ε) (whiskerLeftIso _ ε)).comp <|
    (SquareComm.associator_inv n _ _).comp <|
    ((squareComm_of_cellNatural (TwoHalfBraiding.Hom.natural f) g).whiskerRight
      (b.braiding.squares (TwoHalfBraiding.Hom.hom f))).comp <|
    SquareComm.associator_hom _ _ _
  have hz := isEquivalence_app L.unitObj.braiding L.unitObj.obj
  obtain ⟨e, ⟨i⟩, ⟨j⟩⟩ := id hz
  let E := (Equivalence.mkOfAdjointifyCounit i j).precompEquivalence
    (MC.tensorObj L.unitObj.obj b.obj)
  let γ := E.functor.preimageIso K
  have hγ : L.unitObj.braiding.app L.unitObj.obj ◁ γ.hom = K.hom := E.functor.map_preimage K.hom
  rw [← hγ] at h
  refine ⟨γ.symm, ?_⟩
  rintro _ rfl
  exact (h.cancel_left (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hz _ _)
    (TwoHalfBraiding.Hom.cell f L.unitObj.obj)).inv _ _

/-- **Points commute with transparent endomorphisms** of the unit. -/
theorem commutesWith_of_isTransparentAt (L : CentreLaws MC) {f : L.unitObj ⟶ L.unitObj}
    (hU : IsTransparentAt L.braided f L.unitObj) {b : HalfBraided MC}
    (hb : IsTransparentAt L.braided f b) (g : MC.tensorUnit.unit ⟶ b.obj) :
    CommutesWith (fun p => p = TwoHalfBraiding.Hom.hom f) L.unitObj.braiding.squares
      b.braiding.squares g := by
  obtain ⟨ε, hε⟩ := hb.exists_squareComm
  exact commutesWith_of_squareComm L hU ε (hε.whiskerLeft _)

end FurtherProofs.EmergentFermions
end
