/-
1-morphisms to the unit next to an object, and their images under a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.HomomorphismUnitNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SplitCounit

/-!
# Tensor products with a 1-morphism to the unit

A 1-morphism `l : p ⟶ 𝟙` gives 1-morphisms `c ⊗ p ⟶ c`, natural in `c`.  A monoidal homomorphism
carries them to those of the image of `l`.

## Main results

* `FurtherProofs.EmergentFermions.toObject`, `toObjectNat`: the 1-morphisms `c ⊗ p ⟶ c`
* `FurtherProofs.EmergentFermions.imageToObjectIso`: their images, naturally
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory TensorComparison
open scoped CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Cap

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {S : TensorAssociator B} (U : TensorUnit S) {p : B}
  (l : p ⟶ U.unit)

/-- A 1-morphism to the unit next to an object. -/
def toObject (c : B) : S.tensorObj c p ⟶ c := S.tensorHom (𝟙 c) l ≫ U.rApp c

/-- It is natural in the object. -/
def toObjectNat {j : p ⟶ p} (e : j ≅ 𝟙 p) {a b : B} (f : a ⟶ b) :
    S.tensorHom f j ≫ toObject U l b ≅ toObject U l a ≫ f :=
  pasteNat (S.tensorNat (idNat f) (whiskerRightIso e l ≪≫ λ_ l ≪≫ (ρ_ l).symm)) (U.rNat f)

theorem toObjectNat_legs {j : p ⟶ p} (e : j ≅ 𝟙 p) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    LegsComm (toObjectNat U l e f) (toObjectNat U l e g) (S.tensor.map₂ (η ×ₘ 𝟙 j)) η :=
  LegsComm.pasteNat (S.tensorNat_legs (LegsComm.idNat η) (LegsComm.refl _))
    (U.rightUnitor.hom.naturality_naturality η)

theorem hasSplitCounit_toObject (h : HasSplitCounit l) (c : B) : HasSplitCounit (toObject U l c) :=
  HasSplitCounit.comp (h.map ((Bicategory.Prod.sectR c B).toPseudofunctor.comp S.tensor))
    (hasSplitCounit_of_isEquivalence ⟨U.rInvApp c, ⟨(U.rUnitIso c).symm⟩, ⟨U.rCounitIso c⟩⟩)

end Cap

section Image

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}
  (H : MonoidalHomomorphism MB MB') {p : B} (l : p ⟶ MB.tensorUnit.unit)

/-- The image of a 1-morphism to the unit. -/
def imageToUnit : H.obj p ⟶ MB'.tensorUnit.unit := H.map l ≫ H.ι.inv

/-- The comparison of the units undoes its inverse. -/
def imageToUnitIso : H.map l ≅ imageToUnit H l ≫ H.ι.hom :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ H.ι.counit.symm ≪≫ (α_ _ _ _).symm

/-- It commutes with the squares of trivialised 1-morphisms. -/
theorem imageToUnitIso_squareComm {j : p ⟶ p} (e : j ≅ 𝟙 p) :
    SquareComm (H.mapSquare (whiskerRightIso e l ≪≫ λ_ l ≪≫ (ρ_ l).symm))
      (pasteNat (whiskerRightIso (H.map₂Iso e ≪≫ H.mapId p) (imageToUnit H l) ≪≫ λ_ _ ≪≫
        (ρ_ _).symm) (λ_ H.ι.hom ≪≫ (ρ_ H.ι.hom).symm ≪≫
          whiskerLeftIso H.ι.hom (H.mapId MB.tensorUnit.unit).symm))
      (imageToUnitIso H l).hom (imageToUnitIso H l).hom := by
  have r : H.map₂ (ρ_ l).inv ≫ (H.mapComp l (𝟙 _)).hom =
      (ρ_ (H.map l)).inv ≫ H.map l ◁ (H.mapId _).inv := by
    rw [H.mapComp_id_right_hom, ← H.map₂_comp_assoc, Iso.inv_hom_id, H.map₂_id, Category.id_comp]
  have h : (H.mapSquare (whiskerRightIso e l ≪≫ λ_ l ≪≫ (ρ_ l).symm)).hom =
      (H.map₂ e.hom ≫ (H.mapId p).hom) ▷ H.map l ≫ (λ_ (H.map l)).hom ≫ (ρ_ (H.map l)).inv ≫
        H.map l ◁ (H.mapId MB.tensorUnit.unit).inv := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      whiskerRightIso_hom, PrelaxFunctor.map₂_comp, H.map₂_whisker_right, H.map₂_left_unitor,
      Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight, r]
  unfold SquareComm
  rw [h]
  simp only [imageToUnitIso, imageToUnit, pasteNat, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  generalize H.map₂ e.hom ≫ (H.mapId p).hom = t
  calc
    _ = 𝟙 _ ⊗≫ (H.map j ◁ (H.map l ◁ H.ι.counit.inv) ≫ t ▷ (H.map l ≫ H.ι.inv ≫ H.ι.hom)) ⊗≫
          (H.map l ≫ H.ι.inv ≫ H.ι.hom) ◁ (H.mapId MB.tensorUnit.unit).inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ t ▷ H.map l ⊗≫ H.map l ◁ (H.ι.counit.inv ▷ 𝟙 _ ≫
          (H.ι.inv ≫ H.ι.hom) ◁ (H.mapId MB.tensorUnit.unit).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Images of 1-morphisms to the unit next to images. -/
def imageToObjectIso (c : B) : H.χApp c p ≫ H.map (toObject MB.tensorUnit l c) ≅
    toObject MB'.tensorUnit (imageToUnit H l) (H.obj c) :=
  whiskerLeftIso _ (H.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (χNat H.χ.hom (𝟙 c) l).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (MB'.tensorHomIso (H.mapId c ≪≫ (λ_ _).symm) (imageToUnitIso H l) ≪≫
      (tensorator MB'.tensor _ _ _ _).symm) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (H.δ c)

theorem imageToObjectIso_squareComm {j : p ⟶ p} (e : j ≅ 𝟙 p) {a b : B} (f : a ⟶ b) :
    SquareComm (pasteNat (χNat H.χ.hom f j) (H.mapSquare (toObjectNat MB.tensorUnit l e f)))
      (toObjectNat MB'.tensorUnit (imageToUnit H l) (H.map₂Iso e ≪≫ H.mapId p) (H.map f))
      (imageToObjectIso H l a).hom (imageToObjectIso H l b).hom := by
  have h₁ := SquareComm.mapComp_hom H.toPseudofunctor
    (MB.tensorNat (idNat f) (whiskerRightIso e l ≪≫ λ_ l ≪≫ (ρ_ l).symm)) (MB.tensorUnit.rNat f)
  have h₂ := χNat_inv_squareComm H.χ.hom (idNat f) (whiskerRightIso e l ≪≫ λ_ l ≪≫ (ρ_ l).symm)
  have h₃ := MB'.tensorHomIso_squareComm (e := H.mapId a ≪≫ (λ_ _).symm)
    (e' := H.mapId b ≪≫ (λ_ _).symm) ((SquareComm.mapId_hom H.toPseudofunctor f).comp
      (SquareComm.leftUnitor_inv (idNat (H.map f)))) (imageToUnitIso_squareComm H l e)
  have h₄ := h₃.comp (MB'.tensorator_inv_squareComm _ _ _ _)
  have h₅ : SquareComm _ _ (H.δ a).hom (H.δ b).hom := H.δ_naturality f
  have h := (h₁.whiskerLeft (χNat H.χ.hom f j)).comp ((SquareComm.associator_inv _ _ _).comp
    ((h₂.whiskerRight _).comp ((SquareComm.associator_hom _ _ _).comp ((h₄.whiskerRight _).comp
      ((SquareComm.associator_hom _ _ _).comp (h₅.whiskerLeft _))))))
  exact h

end Image

end FurtherProofs.EmergentFermions

end
