/-
Three half-braided objects in the opposite order, compared through the braiding.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Hexagonators
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Merging

/-!
# Three half-braided objects in the opposite order

The braiding of the centre reverses three half-braided objects in two ways. They agree, by the
naturality of the braiding and its composition law. For half-braided endofunctors of a module
2-category this comparison reads as that of the exchanges with the action.

* `FurtherProofs.EmergentFermions.CentreLaws.braidTriple`: the two ways agree.
* `FurtherProofs.EmergentFermions.sharpTripleApp`: the comparison of the exchanges.
* `FurtherProofs.EmergentFermions.reads_braidTriple`: the first reads as the second.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A naturality square, a cancellation, a monoidality cell and a composite braiding pasted. -/
def triplePaste {o o₁ o₂ o₃ o₄ p₁ p₂ q₁ q₂ : B} {a₁ : o ⟶ o₁} {f : o₁ ⟶ o₂} {b : o₂ ⟶ o₃}
    {a₄ : o₃ ⟶ o₄} {b' : o₁ ⟶ p₁} {g : p₁ ⟶ o₃} {a₂ : p₁ ⟶ p₂} {a₂' : p₂ ⟶ p₁} {h : o ⟶ q₁}
    {a₃ : q₁ ⟶ q₂} {c : q₂ ⟶ p₂} {d : q₁ ⟶ o₄} (N : f ≫ b ≅ b' ≫ g) (η : 𝟙 p₁ ≅ a₂ ≫ a₂')
    (R : a₁ ≫ b' ≫ a₂ ≅ h ≫ a₃ ≫ c) (κ : d ≅ a₃ ≫ c ≫ a₂' ≫ g ≫ a₄) :
    a₁ ≫ f ≫ b ≫ a₄ ≅ h ≫ d :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso N a₄) ≪⊗≫
    whiskerLeftIso (a₁ ≫ b') (whiskerRightIso η (g ≫ a₄)) ≪⊗≫
    whiskerRightIso R (a₂' ≫ g ≫ a₄) ≪⊗≫ whiskerLeftIso h κ.symm

/-- The pasting read. -/
theorem core_triplePaste {o o₁ o₃ p₂ : B} {a₁ : o ⟶ o} {f : o ⟶ o₁} {b : o₁ ⟶ o₃}
    {a₄ : o₃ ⟶ o₃} {b' : o ⟶ p₂} {g : p₂ ⟶ o₃} {a₂ : p₂ ⟶ p₂} {a₂' : p₂ ⟶ p₂} {q₁ : B} {h : o ⟶ q₁}
    {a₃ : q₁ ⟶ q₁} {c : q₁ ⟶ p₂} {d : q₁ ⟶ o₃} (N : f ≫ b ≅ b' ≫ g) (η : 𝟙 p₂ ≅ a₂ ≫ a₂')
    (R : a₁ ≫ b' ≫ a₂ ≅ h ≫ a₃ ≫ c) (κ : d ≅ a₃ ≫ c ≫ a₂' ≫ g ≫ a₄)
    {p : o ⟶ o₁} {q : o₁ ⟶ o₃} {x : o ⟶ q₁} {y : q₁ ⟶ p₂} {z : p₂ ⟶ o₃}
    {ea₁ : a₁ ≅ 𝟙 o} {ef : f ≅ p} {eb : b ≅ q} {ea₄ : a₄ ≅ 𝟙 o₃} {eb' : b' ≅ x ≫ y} {eg : g ≅ z}
    {ea₂ : a₂ ≅ 𝟙 p₂} {ea₂' : a₂' ≅ 𝟙 p₂} {eh : h ≅ x} {ea₃ : a₃ ≅ 𝟙 q₁} {ec : c ≅ y}
    {N' : p ≫ q ≅ (x ≫ y) ≫ z}
    (hN : Reads N.hom (readComp ef eb) (readComp eb' eg) N'.hom)
    (hη : Reads η.hom (Iso.refl _) (readComp ea₂ ea₂') (λ_ (𝟙 p₂)).inv)
    (hR : Reads R.hom (readComp ea₁ (readComp eb' ea₂)) (readComp eh (readComp ea₃ ec))
      (passTensorCell x y)) :
    Reads (triplePaste N η R κ).hom (readComp ea₁ (readComp ef (readComp eb ea₄)))
      (readComp eh (κ ≪≫ readComp ea₃ (readComp ec (readComp ea₂' (readComp eg ea₄))) ≪≫
        readDrop y z))
      ((λ_ (p ≫ q ≫ 𝟙 o₃)).hom ≫ p ◁ (ρ_ q).hom ≫ N'.hom ≫ (α_ x y z).hom) := by
  have hκ : Reads κ.inv (readComp ea₃ (readComp ec (readComp ea₂' (readComp eg ea₄))))
      (κ ≪≫ readComp ea₃ (readComp ec (readComp ea₂' (readComp eg ea₄))) ≪≫ readDrop y z)
      (readDrop y z).hom := by
    simp only [Reads, Iso.trans_hom, Iso.inv_hom_id_assoc]
  simp only [triplePaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.id_comp,
    Category.assoc]
  apply Reads.of_eq
  case e => rfl
  case h =>
    repeat' first
      | with_reducible exact hN
      | with_reducible exact hη
      | with_reducible exact hR
      | with_reducible exact hκ
      | with_reducible exact Reads.associator
      | with_reducible exact Reads.associator_inv
      | with_reducible exact Reads.leftUnitor
      | with_reducible exact Reads.leftUnitor_inv
      | with_reducible exact Reads.id
      | with_reducible apply Reads.comp
      | with_reducible apply Reads.whiskerLeft
      | with_reducible apply Reads.whiskerRight
  case e' =>
    simp only [passTensorCell, readDrop, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

/-- A cell read further at its first end. -/
theorem core_readsFurtherEnd {a b c : B} {f g : a ⟶ c} {b' b₁ : a ⟶ b} {t : b ⟶ c} {z : b ⟶ c}
    {η : f ⟶ b' ≫ t} {ef : f ≅ g} {l : t ≅ z} {η' : g ⟶ b' ≫ z} (s : b' ≅ b₁)
    (h : Reads η ef (readComp (Iso.refl b') l) η') :
    Reads η ef (readComp s l) (η' ≫ s.hom ▷ z) := by
  unfold Reads at h ⊢
  rw [← Category.assoc, ← h]
  simp [readComp, whisker_exchange]

end Plain

section Triple

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}

namespace CentreLaws

variable (L : CentreLaws MC) (X Y Z : HalfBraided MC)

/-- The braiding of a tensor product of half-braided objects is composed of those of the factors. -/
def braidComposite : L.braidApp (L.tensor.obj (X, Y)) Z ≅
    L.tensorAssociator.assocApp X Y Z ≫ L.tensorAssociator.tensorHom (𝟙 X) (L.braidApp Y Z) ≫
      L.tensorAssociator.assocInvApp X Z Y ≫
        L.tensorAssociator.tensorHom (L.braidApp X Z) (𝟙 Y) ≫ L.tensorAssociator.assocApp Z X Y :=
  HalfBraided.isoMk (Iso.refl _) ((congrArg (fun t => CellCompatible t _ _)
    (L.braidingCell_composite X.braiding Y.braiding Z.braiding
      (TwoHalfBraiding.Hom.cell (L.tensorAssociator.assocInvApp X Z Y))
        (L.tensorAssociator.assocUnitIso X Z Y).hom.2)).mpr (CellCompatible.id _))

/-- A half-braided object passes the braiding of two others. -/
def braidSquare {W W' : HalfBraided MC} (f : W ⟶ W') :
    L.tensorAssociator.tensorHom (𝟙 Z) f ≫ L.braidApp Z W' ≅
      L.braidApp Z W ≫ L.tensorAssociator.tensorHom f (𝟙 Z) :=
  HalfBraided.isoMk (Z.braiding.squares (TwoHalfBraiding.Hom.hom f))
    ((congrArg (fun t => CellCompatible _ _ (Iso.hom t)) (crossSquare_idCell (h := Z.braiding)
      (TwoHalfBraiding.Hom.hom f))).mp (cellCompatible_crossSquare (𝟙 Z : Z ⟶ Z) f))

/-- Three half-braided objects in the opposite order: the third passes the braiding of the others,
then both pass the first. -/
def braidTriple :
    L.tensorAssociator.assocApp Z Y X ≫ L.tensorAssociator.tensorHom (𝟙 Z) (L.braidApp Y X) ≫
        L.braidApp Z (L.tensor.obj (X, Y)) ≫ L.tensorAssociator.assocApp X Y Z ≅
      L.tensorAssociator.tensorHom (L.braidApp Z Y) (𝟙 X) ≫ L.braidApp (L.tensor.obj (Y, Z)) X :=
  triplePaste (L.braidSquare Z (L.braidApp Y X)) (L.tensorAssociator.assocUnitIso Y X Z)
    (L.hexagonators.hexR Z Y X) (L.braidComposite Y Z X)

end CentreLaws

end Triple

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- Three half-braided endofunctors in the opposite order, at an object: the third passes the
second, then both pass the first. -/
def sharpTripleApp (m : M) :
    sharpApp Y X.obj (Z.obj.1.obj m) ≫
        sharpApp Z ((LinearModuleEnd.monoidal k A).tensorObj X.obj Y.obj) m ≅
      X.obj.1.map (sharpApp Z Y.obj m) ≫
        sharpApp Z X.obj (Y.obj.1.obj m) ≫ Z.obj.1.map (sharpApp Y X.obj m) :=
  sharpSquare Z (Y.braiding.app X.obj) m ≪≫
    whiskerRightIso (sharpSplit Z Y.obj X.obj m) _ ≪≫ α_ _ _ _

/-- **The comparison of three half-braided endofunctors reads as that of the exchanges.** -/
theorem reads_braidTriple :
    Reads (cellApp k A (L.braidTriple X Y Z).hom.1 m)
      (readComp (readEndAssoc k A Z.obj Y.obj X.obj m)
        (readComp (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m)
          (readComp (Iso.refl _) (readEndAssoc k A X.obj Y.obj Z.obj m))))
      (readComp (OppEnd.readLeft k A X.obj (Z.braiding.app Y.obj) m)
        (readTensorBraiding Y Z X.obj m))
      ((λ_ _).hom ≫ sharpApp Y X.obj (Z.obj.1.obj m) ◁ (ρ_ _).hom ≫
        (sharpTripleApp X Y Z m).hom) := by
  have hN := core_readsFurtherEnd (B := M) (sharpSplit Z Y.obj X.obj m)
    (reads_sharpSquare Z (Y.braiding.app X.obj) m)
  have h := core_triplePaste (B := M)
    (cellIso k A (Z.braiding.squares (Y.braiding.app X.obj)) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso Y.obj X.obj Z.obj) m)
    (cellIso k A (Z.braiding.monoidality Y.obj X.obj) m)
    (Iso.refl _)
    (ea₁ := readEndAssoc k A Z.obj Y.obj X.obj m)
    (ea₄ := readEndAssoc k A X.obj Y.obj Z.obj m)
    (N' := sharpSquare Z (Y.braiding.app X.obj) m ≪≫ whiskerRightIso (sharpSplit Z Y.obj X.obj m) _)
    hN (reads_endAssocUnit k A Y.obj X.obj Z.obj m) (reads_sharpSplit Z Y.obj X.obj m)
  refine core_reads_congr (Q := M) (h.of_eq rfl ?_) rfl (congrArg (readComp _) ?_)
  · exact congrArg (fun t ↦ _ ≫ _ ≫ t) (Category.assoc _ _ _)
  · exact (Iso.refl_trans _).trans (readTensorBraiding_eq Y Z X.obj m).symm

end FurtherProofs.EmergentFermions

end
