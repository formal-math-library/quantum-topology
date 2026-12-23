/-
The outer 2-unitors along a monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.TriangleAxiom

/-!
# The 2-unitors along a monoidal homomorphism

A monoidal homomorphism carries the 2-unitors of its source to those of its target, at all ends
that are equivalences. For the middle 2-unitors this is the axiom (HTA2); the unit prisms give the
left and the right ones.

* `CategoryTheory.Bicategory.MonoidalHomomorphismData.middleOver_of_hta2`
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.leftOver`
* `CategoryTheory.Bicategory.MonoidalHomomorphismData.rightOver`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherNotions.UnitUnique
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}

/-- The right 2-unitor of the source lies over that of the target, at two ends. -/
def RightOver {P Q : M'} {A B : M} (e : P ⟶ H.obj A) (f : Q ⟶ H.obj B) : Prop :=
  H.toPseudofunctor.OverCell
    (H.toPseudofunctor.compOver (H.ωSquareAt e f H.ι.hom)
      (H.tensorSquare (H.toPseudofunctor.idOver e) (δEndSquareAt f)))
    (δEndSquareAt (H.tensorEnd e f))
    (MB'.twoUnitors.rightApp P Q).hom (MB.twoUnitors.rightApp A B).hom

open Pseudofunctor

variable {P Q R : M'} {A B C : M} {e : P ⟶ H.obj A} {f : Q ⟶ H.obj B} {g : R ⟶ H.obj C}

/-- The cell `A ⊗ μ_{B,C}` of the unit prism. -/
theorem overCell_prismMiddle (h : MiddleOver (H := H) f g) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e) (H.ωSquareAt f H.ι.hom g))
        (H.tensorSquare (H.toPseudofunctor.idOver e)
          (H.tensorSquare (H.toPseudofunctor.idOver f) (γSquareAt g))))
      (H.tensorSquare (H.toPseudofunctor.idOver e)
        (H.tensorSquare (δEndSquareAt f) (H.toPseudofunctor.idOver g)))
      (tensorator MB'.tensor (𝟙 P) (𝟙 P) (MB'.assocApp Q MB'.tensorUnit.unit R)
          (MB'.tensorHom (𝟙 Q) (MB'.tensorUnit.lApp R)) ≪≫
        MB'.tensorHomIso (λ_ (𝟙 P)) (MB'.twoUnitors.middleApp Q R)).hom
      (tensorator MB.tensor (𝟙 A) (𝟙 A) (MB.assocApp B MB.tensorUnit.unit C)
          (MB.tensorHom (𝟙 B) (MB.tensorUnit.lApp C)) ≪≫
        MB.tensorHomIso (λ_ (𝟙 A)) (MB.twoUnitors.middleApp B C)).hom :=
  (overCell_tensorator _ _ _ _).comp (overCell_tensorHomIso (OverCell.leftUnitor_hom _) h)

/-- The unit prism gives the right 2-unitor from two middle 2-unitors whose last object is
equivalent to the unit. -/
theorem RightOver.of_middle (hH : H.HTA1 MB MB') (h : MiddleOver (H := H) f g)
    (h' : MiddleOver (H := H) (H.tensorEnd e f) g) (he : Bicategory.IsEquivalence e)
    (hf : Bicategory.IsEquivalence f) (hg : Bicategory.IsEquivalence g)
    {x : MB'.tensorUnit.unit ⟶ R} (hx : Bicategory.IsEquivalence x) :
    RightOver (H := H) e f := by
  have ht := OverCell.bicategoricalComp
    ((overCell_prismMiddle (e := e) h).inv.whiskerLeft
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.ωSquareAt e f H.ι.hom) (H.toPseudofunctor.idOver g))
        (H.ωSquareAt e (H.tensorEnd f H.ι.hom) g)))
    ((overCell_pentagonator hH e f H.ι.hom g).whiskerRight
      (H.tensorSquare (H.toPseudofunctor.idOver e)
        (H.tensorSquare (H.toPseudofunctor.idOver f) (γSquareAt g))))
  rw [MB'.unitPrism₃, MB.unitPrism₃] at ht
  have h₁ := OverCell.of_bicategoricalComp_left (t := Iso.refl _) (s := Iso.refl _)
    (OverCell.refl _) ht
  have h₂ := OverCell.of_bicategoricalComp_left
    (t := whiskerLeftIso _ (MB'.assocNat (𝟙 P) (MB'.tensorUnit.rApp Q) (𝟙 R)).symm)
    (s := whiskerLeftIso _ (MB.assocNat (𝟙 A) (MB.tensorUnit.rApp B) (𝟙 C)).symm)
    ((overCell_assocNat (H.toPseudofunctor.idOver e) (δEndSquareAt f)
      (H.toPseudofunctor.idOver g)).inv.whiskerLeft
        (H.tensorSquare (H.ωSquareAt e f H.ι.hom) (H.toPseudofunctor.idOver g))) h₁
  have hl := (overCell_tensorHomIso (t := (MB'.tensorIdIso P Q).symm)
    (t' := Iso.refl (MB'.tensorUnit.lApp R)) (s := (MB.tensorIdIso A B).symm)
    (s' := Iso.refl (MB.tensorUnit.lApp C)) overCell_tensorIdIso_inv
    (OverCell.refl (γSquareAt g))).whiskerRight (H.ωSquareAt e f g)
  have hr := OverCell.bicategoricalComp (h'.inv.whiskerRight (H.ωSquareAt e f g))
    (OverCell.bicategoricalComp ((hl.comp (overCell_assocNat (H.toPseudofunctor.idOver e)
      (H.toPseudofunctor.idOver f) (γSquareAt g))).whiskerLeft
        (H.ωSquareAt (H.tensorEnd e f) H.ι.hom g)) (OverCell.refl (H.toPseudofunctor.compOver
          (H.toPseudofunctor.compOver (H.ωSquareAt (H.tensorEnd e f) H.ι.hom g)
            (H.ωSquareAt e f (H.tensorEnd H.ι.hom g)))
          (H.tensorSquare (H.toPseudofunctor.idOver e)
            (H.tensorSquare (H.toPseudofunctor.idOver f) (γSquareAt g))))))
  have h₃ := OverCell.of_bicategoricalComp_right
    (n₂ := H.toPseudofunctor.compOver (H.tensorSquare (δEndSquareAt (H.tensorEnd e f))
      (H.toPseudofunctor.idOver g)) (H.ωSquareAt e f g))
    (t' := whiskerRightIso (MB'.twoUnitors.middleApp (MB'.tensorObj P Q) R).symm _ ≪⊗≫
      whiskerLeftIso _ (whiskerRightIso (MB'.tensorHomIso (MB'.tensorIdIso P Q).symm
        (Iso.refl (MB'.tensorUnit.lApp R))) _ ≪≫ MB'.assocNat (𝟙 P) (𝟙 Q) _) ≪⊗≫ Iso.refl _)
    (s' := whiskerRightIso (MB.twoUnitors.middleApp (MB.tensorObj A B) C).symm _ ≪⊗≫
      whiskerLeftIso _ (whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso A B).symm
        (Iso.refl (MB.tensorUnit.lApp C))) _ ≪≫ MB.assocNat (𝟙 A) (𝟙 B) _) ≪⊗≫ Iso.refl _)
    hr h₂
  have h₄ := (overCell_tensorator_inv _ _ _ _).comp
    (OverCell.of_whiskerRight (isEquivalence_assocApp _ _ _) h₃)
  simp only [Iso.trans_hom, Iso.inv_hom_id_assoc] at h₄
  have hef := isEquivalence_tensorEnd (H := H) he hf
  have h₅ := Pseudofunctor.overCell_under₂ hef
    (H.toPseudofunctor.compOver (H.ωSquareAt e f H.ι.hom)
      (H.tensorSquare (H.toPseudofunctor.idOver e) (δEndSquareAt f)))
    (δEndSquareAt (H.tensorEnd e f)) (MB.twoUnitors.rightApp A B).hom
  have h₆ := OverCell.unique_under (isEquivalence_tensorEnd (H := H) hef hg)
    (overCell_tensor h₅ (OverCell.leftUnitor_hom (H.toPseudofunctor.idOver g))) h₄ rfl
  obtain ⟨y, ⟨η⟩, -⟩ := hx
  have h₇ := MB'.tensorUnit.tensor_cancel_right (λ_ (𝟙 R)) (whiskerLeftIso x (λ_ _) ≪≫ ρ_ x)
    η.symm h₆
  rw [h₇] at h₅
  exact h₅

/-- (HTA2) gives the relation of the middle 2-unitors at identity ends. -/
theorem middleOver_of_hta2_id (hH : H.HTA2 MB MB') (A B : M) :
    MiddleOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) := by
  rw [MiddleOver, γSquareAt_id, δEndSquareAt_id, idOver_id, idOver_id]
  have h := (H.hta2_triangle hH A B).congr_ends (Iso.refl _) (H.unitEnd A B).symm
    (SquareComm.sqVPaste (SquareComm.refl _)
      (SquareComm.inv _ _ (conjSquare_squareComm _ (Iso.refl _) (H.unitEnd A B))))
    (SquareComm.inv _ _ (conjSquare_squareComm _ (Iso.refl _) (H.unitEnd A B)))
  exact LegsComm.of_eq ((LegsComm.inv (Iso.refl _) (H.mapComp _ _).symm
    (Pseudofunctor.OverCell.compOver_legsComm _ _)).comp h) (by simp) (by simp)

/-- (HTA2) gives the relation of the middle 2-unitors at all ends. -/
theorem middleOver_of_hta2 (hH : H.HTA2 MB MB') {P Q : M'} {A B : M} (e : P ⟶ H.obj A)
    (f : Q ⟶ H.obj B) : MiddleOver e f :=
  MiddleOver.of_squares (whiskerLeftIso _ (H.mapId _).symm) (whiskerLeftIso _ (H.mapId _).symm)
    (IsEquivalence.id _) (IsEquivalence.id _) (middleOver_of_hta2_id hH A B)

/-- The left 2-unitors lie over one another at ends that are equivalences. -/
theorem leftOver (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB') (he : Bicategory.IsEquivalence e)
    (hf : Bicategory.IsEquivalence f) : LeftOver (H := H) e f :=
  LeftOver.of_middle hH (middleOver_of_hta2 hH' H.ι.hom e) (middleOver_of_hta2 hH' _ _) he
    ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ hf (IsEquivalence.id _)

/-- The right 2-unitors lie over one another at ends that are equivalences. -/
theorem rightOver (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB') (he : Bicategory.IsEquivalence e)
    (hf : Bicategory.IsEquivalence f) : RightOver (H := H) e f :=
  RightOver.of_middle hH (middleOver_of_hta2 hH' f H.ι.hom) (middleOver_of_hta2 hH' _ _) he hf
    ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩ (IsEquivalence.id _)

end CategoryTheory.Bicategory.MonoidalHomomorphismData
