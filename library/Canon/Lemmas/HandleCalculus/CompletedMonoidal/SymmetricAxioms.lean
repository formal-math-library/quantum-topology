/-
The axioms of the symmetric structure of the completed product.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.DerivedCells

/-!
# The symmetric monoidal axioms for the completed product

Every face of the shuffle polytopes, of the Breen polytope and of the equations for the syllepsis
is an identity on pure tensors, so the equations hold.
-/

universe u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
-- the structure cells of a coherence axiom are found to be identities by instance search
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 400000

namespace HandleCalculus.CompletedTensor.Completed

variable {k : Type u} [Field k] (A B C D : TwoVect.{u, u, u + 1} k)

/-- All pure tensors `x ⊠ (y ⊠ (z ⊠ t))`. -/
noncomputable abbrev pure₄' :
    (Ob A) × ((Ob B) × ((Ob C) × (Ob D))) ⥤
      (Ob (prodObj A (prodObj B (prodObj C D)))) :=
  tens (CategoryTheory.Prod.fst (Ob A) ((Ob B) × ((Ob C) × (Ob D))))
    (tens (CategoryTheory.Prod.snd (Ob A) ((Ob B) × ((Ob C) × (Ob D))) ⋙
        CategoryTheory.Prod.fst (Ob B) ((Ob C) × (Ob D)))
      (tens (CategoryTheory.Prod.snd (Ob A) ((Ob B) × ((Ob C) × (Ob D))) ⋙
          CategoryTheory.Prod.snd (Ob B) ((Ob C) × (Ob D)) ⋙
            CategoryTheory.Prod.fst (Ob C) (Ob D))
        (CategoryTheory.Prod.snd (Ob A) ((Ob B) × ((Ob C) × (Ob D))) ⋙
          CategoryTheory.Prod.snd (Ob B) ((Ob C) × (Ob D)) ⋙
            CategoryTheory.Prod.snd (Ob C) (Ob D))))

/-- All pure tensors `(x ⊠ (y ⊠ z)) ⊠ t`. -/
noncomputable abbrev pure₄'' :
    ((Ob A) × ((Ob B) × (Ob C))) × (Ob D) ⥤
      (Ob (prodObj (prodObj A (prodObj B C)) D)) :=
  tens
    (tens (CategoryTheory.Prod.fst ((Ob A) × ((Ob B) × (Ob C))) (Ob D) ⋙
        CategoryTheory.Prod.fst (Ob A) ((Ob B) × (Ob C)))
      (tens (CategoryTheory.Prod.fst ((Ob A) × ((Ob B) × (Ob C))) (Ob D) ⋙
          CategoryTheory.Prod.snd (Ob A) ((Ob B) × (Ob C)) ⋙
            CategoryTheory.Prod.fst (Ob B) (Ob C))
        (CategoryTheory.Prod.fst ((Ob A) × ((Ob B) × (Ob C))) (Ob D) ⋙
          CategoryTheory.Prod.snd (Ob A) ((Ob B) × (Ob C)) ⋙
            CategoryTheory.Prod.snd (Ob B) (Ob C))))
    (CategoryTheory.Prod.snd ((Ob A) × ((Ob B) × (Ob C))) (Ob D))

theorem hexagonators_hexR (A B C : TwoVect.{u, u, u + 1} k) :
    (hexagonators k).hexR A B C = hexagonR A B C := rfl

theorem hexagonators_hexS (A B C : TwoVect.{u, u, u + 1} k) :
    (hexagonators k).hexS A B C = hexagonS A B C := rfl

theorem pentagonator_app (A B C D : TwoVect.{u, u, u + 1} k) :
    pentagonator.app A B C D = pentagonCell A B C D := rfl

theorem dense₄' : IsLinearDense k (pure₄' A B C D) :=
  isLinearDense_prod (C := A) (D := (prodObj B (prodObj C D)))
    IsLinearDense.id (dense₃' (C := B) (D := C) (E := D))

theorem dense₄'' : IsLinearDense k (pure₄'' A B C D) :=
  isLinearDense_prod (C := (prodObj A (prodObj B C))) (D := D)
    (dense₃' (C := A) (D := B) (E := C)) IsLinearDense.id

theorem shuffleOneThree : (hexagonators.{u} k).ShuffleOneThree pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, hexagonators,
      pentagonator,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄ A B C D) ?_ ?_ <;>
    infer_instance

theorem shuffleThreeOne : (hexagonators.{u} k).ShuffleThreeOne pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, hexagonators,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄' A B C D) ?_ ?_ <;>
    infer_instance

set_option maxHeartbeats 1000000 in
theorem shuffleTwoTwo : (hexagonators.{u} k).ShuffleTwoTwo pentagonator := by
  intro A B C D
  dsimp only [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, hexagonators,
    pentagonator_app,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₄'' A B C D) ?_ ?_ <;>
    infer_instance

theorem breenPolytope : (hexagonators.{u} k).BreenPolytope := by
  intro A B C
  dsimp only [Hexagonators.breenA, Hexagonators.breenB, Hexagonators.hexR₁, hexagonators,
      bicategoricalIsoComp,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃' (C := A) (D := B) (E := C)) ?_ ?_ <;>
    infer_instance

theorem compatR : (syllepsis.{u} k).CompatR (hexagonators k) := by
  intro A B C
  dsimp only [Syllepsis.compatRSide, syllepsis, hexagonators_hexR,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃ (C := A) (D := B) (E := C)) ?_ ?_ <;>
    infer_instance

theorem compatS : (syllepsis.{u} k).CompatS (hexagonators k) := by
  intro A B C
  dsimp only [Syllepsis.compatSSide, syllepsis, hexagonators_hexS,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₃' (C := A) (D := B) (E := C)) ?_ ?_ <;>
    infer_instance

theorem syllepsis_symmetric : (syllepsis.{u} k).Symmetric := by
  intro A B
  dsimp only [Syllepsis.fullTwistIso, syllepsis, leftZigzag,
    assocData_tensorHom, assocData_tensorObj, assocData_assocApp, assocData_assocNat,
    assocData_assocInvApp, assocData_assocInvNat, braiding_bApp, braiding_bInvApp, braiding_bNat,
    braiding_bInvNat, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine EqAlong.ext (dense₂ (C := A) (D := B)) ?_ ?_ <;>
    infer_instance

variable (k) in
/-- The symmetric structure of the completed product, for 2-unitors with the unit laws. -/
noncomputable def symmetricStructure (U : TensorUnit (assocData.{u} k)) (ν : TwoUnitors U)
    [Supplements.MonoidalUnitLaws ν ν pentagonator] :
    SymmetricMonoidalBicategory (assocData k) pentagonator pentagonator_associahedron U ν where
  braiding := braiding k
  hexagonators := hexagonators k
  shuffleOneThree := shuffleOneThree
  shuffleThreeOne := shuffleThreeOne
  shuffleTwoTwo := shuffleTwoTwo
  breenPolytope := breenPolytope
  syllepsis := syllepsis k
  compatR := compatR
  compatS := compatS
  symmetric := syllepsis_symmetric

end HandleCalculus.CompletedTensor.Completed
