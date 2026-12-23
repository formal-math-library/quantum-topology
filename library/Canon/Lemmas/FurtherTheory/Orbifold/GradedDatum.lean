/-
The special orbifold datum of the lines graded by the integers modulo two.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupDatum
import Canon.Lemmas.FurtherTheory.Orbifold.GradedModel

/-!
# The special orbifold datum of graded lines

The maps of `GradedModel` satisfy the moves: a special orbifold datum whose three sheets at a line
have different weights.

* `FurtherTheory.SignedModel.oddDatum`: this datum.
-/

noncomputable section

namespace FurtherTheory.SignedModel

open CategoryTheory MonoidalCategory MonObj ComonObj
open DefectTQFT DefectTQFT.RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

-- each axiom is decided on up to sixty-four triples of pairs
set_option maxHeartbeats 4000000 in
/-- The special orbifold datum of the lines graded by `ℤ/2` with an odd line of dimension `-1`. -/
def oddDatum : SpecialOrbifoldDatum ℂ (Iso.refl (𝟭 HMat)) := by
  have h1 := twoPhi_zpow
  have h2 : IsSigned oddPsi.hom fun a : Fin 2 => {(a, expo a)} := rfl
  have h3 : IsSigned oddPsi.inv fun a : Fin 2 => {(a, -expo a)} := rfl
  have h4 : IsSigned oddAlpha _ := isSigned_signed _
  have h5 : IsSigned oddAlphaBar _ := isSigned_signed _
  have h6 : IsSigned η[twoAlg] _ := isSigned_of_isRel (isRel_rel _)
  have h7 : IsSigned μ[twoAlg] _ := isSigned_of_isRel (isRel_rel _)
  have h8 : IsSigned Δ[twoAlg] _ := isSigned_of_isRel (isRel_rel _)
  have h9 : IsSigned ε[twoAlg] _ := isSigned_of_isRel isRel_counit
  have h10 : IsSigned twoBimodule.actLeft _ := isSigned_of_isRel (isRel_rel _)
  have h11 : IsSigned twoBimodule.actRight _ := isSigned_of_isRel (isRel_rel _)
  refine
    { exists_mulEquiv_end := FurtherNotions.UnitScalars.exists_mulEquiv_matrix
      isRibbon := isRibbon_refl
      A := twoAlg
      comul_mul := ?_
      symmetric := ?_
      T := twoLine
      bimodule := twoBimodule
      alpha := oddAlpha
      alphaBar := oddAlphaBar
      psi := oddPsi
      phi := twoPhi
      psi_mul_left := ?_
      psi_mul_right := ?_
      contraction_alpha := ?_
      alpha_contraction := ?_
      contraction_alphaBar := ?_
      alphaBar_contraction := ?_
      alpha_left := ?_
      alpha_right_first := ?_
      alpha_right_second := ?_
      alpha_right_third := ?_
      alphaBar_left := ?_
      alphaBar_right_first := ?_
      alphaBar_right_second := ?_
      alphaBar_right_third := ?_
      pentagon := ?_
      alphaBar_alpha := ?_
      alpha_alphaBar := ?_
      crossed_alpha_alphaBar := ?_
      crossed_alphaBar_alpha := ?_
      bent_alpha_alphaBar := ?_
      bent_alphaBar_alpha := ?_
      loop_fst_snd := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
      loop_zero_fst := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm
      loop_zero_snd := Eq.trans ?_ (comp_comp_smul_one _ _ _ _).symm }
  all_goals try simp only [contraction, actFactorFst, actFactorSnd, actLeftBy, actRightBy, actFirstLeft,
    actSecondRight, actFirstRight, BraidedCategory.crossLeftwards, dualActLeft, dualActRight,
    crossedCap, crossedCup, bentLeftTop, bentLeftBottom, evaluationTwisted,
    TensorCat.coevaluationTwisted, TensorCat.IsSymmetricAlgebra, TensorCat.pairingMapLeft,
    TensorCat.pairingMapRight, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom, Iso.trans_hom,
    Iso.refl_hom, NatTrans.id_app, whiskerLeftIso_hom, whiskerRightIso_hom]
  all_goals apply eq_of_isSigned
  all_goals repeat' with_reducible_and_instances (first
    | apply IsSigned.comp
    | apply IsSigned.whiskerLeft
    | apply IsSigned.whiskerRight
    | assumption
    | exact isSigned_id _
    | exact isSigned_of_isRel (isRel_associator_hom _ _ _)
    | exact isSigned_of_isRel (isRel_associator_inv _ _ _)
    | exact isSigned_of_isRel (isRel_leftUnitor_hom _)
    | exact isSigned_of_isRel (isRel_leftUnitor_inv _)
    | exact isSigned_of_isRel (isRel_rightUnitor_hom _)
    | exact isSigned_of_isRel (isRel_rightUnitor_inv _)
    | exact isSigned_of_isRel (isRel_braiding_hom _ _)
    | exact isSigned_of_isRel (isRel_braiding_inv _ _)
    | exact isSigned_of_isRel (isRel_coevaluation _)
    | exact isSigned_of_isRel (isRel_evaluation _)
    | apply IsSigned.tensor
    | (apply IsSigned.smul (n := 2); assumption))
  all_goals decide +kernel

end FurtherTheory.SignedModel

end
