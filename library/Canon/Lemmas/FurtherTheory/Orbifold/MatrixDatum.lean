/-
The special orbifold datum of the matrices over two lines.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.FurtherTheory.Orbifold.MatrixModel
import Canon.Lemmas.FurtherNotions.SpecialDatum.UnitScalars

/-!
# The special orbifold datum of the matrices over two lines

The matrices over the sum of two lines of different degrees, the bimodule `X ⊗ X* ⊗ X*` and the maps
of `MatrixModel` satisfy the moves: a special orbifold datum with a noncommutative algebra that
braids in a non-trivial way with itself.

* `FurtherTheory.MatrixModel.matDatum`: this datum.
-/

noncomputable section

namespace FurtherTheory.MatrixModel

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed DegreeMat
  DefectTQFT

attribute [local instance] Pointed.fact_prime_seven

-- each axiom is decided on up to five hundred and twelve triples of basis vectors
set_option maxHeartbeats 4000000 in
/-- The special orbifold datum of the matrices over two lines. -/
def matDatum : SpecialOrbifoldDatum (ZMod 7) (DegreeMat.twist bicharThree) := by
  refine
    { exists_mulEquiv_end := FurtherNotions.UnitScalars.exists_mulEquiv_degreeMat _
      isRibbon := isRibbon_twist _
      A := matAlg
      comul_mul := ?_
      symmetric := ?_
      T := matLine
      bimodule := matBimodule
      alpha := matAlpha
      alphaBar := matAlphaBar
      psi := Iso.refl _
      phi := cubeRootSeven
      psi_mul_left := by simp
      psi_mul_right := by simp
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
  all_goals simp only [contraction, actFactorFst, actFactorSnd, actLeftBy, actRightBy, actFirstLeft,
    actSecondRight, actFirstRight, BraidedCategory.crossLeftwards, dualActLeft, dualActRight,
    crossedCap, crossedCup, bentLeftTop, bentLeftBottom, evaluationTwisted, coevaluationTwisted,
    IsSymmetricAlgebra, pairingMapLeft, pairingMapRight, monoidalComp, MonoidalCoherence.iso,
    Iso.symm_hom, Iso.trans_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, matBimodule, tensorHom_def, one_matAlg, mul_matAlg, comul_matAlg,
    counit_matAlg, matOne, matMul, matComul, matCounit, matLeft, matRight, matAlpha, matAlphaBar]
  all_goals apply eq_of_isListed 7
  all_goals repeat' with_reducible (first
    | apply IsListed.comp
    | apply IsListed.whiskerLeft
    | apply IsListed.whiskerRight
    | exact isListed_ofList _ _
    | exact isListed_id _
    | exact isListed_associator_hom _ _ _
    | exact isListed_associator_inv _ _ _
    | exact isListed_leftUnitor_hom _
    | exact isListed_leftUnitor_inv _
    | exact isListed_rightUnitor_hom _
    | exact isListed_rightUnitor_inv _
    | exact isListed_evaluation _
    | exact isListed_coevaluation_line
    | exact isListed_coevaluation_alg
    | exact isListed_twist_line
    | exact isListed_twist_alg
    | exact isListed_braiding_line_inv
    | exact isListed_braiding_line_alg
    | exact isListed_braiding_alg_line_inv
    | exact isListed_braiding_line_dual
    | exact isListed_braiding_dual_line_inv
    | exact isListed_braiding_dual_inv
    | exact isListed_braiding_alg_dual
    | apply IsListed.smul 2 (show ((cubeRootSeven ^ (-2 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 2 by decide))
  all_goals decide +kernel

end FurtherTheory.MatrixModel

end
