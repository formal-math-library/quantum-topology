/-
The charged objects over the special orbifold datum of the group of order two.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupCrossing
import Canon.Lemmas.FurtherTheory.WeightedRelation

/-!
# The charged objects over the datum of `ℤ/2`

The category `C_A` of the datum of the group of order two is the toric code. Its simple objects are
labelled by a flux `c`, which shifts the left action, and a charge `s`, which is the sign that the
crossing onto the second sheet takes from the first one.

## Main definitions

* `FurtherTheory.chargedObject c s`: the object of flux `c` and charge `s`.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.RelationModel

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The sign `(-1) ^ (s a)`. -/
def chargeSign (s a : Fin 2) : ℤ := if s = 1 ∧ a = 1 then -1 else 1

/-- The crossings of the object of flux `c` and charge `s` onto the two sheets. -/
def chargedTau (c s : Fin 2) : Fin 2 → (twoAlg ⊗ twoLine ⟶ twoLine ⊗ twoAlg) :=
  ![weighted fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.1 + p.2.2 then {(((p.2.1 + c, p.2.2), p.2.1), 1)} else 0,
    weighted fun p : Fin 2 × Fin 2 × Fin 2 =>
      if p.1 = p.2.1 + p.2.2 then {(((p.2.1, p.2.2 + c), p.2.2), chargeSign s p.2.1)} else 0]

/-- The crossings of the object of flux `c` and charge `s` back from the two sheets. -/
def chargedTauBar (c s : Fin 2) : Fin 2 → (twoLine ⊗ twoAlg ⟶ twoAlg ⊗ twoLine) :=
  ![weighted fun p : (Fin 2 × Fin 2) × Fin 2 =>
      if p.1.1 = p.2 + c then {((p.2 + p.1.2, (p.2, p.1.2)), 1)} else 0,
    weighted fun p : (Fin 2 × Fin 2) × Fin 2 =>
      if p.1.2 = p.2 + c then {((p.1.1 + p.2, (p.1.1, p.2)), chargeSign s p.1.1)} else 0]

-- the laws of the crossings are identities of composites of up to twenty maps
set_option maxHeartbeats 4000000 in
/-- The object of flux `c` and charge `s`. -/
def chargedObject (c s : Fin 2) : twoDatum.CrossingObject := by
  refine
    { X := twoAlg
      bimodule := shiftBimodule c
      tau := chargedTau c s
      tauBar := chargedTauBar c s
      contraction_tau := ?_
      tau_contraction := ?_
      contraction_tauBar := ?_
      tauBar_contraction := ?_
      tau_left := ?_
      tau_right := ?_
      tau_right_other := ?_
      tauBar_left := ?_
      tauBar_right := ?_
      tauBar_right_other := ?_
      slide_fst := ?_
      slide_snd := ?_
      slide_third := ?_
      tau_tauBar := ?_
      tauBar_tau := ?_
      bend_tau_tauBar := ?_
      bend_tauBar_tau := ?_ }
  all_goals try intro i
  all_goals try (obtain rfl | rfl : i = 0 ∨ i = 1 := by omega)
  all_goals try simp only [contraction, actFirstLeft, actSecondRight, actFirstRight, actLeftBy,
    actRightBy, dualActLeft, dualActRight, evaluationTwisted, TensorCat.coevaluationTwisted,
    SpecialOrbifoldDatum.actAt, SpecialOrbifoldDatum.actFst, SpecialOrbifoldDatum.actSnd,
    actFactorFst, actFactorSnd, SpecialOrbifoldDatum.weightLeft, SpecialOrbifoldDatum.weightAt,
    SpecialOrbifoldDatum.weightLeftInv, SpecialOrbifoldDatum.weightAtInv,
    SpecialOrbifoldDatum.bendCrossing, SpecialOrbifoldDatum.bendCrossingBar, monoidalComp,
    MonoidalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, chargedTau, chargedTauBar, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoDatum, shiftBimodule, twoBimodule, leftRel, rightRel]
  all_goals apply eq_of_isWeighted
  all_goals repeat' (first
    | with_reducible (first
      | apply IsWeighted.comp
      | apply IsWeighted.whiskerLeft
      | apply IsWeighted.whiskerRight
      | apply IsWeighted.tensor
      | exact isWeighted_weighted _
      | exact IsWeighted.of_isRel (isRel_rel _)
      | exact IsWeighted.of_isRel (isRel_id _)
      | exact IsWeighted.of_isRel (isRel_associator_hom _ _ _)
      | exact IsWeighted.of_isRel (isRel_associator_inv _ _ _)
      | exact IsWeighted.of_isRel (isRel_leftUnitor_hom _)
      | exact IsWeighted.of_isRel (isRel_leftUnitor_inv _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_hom _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_inv _)
      | exact IsWeighted.of_isRel (isRel_braiding_hom _ _)
      | exact IsWeighted.of_isRel (isRel_braiding_inv _ _)
      | exact IsWeighted.of_isRel (isRel_coevaluation _)
      | exact IsWeighted.of_isRel (isRel_evaluation _)
      | exact IsWeighted.of_isRel (isRel_twist _))
    | exact IsWeighted.of_isRel (isRel_rel _)
    | exact IsWeighted.of_isRel (isRel_braiding_hom _ _)
    | exact IsWeighted.of_isRel (isRel_braiding_inv _ _)
    | apply IsWeighted.comp)
  all_goals revert c s
  all_goals decide +kernel

end FurtherTheory

end
