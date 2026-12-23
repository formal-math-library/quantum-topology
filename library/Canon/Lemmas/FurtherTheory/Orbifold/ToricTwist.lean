/-
The twist of the toric code.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.ToricCode

/-!
# The twist of the toric code

Every charged object over the datum of `ℤ/2` is its own dual. The caps and the bubble of the pairing
with itself determine its twist, which is `-1` on the object with flux and charge and `1` on the
others.

## Main results

* `FurtherTheory.twist_chargedObject`: the twist of a structure of bubble diagrams.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.RelationModel
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject SLnSkein

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The cap of a charged object on the left. -/
theorem capLeft_chargedObject (c s : Fin 2) : (chargedObject c s).capLeft =
    (rel fun p : Fin 2 × Fin 2 => if p.1 = p.2 then {p.1} else 0 : twoAlg ⊗ twoAlg ⟶ twoAlg) := by
  simp only [capLeft, monoidalComp, MonoidalCoherence.iso, actLeftBy, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, chargedObject, shiftBimodule, leftRel,
    twoDatum, Iso.refl_inv]
  apply eq_of_isRel
  all_goals repeat' (first
    | with_reducible (first
      | apply IsRel.comp
      | apply IsRel.whiskerLeft
      | apply IsRel.whiskerRight
      | exact isRel_rel _
      | exact isRel_id _
      | exact isRel_associator_hom _ _ _
      | exact isRel_associator_inv _ _ _
      | exact isRel_leftUnitor_hom _
      | exact isRel_leftUnitor_inv _
      | exact isRel_rightUnitor_inv _
      | exact isRel_evaluation _)
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_evaluation _)
  all_goals revert c s
  all_goals decide +kernel

/-- The cap of a charged object on the right shifts by the flux. -/
theorem capRight_chargedObject (c s : Fin 2) : (chargedObject c s).capRight =
    (rel fun p : Fin 2 × Fin 2 => if p.1 = p.2 then {p.1 + c} else 0 :
      twoAlg ⊗ twoAlg ⟶ twoAlg) := by
  simp only [capRight, monoidalComp, MonoidalCoherence.iso, actRightBy, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, chargedObject, shiftBimodule, leftRel,
    twoDatum, Iso.refl_inv, evaluationTwisted]
  apply eq_of_isRel
  all_goals repeat' (first
    | with_reducible (first
      | apply IsRel.comp
      | apply IsRel.whiskerLeft
      | apply IsRel.whiskerRight
      | exact isRel_rel _
      | exact isRel_id _
      | exact isRel_associator_hom _ _ _
      | exact isRel_associator_inv _ _ _
      | exact isRel_leftUnitor_inv _
      | exact isRel_rightUnitor_hom _
      | exact isRel_rightUnitor_inv _
      | exact isRel_braiding_hom _ _
      | exact isRel_evaluation _
      | exact isRel_twist _)
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_evaluation _)
  all_goals revert c s
  all_goals decide +kernel

/-- The crossings of the unit are those of the object without flux and charge. -/
theorem unitTau_chargedTau (c s i : Fin 2) :
    twoDatum.unitTau i = chargedTau (c + c) (s + s) i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp only [unitTau, actLeftBy, actRightBy, actAt, actFst, actSnd, actFactorFst,
    actFactorSnd, twoDatum, twoBimodule, leftRel, rightRel, Iso.refl_inv, chargedTau,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals apply eq_of_isWeighted
  all_goals repeat' (first
    | with_reducible (first
      | apply IsWeighted.comp
      | apply IsWeighted.whiskerLeft
      | apply IsWeighted.whiskerRight
      | exact isWeighted_weighted _
      | exact IsWeighted.of_isRel (isRel_rel _)
      | exact IsWeighted.of_isRel (isRel_id _)
      | exact IsWeighted.of_isRel (isRel_associator_inv _ _ _)
      | exact IsWeighted.of_isRel (isRel_leftUnitor_inv _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_inv _))
    | exact IsWeighted.of_isRel (isRel_rel _))
  all_goals revert c s
  all_goals decide +kernel

/-- The bubble braiding of a charged object with itself under the map onto the product. -/
theorem bubbleBraiding_chargedMul (c s : Fin 2) :
    bubbleBraiding (chargedObject c s) (chargedObject c s) ≫ chargedMul c =
      (chargeSign s c : ℂ) • chargedMul c := by
  refine (congrArg (fun f : twoAlg ⊗ twoAlg ⟶ twoAlg ⊗ twoAlg => f ≫ chargedMul c)
    (bubbleBraiding_chargedObject c s c s)).trans ?_
  simp only [chargedMul]
  apply eq_of_isWeighted
  · exact (isWeighted_weighted _).comp (.of_isRel (isRel_rel _))
  · exact .zsmul _ (.of_isRel (isRel_rel _))
  revert c s
  decide +kernel

/-- The map from a charged object to its dual. -/
def chargedDual (c : Fin 2) : twoAlg ⟶ twoAlg := rel fun j : Fin 2 => {j + c}

/-- The caps after the map to the dual are the map onto the product. -/
theorem chargedDual_cap (c s : Fin 2) :
    chargedDual c ▷ twoAlg ≫ (chargedObject c s).capLeft = chargedMul c ∧
      twoAlg ◁ chargedDual c ≫ (chargedObject c s).capRight = chargedMul c := by
  refine ⟨(congrArg (fun f : twoAlg ⊗ twoAlg ⟶ twoAlg => chargedDual c ▷ twoAlg ≫ f)
    (capLeft_chargedObject c s)).trans ?_, (congrArg (fun f : twoAlg ⊗ twoAlg ⟶ twoAlg =>
      twoAlg ◁ chargedDual c ≫ f) (capRight_chargedObject c s)).trans ?_⟩
  all_goals simp only [chargedDual, chargedMul]
  all_goals apply eq_of_isRel
  all_goals repeat' with_reducible (first
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | exact isRel_rel _)
  all_goals revert c
  all_goals decide +kernel

/-- The bimodule without flux is the algebra. -/
theorem mul_eq_shiftBimodule (c : Fin 2) :
    μ[twoAlg] = (shiftBimodule (c + c)).actLeft ∧ μ[twoAlg] = (shiftBimodule (c + c)).actRight := by
  constructor
  all_goals simp only [mul_twoAlg, mulRel, shiftBimodule, leftRel]
  all_goals apply eq_of_isRel (isRel_rel _) (isRel_rel _)
  all_goals revert c
  all_goals decide +kernel

/-- The product of a charged object with itself is the unit object. -/
def chargedUnit (c s : Fin 2) : chargedObject (c + c) (s + s) ⟶ twoDatum.unitObject :=
  ⟨𝟙 twoAlg,
    (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans ((Category.id_comp _).trans
      ((mul_eq_shiftBimodule c).1.trans (Category.comp_id _).symm)),
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((mul_eq_shiftBimodule c).2.trans (Category.comp_id _).symm)),
    fun i => (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((unitTau_chargedTau c s i).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _).symm))))⟩

/-- The sign of a charge at a flux is a power of `-1`. -/
theorem cast_chargeSign (s a : Fin 2) : (chargeSign s a : ℂ) = (-1) ^ (s.val * a.val) := by
  have h : ∀ s a : Fin 2, chargeSign s a = (-1) ^ (s.val * a.val) := by decide
  rw [h, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- A sign is its own inverse. -/
theorem chargeSign_mul_self (s a : Fin 2) : chargeSign s a * chargeSign s a = 1 := by
  revert s a
  decide

section Canonical

variable [MonoidalCategory twoDatum.CrossingObject] [BraidedCategory twoDatum.CrossingObject]
  [RightRigidCategory twoDatum.CrossingObject]
  {θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject}
  {L : (forget twoDatum).LaxMonoidal}

/-- **The twist of the toric code**: `-1` on the object with flux and charge. -/
theorem twist_chargedObject (hL : twoDatum.IsCanonicalStructure θ' L) (c s : Fin 2) :
    θ'.hom.app (chargedObject c s) = (chargeSign s c : ℂ) • 𝟙 _ := by
  obtain ⟨e, he⟩ := Orbifold.exists_tensor_iso hL (chargedMul_isTensorOver c s c s)
    (chargedMul_tau c s c s)
  obtain ⟨u, hu⟩ := Orbifold.exists_unitObject_iso hL
  obtain ⟨w, hw, hw'⟩ := Orbifold.exists_selfPairing (X := chargedObject c s) hL
    (q := chargedMul c) (p := e.hom ≫ chargedUnit c s ≫ u.hom)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (chargedUnit c s ≫ u.hom).1) he).trans
      (congrArg (chargedMul c ≫ ·) ((Category.id_comp _).trans hu))))
  obtain ⟨t, ht⟩ := exists_smul_id_chargedObject (θ'.hom.app (chargedObject c s))
  rw [Orbifold.capLeft_hom_ext (chargedObject c s) (hw.trans (chargedDual_cap c s).1.symm)] at hw'
  let b : twoAlg ⊗ twoAlg ⟶ twoAlg ⊗ twoAlg :=
    bubbleBraiding (chargedObject c s) (chargedObject c s)
  have hb : b ≫ chargedMul c = (chargeSign s c : ℂ) • chargedMul c := bubbleBraiding_chargedMul c s
  have h₁ : (t • 𝟙 twoAlg) ▷ twoAlg ≫ b ≫ chargedMul c = chargedMul c :=
    (congrArg (fun f : twoAlg ⟶ twoAlg => f ▷ twoAlg ≫ b ≫ chargedMul c)
      (congrArg Subtype.val ht)).trans (hw'.trans (chargedDual_cap c s).2)
  rw [hb, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, smul_smul] at h₁
  have h₂ := congrFun (congrFun h₁ (c, 0)) 0
  rw [RMat.smul_apply, show chargedMul c (c, 0) 0 = 1 by simp [chargedMul, rel],
    _root_.mul_one] at h₂
  rw [← ht]
  congr 1
  have h₃ : (chargeSign s c : ℂ) * chargeSign s c = 1 := by
    rw [← Int.cast_mul, chargeSign_mul_self, Int.cast_one]
  calc t = t * (chargeSign s c * chargeSign s c) := by rw [h₃, _root_.mul_one]
    _ = _ := by rw [← _root_.mul_assoc, h₂, _root_.one_mul]

end Canonical

end FurtherTheory

end
