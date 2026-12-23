/-
The category `C_A` of the datum of the group of order two is the toric code.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.ChargedObjects
import Canon.Lemmas.FurtherTheory.Orbifold.GroupWeights
import Canon.Lemmas.FurtherTheory.Orbifold.Uniqueness

/-!
# The toric code

The objects of the category `C_A` of the datum of `ℤ/2` with a flux and a charge are simple and
pairwise not isomorphic, their products add fluxes and charges, and a charge that moves around a
flux changes its sign.

## Main results

* `FurtherTheory.finrank_hom_chargedObject`: the morphisms between charged objects.
* `FurtherTheory.bubbleBraiding_chargedObject`: the bubble of two charged objects.
* `FurtherTheory.nonempty_tensor_chargedObject`: the fusion rules.
* `FurtherTheory.braiding_braiding_chargedObject`: the double braiding.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.RelationModel
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject SLnSkein

attribute [local instance] RelationModel.braided RelationModel.rightRigid

section Hom

variable {c s c' s' : Fin 2}

/-- A map linear on the right is diagonal. -/
theorem charged_right (g : twoAlg ⟶ twoAlg)
    (h : g ▷ twoAlg ≫ (shiftBimodule c').actRight = (shiftBimodule c).actRight ≫ g)
    {i j : Fin 2} (hij : i ≠ j) : g i j = 0 := by
  have e := congrFun (congrFun h (i, i)) j
  revert e
  simp only [RMat.comp_apply, RMat.sum_tensorObj, RMat.whiskerRight_apply, shiftBimodule, rel,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all

/-- A map linear on the left between different fluxes has no diagonal. -/
theorem charged_left (g : twoAlg ⟶ twoAlg)
    (h : twoAlg ◁ g ≫ (shiftBimodule c').actLeft = (shiftBimodule c).actLeft ≫ g) (hc : c ≠ c')
    (i : Fin 2) : g i i = 0 := by
  have e := congrFun (congrFun h (i + c, i)) i
  revert e
  simp only [RMat.comp_apply, RMat.sum_tensorObj, RMat.whiskerLeft_apply, shiftBimodule, leftRel,
    rel, Fin.sum_univ_two]
  fin_cases i <;> fin_cases c <;> fin_cases c' <;> simp_all

/-- A diagonal map that commutes with the crossing onto the first sheet is constant. -/
theorem charged_zero (g : twoAlg ⟶ twoAlg) (h₀ : g 1 0 = 0)
    (h : g ▷ twoLine ≫ chargedTau c s' 0 = chargedTau c s 0 ≫ twoLine ◁ g) :
    g 0 0 = g 1 1 := by
  have e := congrFun (congrFun h (1, (0, 1))) ((c, 1), 0)
  revert e
  simp only [RMat.comp_apply, RMat.sum_tensorObj, RMat.whiskerLeft_apply, RMat.whiskerRight_apply,
    chargedTau, Fin.sum_univ_two, Matrix.cons_val_zero, weighted_apply]
  fin_cases c <;> simp_all

/-- A diagonal map between different charges that commutes with the crossing onto the second sheet
changes its sign. -/
theorem charged_one (g : twoAlg ⟶ twoAlg) (h₀ : g 1 0 = 0)
    (h : g ▷ twoLine ≫ chargedTau c s' 1 = chargedTau c s 1 ≫ twoLine ◁ g)
    (hs : s ≠ s') : g 0 0 = - g 1 1 := by
  have e := congrFun (congrFun h (1, (1, 0))) ((1, c), 0)
  revert e
  simp only [RMat.comp_apply, RMat.sum_tensorObj, RMat.whiskerLeft_apply, RMat.whiskerRight_apply,
    chargedTau, weighted_apply, Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero]
  fin_cases c <;> fin_cases s <;> fin_cases s' <;> simp_all [chargeSign]

/-- Different charged objects have no morphisms but zero. -/
theorem hom_chargedObject_eq_zero (h : ¬ (c = c' ∧ s = s'))
    (f : chargedObject c s ⟶ chargedObject c' s') : f = 0 := by
  refine Subtype.ext ?_
  let g : twoAlg ⟶ twoAlg := f.1
  have hd : ∀ i j : Fin 2, i ≠ j → g i j = 0 := fun i j hij => charged_right g f.2.2.1 hij
  have h₀ : g 0 0 = 0 ∧ g 1 1 = 0 := by
    by_cases hc : c = c'
    · subst hc
      have e₀ : g 0 0 = g 1 1 := charged_zero (s := s) (s' := s') g (hd 1 0 (by decide)) (f.2.2.2 0)
      have e₁ : g 0 0 = -g 1 1 := charged_one g (hd 1 0 (by decide)) (f.2.2.2 1)
        fun hs => h ⟨rfl, hs⟩
      have : g 1 1 = 0 := self_eq_neg.1 (e₀.symm.trans e₁)
      exact ⟨e₀.trans this, this⟩
    · exact ⟨charged_left g f.2.1 hc 0, charged_left g f.2.1 hc 1⟩
  change g = 0
  refine RMat.hom_ext fun i j => ?_
  change g i j = 0
  obtain rfl | hij := eq_or_ne i j
  · fin_cases i
    exacts [h₀.1, h₀.2]
  · exact hd i j hij

/-- The endomorphisms of a charged object are the scalars. -/
theorem exists_smul_id_chargedObject (f : chargedObject c s ⟶ chargedObject c s) :
    ∃ z : ℂ, z • 𝟙 _ = f := by
  let g : twoAlg ⟶ twoAlg := f.1
  have hd : ∀ i j : Fin 2, i ≠ j → g i j = 0 := fun i j hij => charged_right g f.2.2.1 hij
  have e₀ : g 0 0 = g 1 1 := charged_zero (s := s) (s' := s) g (hd 1 0 (by decide)) (f.2.2.2 0)
  refine ⟨g 0 0, Subtype.ext ?_⟩
  change g 0 0 • 𝟙 twoAlg = g
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, e₀, RMat.id_apply]

/-- **The charged objects are simple and pairwise not isomorphic.** -/
theorem finrank_hom_chargedObject (c s c' s' : Fin 2) :
    Module.finrank ℂ (chargedObject c s ⟶ chargedObject c' s') =
      if c = c' ∧ s = s' then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine finrank_eq_one (𝟙 _) (fun h0 => ?_) exists_smul_id_chargedObject
    have := congrFun (congrFun (show (𝟙 twoAlg : twoAlg ⟶ twoAlg) = 0 from
      congrArg Subtype.val h0) 0) 0
    rw [RMat.id_apply] at this
    exact one_ne_zero (if_pos rfl ▸ this)
  · have : Subsingleton (chargedObject c s ⟶ chargedObject c' s') :=
      ⟨fun f g => (hom_chargedObject_eq_zero h f).trans (hom_chargedObject_eq_zero h g).symm⟩
    exact Module.finrank_zero_of_subsingleton

end Hom

/-- The map onto the product of two charged objects. -/
def chargedMul (c' : Fin 2) : twoAlg ⊗ twoAlg ⟶ twoAlg :=
  rel fun p : Fin 2 × Fin 2 => if p.1 = p.2 + c' then {p.2} else 0

/-- The map onto the product of two charged objects splits the contraction and is linear. -/
theorem chargedMul_laws (c c' : Fin 2) :
    (rel fun j : Fin 2 => {(j + c', j)} : twoAlg ⟶ twoAlg ⊗ twoAlg) ≫ chargedMul c' = 𝟙 twoAlg ∧
    chargedMul c' ≫ (rel fun j : Fin 2 => {(j + c', j)} : twoAlg ⟶ twoAlg ⊗ twoAlg) =
      contraction (shiftBimodule c).actRight (shiftBimodule c').actLeft ∧
    twoAlg ◁ chargedMul c' ≫ (shiftBimodule (c + c')).actLeft =
      (α_ twoAlg twoAlg twoAlg).inv ≫ (shiftBimodule c).actLeft ▷ twoAlg ≫ chargedMul c' ∧
    chargedMul c' ▷ twoAlg ≫ (shiftBimodule (c + c')).actRight =
      (α_ twoAlg twoAlg twoAlg).hom ≫ twoAlg ◁ (shiftBimodule c').actRight ≫ chargedMul c' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [chargedMul, contraction, shiftBimodule, leftRel, one_twoAlg, comul_twoAlg,
    oneRel, comulRel]
  all_goals apply eq_of_isRel
  all_goals repeat' with_reducible (first
    | apply IsRel.comp
    | apply IsRel.whiskerLeft
    | apply IsRel.whiskerRight
    | apply IsRel.tensor
    | exact isRel_rel _
    | exact isRel_id _
    | exact isRel_associator_hom _ _ _
    | exact isRel_associator_inv _ _ _
    | exact isRel_leftUnitor_inv _)
  all_goals revert c c'
  all_goals decide +kernel

/-- The product of two charged objects over `A` adds fluxes and charges. -/
theorem chargedMul_isTensorOver (c s c' s' : Fin 2) :
    (chargedObject c s).bimodule.IsTensorOver (chargedObject c' s').bimodule
      (chargedObject (c + c') (s + s')).bimodule (chargedMul c') :=
  have h := chargedMul_laws c c'
  Orbifold.isTensorOver_of_section (X := chargedObject c s) (Y := chargedObject c' s')
    (Z := chargedObject (c + c') (s + s')) h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The map onto the product carries the crossings of the pair. -/
theorem chargedMul_tau (c s c' s' i : Fin 2) :
    chargedMul c' ▷ twoLine ≫ chargedTau (c + c') (s + s') i =
      pairTau (chargedObject c s) (chargedObject c' s') i ≫ twoLine ◁ chargedMul c' := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp only [pairTau, actRightBy, chargedMul, chargedObject, chargedTau, shiftBimodule,
    twoDatum, Iso.refl_hom, Matrix.cons_val_zero, Matrix.cons_val_one]
  all_goals apply eq_of_isWeighted
  all_goals repeat' (first
    | with_reducible (first
      | apply IsWeighted.comp
      | apply IsWeighted.whiskerLeft
      | apply IsWeighted.whiskerRight
      | exact isWeighted_weighted _
      | exact IsWeighted.of_isRel (isRel_rel _)
      | exact IsWeighted.of_isRel (isRel_id _)
      | exact IsWeighted.of_isRel (isRel_associator_hom _ _ _)
      | exact IsWeighted.of_isRel (isRel_associator_inv _ _ _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_inv _))
    | exact IsWeighted.of_isRel (isRel_rel _))
  all_goals revert c s c' s'
  all_goals decide +kernel

-- the bubble is a composite of some hundred maps
set_option maxHeartbeats 4000000 in
/-- **The bubble braiding of charged objects**: the flux of the second moves past the first, with
the sign of the first charge. -/
theorem bubbleBraiding_chargedObject (c s c' s' : Fin 2) :
    bubbleBraiding (chargedObject c s) (chargedObject c' s') =
      (weighted fun p : Fin 2 × Fin 2 =>
        if p.1 = p.2 + c' then {((p.2 + c, p.2), chargeSign s c')} else 0 :
          twoAlg ⊗ twoAlg ⟶ twoAlg ⊗ twoAlg) := by
  refine (congrArg (fun z : ℂ => z • _) phi_two_sq).trans
    ((inv_smul_eq_iff₀ (two_ne_zero (α := ℂ))).2 ?_)
  simp only [monoidalComp, MonoidalCoherence.iso, evaluationTwisted, actRightBy, weightAt, actAt,
    actFst, actSnd, actFactorFst, actFactorSnd, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, chargedObject, chargedTau, chargedTauBar,
    shiftBimodule, twoDatum, twoBimodule, rightRel, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply eq_of_isWeighted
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
      | exact IsWeighted.of_isRel (isRel_leftUnitor_inv _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_hom _)
      | exact IsWeighted.of_isRel (isRel_rightUnitor_inv _)
      | exact IsWeighted.of_isRel (isRel_braiding_hom _ _)
      | exact IsWeighted.of_isRel (isRel_coevaluation _)
      | exact IsWeighted.of_isRel (isRel_evaluation _)
      | exact IsWeighted.of_isRel (isRel_twist _))
    | exact IsWeighted.of_isRel (isRel_rel _)
    | exact IsWeighted.nsmul 2 2 (by norm_num) (isWeighted_weighted _))
  all_goals revert c s c' s'
  all_goals decide +kernel

/-- **The double braiding of charged objects** is the sign of each charge with the other flux. -/
theorem bubbleBraiding_bubbleBraiding_chargedObject (c s c' s' : Fin 2) :
    bubbleBraiding (chargedObject c s) (chargedObject c' s') ≫
        bubbleBraiding (chargedObject c' s') (chargedObject c s) =
      ((chargeSign s c' * chargeSign s' c : ℤ) : ℂ) • contraction
        (chargedObject c s).bimodule.actRight (chargedObject c' s').bimodule.actLeft := by
  refine (congrArg₂ (fun (f g : twoAlg ⊗ twoAlg ⟶ twoAlg ⊗ twoAlg) => f ≫ g)
    (bubbleBraiding_chargedObject c s c' s') (bubbleBraiding_chargedObject c' s' c s)).trans ?_
  refine Eq.trans ?_ (congrArg (((chargeSign s c' * chargeSign s' c : ℤ) : ℂ) • ·)
    (chargedMul_laws c c').2.1)
  simp only [chargedMul]
  apply eq_of_isWeighted
  · exact (isWeighted_weighted _).comp (isWeighted_weighted _)
  · exact .zsmul _ (.comp (.of_isRel (isRel_rel _)) (.of_isRel (isRel_rel _)))
  all_goals revert c s c' s'
  all_goals decide +kernel

section Canonical

variable [MonoidalCategory twoDatum.CrossingObject] [BraidedCategory twoDatum.CrossingObject]
  [RightRigidCategory twoDatum.CrossingObject]
  {θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject}
  {L : (forget twoDatum).LaxMonoidal}

/-- **The fusion rules of the toric code**: flux and charge add. -/
theorem nonempty_tensor_chargedObject (hL : twoDatum.IsCanonicalStructure θ' L)
    (c s c' s' : Fin 2) :
    Nonempty (chargedObject c s ⊗ chargedObject c' s' ≅ chargedObject (c + c') (s + s')) := by
  obtain ⟨e, -⟩ := Orbifold.exists_tensor_iso hL (chargedMul_isTensorOver c s c' s')
    (chargedMul_tau c s c' s')
  exact ⟨e⟩

/-- **The double braiding of the toric code**: a charge moved around a flux changes its sign. -/
theorem braiding_braiding_chargedObject (hL : twoDatum.IsCanonicalStructure θ' L)
    (c s c' s' : Fin 2) :
    (β_ (chargedObject c s) (chargedObject c' s')).hom ≫
        (β_ (chargedObject c' s') (chargedObject c s)).hom =
      ((chargeSign s c' * chargeSign s' c : ℤ) : ℂ) • 𝟙 _ :=
  Orbifold.braiding_braiding hL (bubbleBraiding_bubbleBraiding_chargedObject c s c' s')

end Canonical

end FurtherTheory

end
