import Canon.Lemmas.Kirby.Handlebody.HandleTangles

/-!
# The Hopf algebra axioms of a handle

Each axiom is an equality of morphisms to powers of the handle and is checked on the actions of
the representing tangles.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

theorem pairs_one : pairs one = pair :=
  rfl

theorem pairs_unit : pairs (𝟙_ HandlebodyCat) = 𝟙_ KirbyTangleCat :=
  rfl

theorem unitHandle_mul : unitHandle ▷ one ≫ mulHandle = (λ_ one).hom := by
  refine Represents.ext_one ((represents_unitHandle.whiskerRight pairs_one).comp
    represents_mulHandle) (represents_leftUnitor pairs_one).1 ?_
  exact unit_mul_act _ _ _ mulT_action cupOne_action

theorem mul_unitHandle : one ◁ unitHandle ≫ mulHandle = (ρ_ one).hom := by
  refine Represents.ext_one ((represents_unitHandle.whiskerLeft pairs_one).comp
    represents_mulHandle) (represents_rightUnitor pairs_one).1 ?_
  exact mul_unit_act _ _ _ mulT_action cupOne_action

theorem mulHandle_assoc :
    mulHandle ▷ one ≫ mulHandle = (α_ one one one).hom ≫ one ◁ mulHandle ≫ mulHandle := by
  refine Represents.ext_one ((represents_mulHandle.whiskerRight pairs_one).comp
    represents_mulHandle) ((represents_associator pairs_one pairs_one pairs_one).1.comp
      ((represents_mulHandle.whiskerLeft pairs_one).comp represents_mulHandle)) ?_
  exact mul_assoc_act _ _ mulT_action

theorem comulHandle_counit_left : comulHandle ≫ counitHandle ▷ one = (λ_ one).inv := by
  rw [← cancel_mono (λ_ one).hom, Category.assoc, Iso.inv_hom_id]
  refine Represents.ext_one (represents_comulHandle.comp
    ((represents_counitHandle.whiskerRight pairs_one).comp (represents_leftUnitor pairs_one).1))
    (represents_id pairs_one) ?_
  rw [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp,
    ← pairAct_unit_left counitTangle (action strand), ← action_unit, ← whisker_exchange_assoc,
    reassoc_of% (comulT_action (𝟙_ KirbyTangleCat) strand),
    reassoc_of% (show IsRingNatural (λ_ strand).inv by
      rw [KirbyTangleCat.leftUnitor_eq, eqToIso.inv]
      exact isRingNatural_eqToHom _).action_naturality]
  simp

theorem comulHandle_counit_right : comulHandle ≫ one ◁ counitHandle = (ρ_ one).inv := by
  rw [← cancel_mono (ρ_ one).hom, Category.assoc, Iso.inv_hom_id]
  refine Represents.ext_one (represents_comulHandle.comp
    ((represents_counitHandle.whiskerLeft pairs_one).comp (represents_rightUnitor pairs_one).1))
    (represents_id pairs_one) ?_
  have hn : IsRingNatural (ρ_ strand).inv := by
    rw [KirbyTangleCat.rightUnitor_eq, eqToIso.inv]
    exact isRingNatural_eqToHom _
  rw [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp,
    ← pairAct_unit_right (action strand) counitTangle, ← action_unit, ← whisker_exchange_assoc,
    reassoc_of% (comulT_action strand (𝟙_ KirbyTangleCat)), reassoc_of% hn.action_naturality]
  simp

theorem comulHandle_assoc : comulHandle ≫ one ◁ comulHandle =
    comulHandle ≫ comulHandle ▷ one ≫ (α_ one one one).hom := by
  refine Represents.ext_three (represents_comulHandle.comp
    (represents_comulHandle.whiskerLeft pairs_one)) (represents_comulHandle.comp
      ((represents_comulHandle.whiskerRight pairs_one).comp
        (represents_associator pairs_one pairs_one pairs_one).1)) ?_
  rw [← id_tensorHom pair comulT, ← tensorHom_id comulT pair]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_pairAct, id_whiskerRight, Category.id_comp, comulT_action, comulT_action,
    pairAct_assoc, ← whisker_exchange_assoc, reassoc_of% (whisker_pairAct comulT (𝟙 pair)
      (pairAct (action strand) (action strand)) (action strand)), id_whiskerRight,
    Category.id_comp, comulT_action, ← whisker_exchange_assoc,
    reassoc_of% (comulT_action (strand ⊗ strand) strand),
    ← Category.assoc, (isRingNatural_associator_inv strand strand strand).action_naturality]
  simp

theorem mulHandle_comul : mulHandle ≫ comulHandle =
    (comulHandle ⊗ₘ comulHandle) ≫ tensorμ one one one one ≫ (mulHandle ⊗ₘ mulHandle) := by
  refine Represents.ext_two (represents_mulHandle.comp represents_comulHandle)
    ((represents_comulHandle.tensor represents_comulHandle).comp
      ((represents_tensorμ pairs_one pairs_one pairs_one pairs_one).comp
        (represents_mulHandle.tensor represents_mulHandle))) ?_
  exact mul_comul_act _ _ _ _ _ mulT_action (comulT_action _ _)

theorem unitHandle_comul :
    unitHandle ≫ comulHandle = (λ_ (𝟙_ HandlebodyCat)).inv ≫ (unitHandle ⊗ₘ unitHandle) := by
  refine Represents.ext_two (represents_unitHandle.comp represents_comulHandle)
    ((represents_leftUnitor pairs_unit).2.comp
      (represents_unitHandle.tensor represents_unitHandle)) ?_
  rw [comp_whiskerRight, Category.assoc, comulT_action, cupOne_action, comp_whiskerRight,
    Category.assoc, whisker_pairAct, cupOne_action, pairAct, tensor_left_unitality]

theorem mulHandle_counit :
    mulHandle ≫ counitHandle = (counitHandle ⊗ₘ counitHandle) ≫ (λ_ (𝟙_ HandlebodyCat)).hom :=
  (represents_mulHandle.comp represents_counitHandle).eq_of_tangle
    ((represents_counitHandle.tensor represents_counitHandle).comp
      (represents_leftUnitor pairs_unit).1) (mul_counit_act _ _ _ action_unit mulT_action)

theorem unitHandle_counit : unitHandle ≫ counitHandle = 𝟙 (𝟙_ HandlebodyCat) :=
  (represents_unitHandle.comp represents_counitHandle).eq_of_tangle (represents_id pairs_unit) (by
    have h := cupOne_action (𝟙_ KirbyTangleCat)
    rw [action_unit, rightUnitor_naturality_assoc, unitors_equal] at h
    exact ((cancel_epi _).1 (h.trans (Category.comp_id _).symm)))

theorem antipodeHandle_left :
    comulHandle ≫ antipodeHandle ▷ one ≫ mulHandle = counitHandle ≫ unitHandle := by
  refine Represents.ext_one (represents_comulHandle.comp
    ((represents_antipodeHandle.whiskerRight pairs_one).comp represents_mulHandle))
    (represents_counitHandle.comp represents_unitHandle) ?_
  let := bundlePairing strand
  have h := antipode_act_left comulT counitTangle (action strand) _ (action_transpose strand) (by
    rw [← Category.assoc, comulT_action, bundlePairing_evaluation,
      ← (isRingNatural_capAt strand).action_naturality, action_unit]
    exact whiskerLeft_scalar _ _)
  rw [comp_whiskerRight, Category.assoc, comp_whiskerRight (f := counitTangle), Category.assoc,
    cupOne_action, ← h, endo_mul_act _ _ _ mulT_action, antipodeT_action]

theorem antipodeHandle_right :
    comulHandle ≫ one ◁ antipodeHandle ≫ mulHandle = counitHandle ≫ unitHandle := by
  refine Represents.ext_one (represents_comulHandle.comp
    ((represents_antipodeHandle.whiskerLeft pairs_one).comp represents_mulHandle))
    (represents_counitHandle.comp represents_unitHandle) ?_
  let := bundlePairing strand
  have h := antipode_act_right comulT counitTangle (action strand) _ (action_transpose strand) (by
    rw [comulT_action, bundlePairing_coevaluation,
      (isRingNatural_cupAt strand).action_naturality, action_unit, Category.assoc])
  rw [comp_whiskerRight, Category.assoc, comp_whiskerRight (f := counitTangle), Category.assoc,
    cupOne_action, ← h, mul_endo_act _ _ _ mulT_action, antipodeT_action]

end Kirby.HandlebodyCat
