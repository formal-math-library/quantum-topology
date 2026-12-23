import Canon.Lemmas.Kirby.Handlebody.HandleAxioms
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# The ribbon morphism, copairing and integrals of a handle

The ribbon morphism acts as the curl, the copairing as the inverse double crossing and the
integral element as a dotted unknot; the remaining axioms follow.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyTangleCat ActionAlgebra
open BPHopfObj (insertCopairing)

attribute [local instance] strandPairing

/-- The Hopf algebra of a handle. -/
@[instance_reducible]
def handleHopf : HopfObj one where
  one := unitHandle
  mul := mulHandle
  one_mul := unitHandle_mul
  mul_one := mul_unitHandle
  mul_assoc := mulHandle_assoc
  counit := counitHandle
  comul := comulHandle
  counit_comul := comulHandle_counit_left
  comul_counit := comulHandle_counit_right
  comul_assoc := comulHandle_assoc
  mul_comul := mulHandle_comul
  one_comul := unitHandle_comul
  mul_counit := mulHandle_counit
  one_counit := unitHandle_counit
  antipode := antipodeHandle
  antipode_left := antipodeHandle_left
  antipode_right := antipodeHandle_right

theorem ribbonHandleSigned_comp (b : Bool) :
    ribbonHandleSigned b ≫ ribbonHandleSigned (!b) = 𝟙 one := by
  refine Represents.ext_one ((represents_ribbonHandleSigned b).comp
    (represents_ribbonHandleSigned (!b))) (represents_id pairs_one) ?_
  rw [comp_whiskerRight, Category.assoc, ribbonTangle_action, reassoc_of% (ribbonTangle_action b),
    bundleTwist_comp, Category.comp_id, id_whiskerRight, Category.id_comp]

theorem ribbonTangle_counit (b : Bool) : ribbonTangle b ≫ counitTangle = counitTangle := by
  have h := ribbonTangle_action b (𝟙_ KirbyTangleCat)
  rw [bundleTwist_unit, Category.comp_id, action_unit, rightUnitor_naturality_assoc,
    cancel_epi] at h
  exact h

theorem ribbonHandleSigned_counit (b : Bool) :
    ribbonHandleSigned b ≫ counitHandle = counitHandle :=
  ((represents_ribbonHandleSigned b).comp represents_counitHandle).eq_of_tangle
    represents_counitHandle (ribbonTangle_counit b)

theorem ribbonHandleSigned_mul (b : Bool) :
    ribbonHandleSigned b ▷ one ≫ mulHandle = mulHandle ≫ ribbonHandleSigned b := by
  refine Represents.ext_one (((represents_ribbonHandleSigned b).whiskerRight pairs_one).comp
    represents_mulHandle) (represents_mulHandle.comp (represents_ribbonHandleSigned b)) ?_
  rw [endo_mul_act _ _ _ mulT_action, comp_whiskerRight, Category.assoc, ribbonTangle_action,
    reassoc_of% (mulT_action strand)]

/-- The curl moves between the two strands of a closed-off pair. -/
theorem proj_comp_whiskerLeft_twist :
    proj ≫ strand ◁ bundleTwist true strand = ribbonTangle true := by
  have h : η_ strand strand ≫ bundleTwist true strand ▷ strand =
      η_ strand strand ≫ strand ◁ bundleTwist true strand := by
    rw [bundleTwist_strand]
    exact ExactPairing.coevaluation_turn _ _ (Curl.curl_turn curlRight_eq_curlLeft)
  rw [ribbonTangle_eq, proj, BentAction.bend_comp_whiskerLeft _ _ h, action_twist]

theorem ribbonHandle_antipode : ribbonHandleSigned true ≫ antipodeHandle =
    antipodeHandle ≫ ribbonHandleSigned true := by
  refine ((represents_ribbonHandleSigned true).comp represents_antipodeHandle).eq_of_tangle
    (represents_antipodeHandle.comp (represents_ribbonHandleSigned true)) ?_
  have hK : bundleTwist true strand = Curl.curlRight strand := bundleTwist_strand true
  have hR : antipodeT ≫ ribbonTangle true =
      (proj ≫ antipodeTangle ≫ strand ◁ bundleTwist true strand) ≫ proj := by
    rw [← Category.assoc proj, proj_comp_antipodeTangle, Category.assoc antipodeTangle,
      proj_comp_whiskerLeft_twist, Category.assoc, ribbonTangle_comp_proj, antipodeT,
      Category.assoc, ribbonTangle, ← Category.assoc proj proj, proj_comp_proj]
  rw [hR, antipodeT, ribbonTangle, antipodeTangle, hK]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    reassoc_of% (whisker_exchange (Curl.curlRight strand) (Curl.curlRight strand))]

/-- The copairing. -/
def copairingHandle : 𝟙_ HandlebodyCat ⟶ one ⊗ one :=
  unitHandle ≫ ribbonHandleSigned false ≫ comulHandle ≫
    (ribbonHandleSigned true ⊗ₘ ribbonHandleSigned true)

/-- The tangle of the copairing. -/
def copairingT : 𝟙_ KirbyTangleCat ⟶ pair ⊗ pair :=
  cupOne ≫ ribbonTangle false ≫ comulT ≫ (ribbonTangle true ⊗ₘ ribbonTangle true)

theorem represents_copairingHandle : Represents copairingHandle copairingT :=
  represents_unitHandle.comp ((represents_ribbonHandleSigned false).comp
    (represents_comulHandle.comp
      ((represents_ribbonHandleSigned true).tensor (represents_ribbonHandleSigned true))))

theorem copairingT_action (A B : KirbyTangleCat) :
    copairingT ▷ (A ⊗ B) ≫ pairAct (action A) (action B) =
      (λ_ (A ⊗ B)).hom ≫ omega A B := by
  simp only [copairingT, comp_whiskerRight, Category.assoc]
  rw [whisker_pairAct, ribbonTangle_action, ribbonTangle_action, ← pairAct_comp,
    reassoc_of% (comulT_action A B), reassoc_of% (ribbonTangle_action false (A ⊗ B)),
    reassoc_of% (cupOne_action (A ⊗ B)), bundleTwist_tensor, Category.assoc]
  rw [show @omega _ _ _ (signedBraiding (!false)) A B ≫
      (bundleTwist true A ⊗ₘ bundleTwist true B) =
        (bundleTwist true A ⊗ₘ bundleTwist true B) ≫ omega A B from
    (omega_natural _ _).symm, tensorHom_comp_tensorHom_assoc]
  rw [show bundleTwist false A ≫ bundleTwist true A = 𝟙 A from bundleTwist_comp false A,
    show bundleTwist false B ≫ bundleTwist true B = 𝟙 B from bundleTwist_comp false B,
    id_tensorHom_id, Category.id_comp]

theorem represents_insertCopairing {w : 𝟙_ HandlebodyCat ⟶ one ⊗ one}
    {W : 𝟙_ KirbyTangleCat ⟶ pair ⊗ pair} (h : Represents w W) :
    Represents (insertCopairing w) (insertCopairing W) := by
  unfold insertCopairing
  exact (((represents_rightUnitor pairs_one).2.comp ((h.whiskerLeft pairs_one).comp
    (represents_associator pairs_one pairs_one pairs_one).2)).whiskerRight pairs_one).comp
      (represents_associator (pairs_tensor pairs_one pairs_one) pairs_one pairs_one).1

theorem represents_monodromy {w : 𝟙_ HandlebodyCat ⟶ one ⊗ one}
    {W : 𝟙_ KirbyTangleCat ⟶ pair ⊗ pair} (h : Represents w W) :
    Represents (insertCopairing w ≫ (mulHandle ⊗ₘ mulHandle)) (monodromyWith mulT W) :=
  (represents_insertCopairing h).comp (represents_mulHandle.tensor represents_mulHandle)

theorem copairingHandle_comul :
    copairingHandle ≫ one ◁ comulHandle =
      copairingHandle ≫ insertCopairing copairingHandle ≫ mulHandle ▷ (one ⊗ one) := by
  refine Represents.ext_three
    (represents_copairingHandle.comp (represents_comulHandle.whiskerLeft pairs_one))
    (represents_copairingHandle.comp ((represents_insertCopairing represents_copairingHandle).comp
      (represents_mulHandle.whiskerRight (pairs_tensor pairs_one pairs_one)))) ?_
  rw [insert_mul_act mulT action copairingT mulT_action copairingT_action, comp_whiskerRight,
    Category.assoc, ← id_tensorHom, whisker_pairAct, id_whiskerRight, Category.id_comp,
    comulT_action, copairingT_action]

theorem copairingHandle_comul_left :
    copairingHandle ≫ comulHandle ▷ one ≫ (α_ one one one).hom =
      copairingHandle ≫ ((ρ_ one).inv ≫ one ◁ copairingHandle ≫ (α_ one one one).inv) ▷ one ≫
        (α_ (one ⊗ one) one one).hom ≫ (α_ one one (one ⊗ one)).hom ≫
          one ◁ one ◁ mulHandle := by
  have h2 : pairs (one ⊗ one) = pair ⊗ pair := pairs_tensor pairs_one pairs_one
  refine Represents.ext_three
    (represents_copairingHandle.comp ((represents_comulHandle.whiskerRight pairs_one).comp
      (represents_associator pairs_one pairs_one pairs_one).1))
    (represents_copairingHandle.comp
      ((((represents_rightUnitor pairs_one).2.comp
        ((represents_copairingHandle.whiskerLeft pairs_one).comp
          (represents_associator pairs_one pairs_one pairs_one).2)).whiskerRight pairs_one).comp
        ((represents_associator h2 pairs_one pairs_one).1.comp
          ((represents_associator pairs_one pairs_one h2).1.comp
            ((represents_mulHandle.whiskerLeft pairs_one).whiskerLeft pairs_one))))) ?_
  rw [expand_mul_act mulT action copairingT mulT_action copairingT_action,
    ← tensorHom_id comulT pair, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, pairAct_assoc, ← whisker_exchange_assoc,
    reassoc_of% (whisker_pairAct comulT (𝟙 pair) (pairAct (action strand) (action strand))
      (action strand)), id_whiskerRight, Category.id_comp, comulT_action,
    ← whisker_exchange_assoc, reassoc_of% (copairingT_action (strand ⊗ strand) strand)]
  simp

theorem copairingHandle_counit_left :
    copairingHandle ≫ counitHandle ▷ one ≫ (λ_ one).hom = unitHandle := by
  refine Represents.ext_one (represents_copairingHandle.comp
    ((represents_counitHandle.whiskerRight pairs_one).comp (represents_leftUnitor pairs_one).1))
    represents_unitHandle ?_
  rw [comp_whiskerRight, Category.assoc, ← pairAct_unit_left counitTangle (action strand),
    ← action_unit, ← whisker_exchange_assoc,
    reassoc_of% (copairingT_action (𝟙_ KirbyTangleCat) strand), cupOne_action]
  simp [omega]

theorem copairingHandle_counit_right :
    copairingHandle ≫ one ◁ counitHandle ≫ (ρ_ one).hom = unitHandle := by
  refine Represents.ext_one (represents_copairingHandle.comp
    ((represents_counitHandle.whiskerLeft pairs_one).comp (represents_rightUnitor pairs_one).1))
    represents_unitHandle ?_
  rw [comp_whiskerRight, Category.assoc, ← pairAct_unit_right (action strand) counitTangle,
    ← action_unit, ← whisker_exchange_assoc,
    reassoc_of% (copairingT_action strand (𝟙_ KirbyTangleCat)), cupOne_action]
  simp [omega]
  monoidal

theorem ribbonInv_comul :
    ribbonHandleSigned false ≫ comulHandle = comulHandle ≫ (β_ one one).inv ≫
      (insertCopairing copairingHandle ≫ (mulHandle ⊗ₘ mulHandle)) ≫
        (ribbonHandleSigned false ⊗ₘ ribbonHandleSigned false) := by
  refine Represents.ext_two ((represents_ribbonHandleSigned false).comp represents_comulHandle)
    (represents_comulHandle.comp ((represents_braiding pairs_one pairs_one).2.comp
      ((represents_monodromy represents_copairingHandle).comp
        ((represents_ribbonHandleSigned false).tensor (represents_ribbonHandleSigned false))))) ?_
  have hb : IsRingNatural (β_ strand strand).inv :=
    IsRingNatural.inv _ (isRingNatural_braiding strand strand)
  simp only [comp_whiskerRight, Category.assoc]
  rw [comulT_action, ribbonTangle_action, whisker_pairAct, ribbonTangle_action, ← pairAct_comp,
    ← comp_whiskerRight_assoc (β_ pair pair).inv,
    reassoc_of% (braidingInv_monodromy_act mulT action copairingT mulT_action copairingT_action
      strand strand), ← whisker_exchange_assoc, reassoc_of% (comulT_action strand strand),
    reassoc_of% hb.action_naturality, bundleTwist_tensor]
  rw [show (bundleTwist false strand ⊗ₘ bundleTwist false strand) ≫
      @omega _ _ _ (signedBraiding (!false)) strand strand =
        omega strand strand ≫ (bundleTwist false strand ⊗ₘ bundleTwist false strand) from
    omega_natural _ _]
  simp [omega]

theorem braidingComposite_eq :
    (((λ_ one).inv ≫ copairingHandle ▷ one ≫ (α_ one one one).hom ≫ one ◁ mulHandle) ⊗ₘ
        ((ρ_ one).inv ≫ one ◁ copairingHandle ≫ (α_ one one one).inv ≫ mulHandle ▷ one)) ≫
      (α_ one one (one ⊗ one)).hom ≫ one ◁ (α_ one one one).inv ≫
        (antipodeHandle ⊗ₘ (((insertCopairing copairingHandle ≫ (mulHandle ⊗ₘ mulHandle)) ≫
          (β_ one one).inv ≫ (insertCopairing copairingHandle ≫ (mulHandle ⊗ₘ mulHandle))) ⊗ₘ
            antipodeHandle)) ≫
          one ◁ (α_ one one one).hom ≫ (α_ one one (one ⊗ one)).inv ≫ (mulHandle ⊗ₘ mulHandle) =
      (β_ one one).hom := by
  let := handleHopf
  have hM := represents_monodromy represents_copairingHandle
  have hi := (represents_leftUnitor pairs_unit).2.comp
    (represents_unitHandle.tensor represents_unitHandle)
  have hl : (copairingT ≫ antipodeT ▷ pair) ≫ monodromyWith mulT copairingT =
      (λ_ (𝟙_ KirbyTangleCat)).inv ≫ (cupOne ⊗ₘ cupOne) :=
    ((represents_copairingHandle.comp (represents_antipodeHandle.whiskerRight pairs_one)).comp
      hM).tangle_eq hi (HopfPairing.antipode_monodromy_left copairingHandle
        copairingHandle_comul_left copairingHandle_counit_left)
  have hr : (copairingT ≫ pair ◁ antipodeT) ≫ monodromyWith mulT copairingT =
      (λ_ (𝟙_ KirbyTangleCat)).inv ≫ (cupOne ⊗ₘ cupOne) :=
    ((represents_copairingHandle.comp (represents_antipodeHandle.whiskerLeft pairs_one)).comp
      hM).tangle_eq hi (HopfPairing.antipode_monodromy_right copairingHandle
        copairingHandle_comul copairingHandle_counit_right)
  have h2 : pairs (one ⊗ one) = pair ⊗ pair := pairs_tensor pairs_one pairs_one
  refine Represents.ext_two
    (Represents.comp (Represents.tensor
        ((represents_leftUnitor pairs_one).2.comp
          ((represents_copairingHandle.whiskerRight pairs_one).comp
            ((represents_associator pairs_one pairs_one pairs_one).1.comp
              (represents_mulHandle.whiskerLeft pairs_one))))
        ((represents_rightUnitor pairs_one).2.comp
          ((represents_copairingHandle.whiskerLeft pairs_one).comp
            ((represents_associator pairs_one pairs_one pairs_one).2.comp
              (represents_mulHandle.whiskerRight pairs_one)))))
      ((represents_associator pairs_one pairs_one h2).1.comp
        (((represents_associator pairs_one pairs_one pairs_one).2.whiskerLeft pairs_one).comp
          ((represents_antipodeHandle.tensor ((hM.comp
              ((represents_braiding pairs_one pairs_one).2.comp hM)).tensor
                represents_antipodeHandle)).comp
            (((represents_associator pairs_one pairs_one pairs_one).1.whiskerLeft pairs_one).comp
              ((represents_associator pairs_one pairs_one h2).2.comp
                (represents_mulHandle.tensor represents_mulHandle)))))))
    (represents_braiding pairs_one pairs_one).1 ?_
  exact braidingComposite_act mulT cupOne action copairingT mulT_action copairingT_action
    cupOne_action antipodeT hl hr strand strand

theorem cointegralHandle_integral : cointegralHandle ≫ integralHandle = 𝟙 (𝟙_ HandlebodyCat) :=
  (represents_cointegralHandle.comp represents_integralHandle).eq_of_tangle
    (represents_id pairs_unit) (by
      rw [integralT, ← Category.assoc, cointegralTangle_comp_proj, cointegralTangle_comp_cap])

theorem cointegralHandle_antipode : cointegralHandle ≫ antipodeHandle = cointegralHandle :=
  (represents_cointegralHandle.comp represents_antipodeHandle).eq_of_tangle
    represents_cointegralHandle (by
      have h1 := ringAt_turn_cup strand
      rw [nestedCup_strand] at h1
      have e : cointegralTangle ≫ antipodeTangle = cointegralTangle := by
        rw [cointegralTangle, antipodeTangle, Category.assoc,
          BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight,
          isRingNatural_curl.ringAt_comm, comp_whiskerRight, show cupOne = η_ strand strand from rfl,
          reassoc_of% (Curl.coevaluation_braiding_curl curlRight_eq_curlLeft)]
        exact h1
      rw [antipodeT, ← Category.assoc, e, cointegralTangle_comp_proj])

theorem antipodeHandle_integral : antipodeHandle ≫ integralHandle = integralHandle :=
  (represents_antipodeHandle.comp represents_integralHandle).eq_of_tangle
    represents_integralHandle (by
      rw [integralT, antipodeT, Category.assoc, ← Category.assoc proj proj, proj_comp_proj,
        ← Category.assoc, ← proj_comp_antipodeTangle, Category.assoc, antipodeTangle,
        Category.assoc, show capOne = ε_ strand strand from rfl,
        Curl.braiding_curl_evaluation curlRight_eq_curlLeft])

theorem mul_cointegralHandle :
    (ρ_ one).inv ≫ one ◁ cointegralHandle ≫ mulHandle = counitHandle ≫ cointegralHandle := by
  refine Represents.ext_one ((represents_rightUnitor pairs_one).2.comp
    ((represents_cointegralHandle.whiskerLeft pairs_one).comp represents_mulHandle))
    (represents_counitHandle.comp represents_cointegralHandle) ?_
  rw [comp_whiskerRight, Category.assoc, mul_endo_act _ _ _ mulT_action,
    cointegralTangle_action, comp_whiskerRight, Category.assoc, cointegralTangle_action,
    ← ringAt_comp_action]
  simp

theorem comulHandle_integral :
    comulHandle ≫ one ◁ integralHandle ≫ (ρ_ one).hom = integralHandle ≫ unitHandle := by
  refine Represents.ext_one (represents_comulHandle.comp
    ((represents_integralHandle.whiskerLeft pairs_one).comp (represents_rightUnitor pairs_one).1))
    (represents_integralHandle.comp represents_unitHandle) ?_
  rw [comp_whiskerRight, Category.assoc, whiskerLeft_counit_act, comp_whiskerRight, Category.assoc,
    cupOne_action, integralT, MonoidalCategory.whiskerLeft_comp, comulT]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc strand proj, reassoc_of% (whisker_firstAct
    (A := strand) proj proj (proj ≫ capOne) (action strand)), proj_action,
    reassoc_of% (comulTangle_first strand), MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    reassoc_of% (comulFirst_comp_proj strand), reassoc_of% (comulFirst_comp_proj strand),
    comulFirst_comp_cap, ← comp_whiskerRight_assoc proj (proj ≫ capOne), ← Category.assoc proj,
    proj_comp_proj, comp_whiskerRight, Category.assoc]

theorem ribbon_central :
    (λ_ one).inv ≫ (unitHandle ≫ ribbonHandleSigned true) ▷ one ≫ mulHandle =
      (ρ_ one).inv ≫ one ◁ (unitHandle ≫ ribbonHandleSigned true) ≫ mulHandle := by
  have hu := represents_unitHandle.comp (represents_ribbonHandleSigned true)
  refine Represents.ext_one ((represents_leftUnitor pairs_one).2.comp
    ((hu.whiskerRight pairs_one).comp represents_mulHandle))
    ((represents_rightUnitor pairs_one).2.comp
      ((hu.whiskerLeft pairs_one).comp represents_mulHandle)) ?_
  have e : (cupOne ≫ ribbonTangle true) ▷ strand ≫ action strand =
      (λ_ strand).hom ≫ bundleTwist true strand := by
    rw [comp_whiskerRight, Category.assoc, ribbonTangle_action, reassoc_of% (cupOne_action strand)]
  rw [comp_whiskerRight, Category.assoc, endo_mul_act _ _ _ mulT_action, e, comp_whiskerRight,
    Category.assoc, mul_endo_act _ _ _ mulT_action, e]
  simp [-tensor_whiskerLeft, action_twist]

theorem ribbon_unit_mul (b : Bool) :
    (λ_ (𝟙_ HandlebodyCat)).inv ≫ ((unitHandle ≫ ribbonHandleSigned b) ⊗ₘ
      (unitHandle ≫ ribbonHandleSigned (!b))) ≫ mulHandle = unitHandle := by
  have h := ribbonHandleSigned_mul b
  rw [tensorHom_def', Category.assoc, comp_whiskerRight, Category.assoc, h,
    ← Category.assoc (unitHandle ▷ one), unitHandle_mul, ← Category.assoc ((λ_ _).inv),
    ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
    show ribbonHandleSigned (!b) ≫ ribbonHandleSigned b = 𝟙 one by
      simpa using ribbonHandleSigned_comp (!b)]
  simp

end Kirby.HandlebodyCat
