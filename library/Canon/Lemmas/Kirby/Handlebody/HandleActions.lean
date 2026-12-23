import Canon.Lemmas.Kirby.Handlebody.ActionFamily
import Canon.Lemmas.Kirby.Handlebody.TwistFamily
import Canon.Lemmas.CategoryTheory.Monoidal.BentAction

/-!
# The actions of the structure tangles of a handle

The tangles of product, coproduct, counit, ribbon morphism, antipode and integrals act on bundles
as composition, as the action on two bundles side by side, as erasing, as the curl, as the
transpose, and as a dotted unknot.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

open ActionAlgebra

attribute [local instance] strandPairing

/-- A pair of strands. -/
abbrev pair : KirbyTangleCat := strand ⊗ strand

/-- The bent action. -/
def proj : pair ⟶ pair :=
  LoopTurn.bend (action strand)

theorem proj_action (A : KirbyTangleCat) : proj ▷ A ≫ action A = action A :=
  bend_action_comp_action A

theorem IsActionFamily.bend_comp_proj {L : KirbyTangleCat}
    {Ψ : ∀ A : KirbyTangleCat, L ⊗ A ⟶ A} (hΨ : IsActionFamily Ψ) :
    LoopTurn.bend (Ψ strand) ≫ proj = LoopTurn.bend (Ψ strand) :=
  hΨ.bend_comp_bend_action

theorem proj_comp_proj : proj ≫ proj = proj :=
  isActionFamily_action.bend_comp_proj

theorem detects_proj : Detects proj (action strand) :=
  detects_bend _

/-- The two inner ends of two pairs joined by a maximum. -/
def mulTangle : pair ⊗ pair ⟶ pair :=
  (α_ strand strand pair).hom ≫
    strand ◁ ((α_ strand strand strand).inv ≫ capOne ▷ strand ≫ (λ_ strand).hom)

theorem bend_whiskerRight_mulTangle {L : KirbyTangleCat} (F : L ⊗ strand ⟶ strand) :
    LoopTurn.bend F ▷ pair ≫ mulTangle = (α_ L strand strand).inv ≫ F ▷ strand :=
  LoopTurn.bend_whiskerRight_merge F

theorem mulTangle_action (A : KirbyTangleCat) :
    ((proj ⊗ₘ proj) ≫ mulTangle ≫ proj) ▷ A ≫ action A =
      (α_ pair pair A).hom ≫ pair ◁ action A ≫ action A := by
  have e : (proj ⊗ₘ proj) ≫ mulTangle = LoopTurn.bend
      ((α_ pair pair strand).hom ≫ pair ◁ action strand ≫ action strand) := by
    rw [tensorHom_def', Category.assoc,
      show proj ▷ pair ≫ mulTangle = _ from bend_whiskerRight_mulTangle (action strand)]
    simp only [proj, LoopTurn.bend]
    monoidal
  rw [← Category.assoc, e, comp_whiskerRight, Category.assoc, proj_action]
  exact isActionFamily_action_action.bend_action A

theorem cupOne_comp_proj : cupOne ≫ proj = cupOne := by
  have h := isActionFamily_leftUnitor.bend_comp_proj
  rw [LoopTurn.bend_leftUnitor] at h
  exact h

/-- A bottom arc through a dotted unknot of its own. -/
def counitTangle : pair ⟶ 𝟙_ KirbyTangleCat :=
  strand ◁ ringAt strand ≫ capOne

theorem action_unit : action (𝟙_ KirbyTangleCat) = (ρ_ pair).hom ≫ counitTangle := by
  simp only [action, LoopTurn.act, counitTangle]
  rw [ringAt_conj (ρ_ strand) _ (rightUnitor_eq _), show capOne = ε_ strand strand from rfl]
  monoidal

theorem proj_comp_counitTangle : proj ≫ counitTangle = counitTangle := by
  have h := proj_action (𝟙_ KirbyTangleCat)
  rw [action_unit, rightUnitor_naturality_assoc, cancel_epi] at h
  exact h

/-- The coproduct tangle: nested minima, the action on the pair, and a crossing. -/
def comulTangle : pair ⟶ pair ⊗ pair :=
  ((ρ_ pair).inv ≫ pair ◁ cupAt pair ≫ (α_ pair pair pair).inv ≫ action pair ▷ pair) ≫
    (α_ strand strand pair).hom ≫
      strand ◁ ((α_ strand strand strand).inv ≫ (β_ (strand ⊗ strand) strand).hom) ≫
        (α_ strand strand pair).inv

/-- The first factor of the coproduct acting on a bundle. -/
def comulFirst (A : KirbyTangleCat) : pair ⊗ A ⟶ A ⊗ pair :=
  pair ◁ ((ρ_ A).inv ≫ A ◁ cupOne ≫ (α_ A strand strand).inv) ≫
    (α_ pair (A ⊗ strand) strand).inv ≫ action (A ⊗ strand) ▷ strand ≫ (α_ A strand strand).hom

theorem isArcFamily_action_shift (A : KirbyTangleCat) :
    IsArcFamily fun B => (α_ pair A B).hom ≫ action (A ⊗ B) :=
  ((isActionFamily_action.shift A).comp (isArcFamily_whiskerRight (λ_ A).hom)).congr
    fun B => by simp

theorem bendAt_action_shift (A : KirbyTangleCat) :
    (LoopTurn.bendAt ((α_ pair A strand).hom ≫ action (A ⊗ strand)) :
      pair ⊗ A ⟶ A ⊗ pair) = comulFirst A := by
  simp only [LoopTurn.bendAt, comulFirst, show cupOne = η_ strand strand from rfl]
  monoidal

theorem comulFirst_action (A B : KirbyTangleCat) :
    comulFirst A ▷ B ≫ (α_ A pair B).hom ≫ A ◁ action B =
      (α_ pair A B).hom ≫ action (A ⊗ B) := by
  obtain ⟨n⟩ := B
  rw [← bendAt_action_shift]
  exact (isArcFamily_action_shift A).familyLoop_eq n

/-- A family bent at the side is fixed by the bent action. -/
theorem IsArcFamily.bendAt_comp_proj {L M : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A}
    (hΦ : IsArcFamily Φ) :
    LoopTurn.bendAt (Φ strand) ≫ M ◁ proj = LoopTurn.bendAt (Φ strand) := by
  have h : LoopTurn.bendAt (Φ strand) ▷ strand ≫ (α_ M pair strand).hom ≫ M ◁ action strand =
      Φ strand := hΦ.familyLoop_eq 1
  rw [proj, BentAction.bendAt_comp_bend, h]

theorem comulFirst_comp_proj (A : KirbyTangleCat) : comulFirst A ≫ A ◁ proj = comulFirst A := by
  rw [← bendAt_action_shift]
  exact (isArcFamily_action_shift A).bendAt_comp_proj

/-- The other factor moved to the left of the bundle. -/
theorem isArcFamily_comulFirst :
    IsArcFamily fun A => comulFirst A ≫ (β_ pair A).inv := by
  have hE := (isArcFamily_whiskerLeft_action strand).shift strand
  refine ((isArcFamily_whiskerRight ((ρ_ pair).inv ≫ pair ◁ cupOne ≫
      (α_ pair strand strand).inv ≫ (β_ strand (pair ⊗ strand)).inv ≫
        (α_ strand pair strand).inv)).comp (hE.comp
          (isArcFamily_whiskerRight (β_ strand strand).hom))).congr fun A => ?_
  exact (BentAction.actionBirth_braiding_inv (action (A ⊗ strand)) (action (strand ⊗ A))
    (isRingNatural_braiding strand A).action_naturality).symm

theorem bendAt_comulFirst_braiding :
    LoopTurn.bendAt (comulFirst strand ≫ (β_ pair strand).inv) ≫ (β_ pair pair).hom =
      comulTangle := by
  have hβ : (β_ pair strand).inv ▷ strand ≫ (α_ pair strand strand).hom ≫ (β_ pair pair).hom =
      (α_ strand pair strand).hom ≫ strand ◁ (β_ pair strand).hom ≫
        (α_ strand strand pair).inv := by
    rw [BraidedCategory.braiding_tensor_right_hom pair strand strand]
    simp
  simp only [LoopTurn.bendAt, comp_whiskerRight, Category.assoc]
  rw [hβ]
  simp only [comulTangle, comulFirst, show cupOne = η_ strand strand from rfl,
    ← tensor_strand_coevaluation, ExactPairing.tensor_coevaluation]
  monoidal

theorem comulTangle_first (A : KirbyTangleCat) :
    comulTangle ▷ A ≫ (α_ pair pair A).hom ≫ pair ◁ (β_ pair A).hom ≫ (α_ pair A pair).inv ≫
      action A ▷ pair = comulFirst A := by
  obtain ⟨n⟩ := A
  have h : LoopTurn.bendAt (comulFirst strand ≫ (β_ pair strand).inv) ▷ (KirbyTangleCat.mk n) ≫
      (α_ pair pair _).hom ≫ pair ◁ action ⟨n⟩ = comulFirst ⟨n⟩ ≫ (β_ pair ⟨n⟩).inv :=
    isArcFamily_comulFirst.familyLoop_eq n
  have hm : (β_ pair pair).hom ▷ (KirbyTangleCat.mk n) ≫ (α_ pair pair _).hom ≫
      pair ◁ (β_ pair (KirbyTangleCat.mk n)).hom ≫ (α_ pair _ pair).inv ≫ action ⟨n⟩ ▷ pair =
      (α_ pair pair _).hom ≫ pair ◁ action ⟨n⟩ ≫ (β_ pair ⟨n⟩).hom := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp
  rw [← bendAt_comulFirst_braiding, comp_whiskerRight, Category.assoc, hm, reassoc_of% h]
  simp

theorem comulTangle_action (A B : KirbyTangleCat) :
    comulTangle ▷ (A ⊗ B) ≫ pairAct (action A) (action B) = action (A ⊗ B) := by
  have e : comulTangle ▷ (A ⊗ B) ≫ pairAct (action A) (action B) =
      (α_ pair A B).inv ≫ (comulTangle ▷ A ≫ (α_ pair pair A).hom ≫ pair ◁ (β_ pair A).hom ≫
        (α_ pair A pair).inv ≫ action A ▷ pair) ▷ B ≫ (α_ A pair B).hom ≫ A ◁ action B := by
    simp only [pairAct, tensorμ, tensorHom_def]
    monoidal
  rw [e, comulTangle_first, comulFirst_action, Iso.inv_hom_id_assoc]

theorem comulTangle_proj_action (A B : KirbyTangleCat) :
    (proj ≫ comulTangle ≫ (proj ⊗ₘ proj)) ▷ (A ⊗ B) ≫ pairAct (action A) (action B) =
      action (A ⊗ B) := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, whisker_pairAct,
    proj_action, proj_action, comulTangle_action, proj_action]

/-- The positive or negative ribbon morphism. -/
def ribbonTangle (b : Bool) : pair ⟶ pair :=
  proj ≫ bundleTwist b strand ▷ strand

theorem isActionFamily_action_twist (b : Bool) :
    IsActionFamily fun A => action A ≫ bundleTwist b A :=
  (isActionFamily_action.comp (isArcFamily_bundleTwist b)).congr fun A => by simp

theorem ribbonTangle_eq (b : Bool) :
    ribbonTangle b = LoopTurn.bend (action strand ≫ bundleTwist b strand) := by
  simp only [ribbonTangle, proj, LoopTurn.bend, comp_whiskerRight, Category.assoc]

theorem ribbonTangle_comp_proj (b : Bool) : ribbonTangle b ≫ proj = ribbonTangle b := by
  rw [ribbonTangle_eq]
  exact (isActionFamily_action_twist b).bend_comp_proj

theorem ribbonTangle_action (b : Bool) (A : KirbyTangleCat) :
    ribbonTangle b ▷ A ≫ action A = action A ≫ bundleTwist b A := by
  rw [ribbonTangle_eq]
  exact (isActionFamily_action_twist b).bend_action A

theorem action_twist (b : Bool) (A : KirbyTangleCat) :
    pair ◁ bundleTwist b A ≫ action A = action A ≫ bundleTwist b A :=
  (isRingNatural_bundleTwist b A).action_naturality

/-- The crossing and the curl of the antipode. -/
def antipodeTangle : pair ⟶ pair :=
  (β_ strand strand).hom ≫ Curl.curlRight strand ▷ strand

theorem isRingNatural_curl : IsRingNatural (Curl.curlRight strand) :=
  (show bundleTwist true strand = _ from bundleTwist_strand true) ▸
    isRingNatural_bundleTwist true strand

/-- The antipode acts as the transpose. -/
theorem action_transpose (A : KirbyTangleCat) :
    letI := bundlePairing A
    action A ▷ A ≫ ε_ A A = (β_ pair A).hom ▷ A ≫ (α_ A pair A).hom ≫
      A ◁ (antipodeTangle ▷ A ≫ action A) ≫ ε_ A A := by
  obtain ⟨n⟩ := A
  let := bundlePairing (KirbyTangleCat.mk n)
  have hε : HEq (ε_ (KirbyTangleCat.mk n) (KirbyTangleCat.mk n)) (capAt ⟨n⟩) :=
    heq_of_eq (bundlePairing_evaluation _)
  let : ExactPairing (strand ⊗ (KirbyTangleCat.mk n)) (KirbyTangleCat.mk (n + 1)) :=
    inferInstanceAs (ExactPairing (strand ⊗ (KirbyTangleCat.mk n))
      ((KirbyTangleCat.mk n) ⊗ strand))
  have hn : strand ⊗ (KirbyTangleCat.mk n) = ⟨n + 1⟩ := congrArg mk (Nat.add_comm 1 n)
  exact Curl.act_transpose (ringAt (strand ⊗ ⟨n⟩)) (ringAt (strand ⊗ ⟨n⟩))
    (ringAt ((KirbyTangleCat.mk n) ⊗ strand)) (Curl.curlRight strand)
    (turn_of_heq hn (tensor_evaluation_heq rfl rfl hε))
    (isRingNatural_braiding strand ⟨n⟩).ringAt_comm
    (isRingNatural_curl.whiskerRight ⟨n⟩).ringAt_comm.symm
    (Curl.braiding_curl_evaluation curlRight_eq_curlLeft)

theorem proj_comp_antipodeTangle : proj ≫ antipodeTangle = antipodeTangle ≫ proj := by
  have ht : action strand ▷ strand ≫ ε_ strand strand =
      (β_ pair strand).hom ▷ strand ≫ (α_ strand pair strand).hom ≫
        strand ◁ (antipodeTangle ▷ strand ≫ action strand) ≫ ε_ strand strand := by
    have h := action_transpose strand
    rw [bundlePairing_evaluation, nestedCap_strand] at h
    exact h
  exact BentAction.bend_comp_crossingCurl _ _
    (Curl.coevaluation_braiding_curl curlRight_eq_curlLeft) ht

/-- A top arc through a dotted unknot of its own. -/
def cointegralTangle : 𝟙_ KirbyTangleCat ⟶ pair :=
  cupOne ≫ strand ◁ ringAt strand

theorem cointegralTangle_eq :
    cointegralTangle = LoopTurn.bend ((λ_ strand).hom ≫ ringAt strand) := by
  have h1 := ringAt_turn_cup strand
  rw [nestedCup_strand] at h1
  rw [cointegralTangle, ← h1, LoopTurn.bend, show cupOne = η_ strand strand from rfl]
  monoidal

theorem cointegralTangle_comp_proj : cointegralTangle ≫ proj = cointegralTangle := by
  rw [cointegralTangle_eq]
  exact isActionFamily_ringAt.bend_comp_proj

theorem cointegralTangle_action (A : KirbyTangleCat) :
    cointegralTangle ▷ A ≫ action A = (λ_ A).hom ≫ ringAt A := by
  rw [cointegralTangle_eq]
  exact isActionFamily_ringAt.bend_action A

/-- A dotted unknot around the bundle erases an action before it. -/
theorem ringAt_comp_action (A : KirbyTangleCat) :
    pair ◁ ringAt A ≫ action A = counitTangle ▷ A ≫ (λ_ A).hom ≫ ringAt A := by
  have hΨ : IsActionFamily fun A => pair ◁ ringAt A ≫ action A := by
    refine (((isArcFamily_whiskerRight (ρ_ pair).inv).comp
      ((isArcFamily_ring pair (𝟙_ KirbyTangleCat)).comp
        (isArcFamily_whiskerRight (ρ_ pair).hom))).comp isActionFamily_action).congr fun A => ?_
    rw [ringAt_leftUnitor]
    simp
  rw [← hΨ.bend_action A, isActionFamily_action.cut A, action_unit, Iso.inv_hom_id_assoc]

/-- An arc and a dotted unknot of its own cancel. -/
theorem cointegralTangle_comp_cap : cointegralTangle ≫ capOne = 𝟙 (𝟙_ KirbyTangleCat) := by
  have h := ringedClosure_eq (L := 𝟙_ KirbyTangleCat) (N := 𝟙_ KirbyTangleCat)
    (KirbyDiagram.MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0))
  rw [show arcOne (L := 𝟙_ KirbyTangleCat) (N := 𝟙_ KirbyTangleCat)
      (KirbyDiagram.MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)) = 𝟙 _ from
    homMk_sound ((KirbyDiagram.TwoDeformation.tensor_zero _).trans
      (KirbyDiagram.TwoDeformation.tensor_id _ _))] at h
  rw [show homMk ((KirbyDiagram.MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)).realize
      0) = 𝟙 (𝟙_ KirbyTangleCat ⊗ 𝟙_ KirbyTangleCat) from
    homMk_sound ((KirbyDiagram.TwoDeformation.tensor_zero _).trans
      (KirbyDiagram.TwoDeformation.tensor_id _ _))] at h
  rw [cointegralTangle, Category.assoc, show cupOne = η_ strand strand from rfl,
    show capOne = ε_ strand strand from rfl]
  refine Eq.trans ?_ (h.trans (by simp))
  simp only [id_tensorHom]
  monoidal

/-- The closed loop slides over a strand. -/
theorem comulFirst_comp_cap :
    comulFirst strand ≫ strand ◁ capOne ≫ (ρ_ strand).hom =
      (proj ≫ capOne) ▷ strand ≫ (λ_ strand).hom := by
  obtain ⟨T, hT⟩ := IsArcFamily.exists_markedStrand isActionFamily_action
  have h := closing_whiskerRight_eq_slidForm T
  rw [show arcOne T = _ from eq_of_heq (hT strand),
    show arcTwo T = _ from eq_of_heq (hT (strand ⊗ strand)), LoopTurn.slidForm_eq] at h
  have e : LoopTurn.closing (action strand ≫ (λ_ strand).inv) = proj ≫ capOne := by
    simp only [LoopTurn.closing, LoopTurn.bendAt, proj, LoopTurn.bend,
      show capOne = ε_ strand strand from rfl]
    monoidal
  rw [e] at h
  rw [h]
  simp only [comulFirst, show cupOne = η_ strand strand from rfl,
    show capOne = ε_ strand strand from rfl]
  monoidal

end Kirby.KirbyTangleCat
