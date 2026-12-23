/-
The chosen interchange cells are those built from the `1 ⊠ 1` isomorphism.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeForms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerAssociator

/-!
# The chosen interchange cells are built from the `1 ⊠ 1` isomorphism

A morphism relaxed around the lower defect point commutes with both continued upper halves, and
one relaxed around the upper point with both gluing intervals. A map induced on a vertical fusion
by two such maps into a vacuum sector is the slice by the second followed by the first. So the
canonical interchanges over the presentation of a fused vacuum sector by the `1 ⊠ 1` isomorphism are
the dewhiskers and half switches for it, and the associators of whiskers through it are the whisker
associators.

## Main results

* `FurtherTheory.ConformalNets.isRightDewhiskerMap_dewhiskerRight`,
  `FurtherTheory.ConformalNets.isLeftDewhiskerMap_dewhiskerLeft`: the dewhiskers.
* `FurtherTheory.ConformalNets.isSwitchMap_switchIso`: the switch.
* `FurtherTheory.ConformalNets.IsRightWhiskerAssociatorMap.isTripleAssociator`,
  `FurtherTheory.ConformalNets.IsLeftWhiskerAssociatorMap.isTripleAssociator`: the associators of
  two whiskers, read on the vectors `(ξ ⊠ η) ⊠ ζ`.
* `FurtherTheory.ConformalNets.isRightWhiskerAssociatorMap_whiskerCompositeRight`,
  `FurtherTheory.ConformalNets.isLeftWhiskerAssociatorMap_whiskerCompositeLeft`,
  `FurtherTheory.ConformalNets.isMiddleWhiskerAssociatorMap_whiskerAssociator`: the associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- A fused map of composites is the composite of the fused maps. -/
theorem IsPairMap.eq_comp {A B C : Net} {D₁ E₁ D₁' E₁' D₁'' E₁'' : BicolouredNet A B}
    {D₂ E₂ D₂' E₂' D₂'' E₂'' : BicolouredNet B C} {F₁ F₂ F₁' F₂' F₁'' F₂'' : BicolouredNet A C}
    {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
    {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {φ'' : BicolouredNet.Fusion D₁'' D₂'' F₁''}
    {ψ'' : BicolouredNet.Fusion E₁'' E₂'' F₂''} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
    {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
    {H'' : Sector D₁'' E₁''} {K'' : Sector D₂'' E₂''} {L'' : Sector F₁'' F₂''}
    {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ' H' K' L'}
    {c'' : HorizontalFusion S φ'' ψ'' H'' K'' L''}
    {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space} {M : L.space →L[ℂ] L'.space}
    {a' : H'.space →L[ℂ] H''.space} {b' : K'.space →L[ℂ] K''.space}
    {M' : L'.space →L[ℂ] L''.space} {a₂ : H.space →L[ℂ] H''.space} {b₂ : K.space →L[ℂ] K''.space}
    {M₂ : L.space →L[ℂ] L''.space} (h' : IsPairMap c' c'' a' b' M')
    (ha : CommutesFirst H H' a) (h : IsPairMap c c' a b M)
    (ha' : CommutesFirst H' H'' a') (h₂ : IsPairMap c c'' a₂ b₂ M₂) (e₁ : a' ∘L a = a₂)
    (e₂ : b' ∘L b = b₂) : M' ∘L M = M₂ := by
  subst e₁ e₂
  exact (h'.comp ha h).unique (ha'.comp ha) h₂

/-- A pairing of two maps into a vacuum sector is the slice by the second followed by the
first. -/
theorem eq_comp_slice {A B : Net} {D E G : BicolouredNet A B}
    {S : StandardForm (E.alg standard).alg} {H : Sector D E} {K : Sector E G} {L : Sector D G}
    {H₀ : Sector E E} {c : VerticalFusion S H K L} {u : S.space ≃ₗᵢ[ℂ] H₀.space}
    {a : H.space →L[ℂ] H₀.space} {b : K.space →L[ℂ] H₀.space} {V : L.space →L[ℂ] H₀.space}
    (h : IsVacuumPairing c u a b V) {W : L.space →L[ℂ] H.space} (hW : IsSlice c u b W) :
    a ∘L W = V :=
  c.ext_tmul fun ξ η => (congrArg a (hW ξ η)).trans (h ξ η).symm

variable {op : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion op} {A B C N : FiniteNet}

/-- **The right dewhisker.** The canonical interchange over the presentation by the `1 ⊠ 1`
isomorphism is the right dewhisker. -/
theorem isRightDewhiskerMap_dewhiskerRight {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
    (K : DefectSector D₂ D₃) {E : Defect B C} {c₀ : op.VacuumPresentation D₂ E}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D₂) E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D₂ E).toCLM) :
    IsRightDewhiskerMap op Ω H K E (Operations.dewhiskerRight H K c₀).hom := by
  refine isRightDewhiskerMap_iff.2 ⟨Operations.dewhiskerRight_boundary H K c₀,
    fun a b V Y P Q Z ha hb hV hY hP hQ hZ => ?_⟩
  have hB : B.net.IsConformal := B.isConformal
  have hu₁ := op.isBimoduleUnitary_vacuumIso D₂
  have hr' := hr.isPairMap rfl
  have bb := hb.isBlackEndMap
  obtain ⟨Vb, hVb⟩ := exists_isSlice (c := op.verticalFusion H K) hu₁ bb.comp_upper
  have cb : CommutesFirst K.sector (op.vacuum D₂).sector b := fun y =>
    comp_black_of_upper isUpper_toBlackEnd_standard bb isBlack_gluingBlack le_rfl
      (B.net.map toGluingBlack y)
  have cVb : CommutesFirst (op.vertical H K).sector H.sector Vb := fun y =>
    hVb.comp_blackEnd hB hu₁ isUpper_toBlackEnd_standard bb
      (B.net.map toGluingBlack y)
  have hM := hr'.comp cb hQ.isPairMap
  simp only [SectorHom.id, ContinuousLinearMap.id_comp] at hM
  obtain ⟨Pd, hPd⟩ := exists_isPairMap (op.rightFusion (op.vertical H K) E) (op.rightFusion H E)
    cVb (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Qd, hQd⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight H E) (op.whiskerRight K E))
    (op.isBimoduleUnitary_vacuumIso (op.comp D₂ E))
    (hM.comp_upper cb bb.comp_leftPart fun _ => rfl)
  have key := Operations.dewhiskerRight_slice bb hVb hM hPd hQd
  have hY' : P ∘L Pd = Y := IsPairMap.eq_comp hP.isPairMap cVb hPd ha.commutesFirst hY.isPairMap
    (eq_comp_slice hV hVb) (ContinuousLinearMap.id_comp _)
  rw [← eq_comp_slice hZ hQd, ← hY', ContinuousLinearMap.comp_assoc, key,
    ContinuousLinearMap.comp_assoc]

/-- The left vertical identity expansion is the comparison with the presentation by the `1 ⊠ 1`
isomorphism. -/
theorem isHorizontalValue_expansionLeft {D : Defect A B} {E : Defect B C} {r l}
    (h : IsVacuumExpansion op Ω D E r l) {c₀ : op.VacuumPresentation D E}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E).toCLM) :
    IsHorizontalValue (op.leftFusion D (op.vacuum E)) c₀ (SectorHom.id _) (SectorHom.id _)
      l.toCLM :=
  h.2 ▸ hr

/-- **The left dewhisker.** The canonical interchange over the presentation by the `1 ⊠ 1`
isomorphism is the left dewhisker. -/
theorem isLeftDewhiskerMap_dewhiskerLeft {D : Defect A B} {E₁ E₂ E₃ : Defect B C}
    (H : DefectSector E₁ E₂) (K : DefectSector E₂ E₃) {c₀ : op.VacuumPresentation D E₂}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E₂) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E₂).toCLM) :
    IsLeftDewhiskerMap op Ω D H K (Operations.dewhiskerLeft H K c₀).hom := by
  obtain ⟨l, hx⟩ := Ω.exists_expansionLeft D E₂
  refine (isLeftDewhiskerMap_iff hx).2 ⟨Operations.dewhiskerLeft_boundary H K c₀,
    fun a b V Y P Q Z ha hb hV hY hP hQ hZ => ?_⟩
  have hu₁ := op.isBimoduleUnitary_vacuumIso E₂
  have hl' := (isHorizontalValue_expansionLeft hx hr).isPairMap rfl
  have bw := hb.isWhiteEndMap
  obtain ⟨Wb, hWb⟩ := exists_isSlice (c := op.verticalFusion H K) hu₁ bw.comp_upper
  have cWb : CommutesSecond (op.vertical H K).sector H.sector Wb := fun n =>
    hWb.comp_whiteEnd B.isConformal hu₁ isUpper_toWhiteEnd_standard bw
      (B.net.map toGluingWhite n)
  have hM := hl'.comp (commutesFirst_id _) hQ.isPairMap
  simp only [SectorHom.id, ContinuousLinearMap.id_comp] at hM
  obtain ⟨Pd, hPd⟩ := exists_isPairMap (op.leftFusion D (op.vertical H K)) (op.leftFusion D H)
    (commutesFirst_id _) cWb
  obtain ⟨Qd, hQd⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft D H) (op.whiskerLeft D K))
    (op.isBimoduleUnitary_vacuumIso (op.comp D E₂))
    (hM.comp_upper (commutesFirst_id _) (fun _ => rfl) bw.comp_rightPart)
  have key := Operations.dewhiskerLeft_slice bw hWb hM hPd hQd
  have hY' : P ∘L Pd = Y := IsPairMap.eq_comp hP.isPairMap (commutesFirst_id _) hPd
    (commutesFirst_id _) hY.isPairMap (ContinuousLinearMap.id_comp _) (eq_comp_slice hV hWb)
  rw [← eq_comp_slice hZ hQd, ← hY', ContinuousLinearMap.comp_assoc, key,
    ContinuousLinearMap.comp_assoc]

section Switch

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}
  {Y : DefectSector (op.comp D E) (op.comp D' E')}
  {c : HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D' E') H.sector K.sector
    Y.sector}

/-- **The first half switch.** The inverse interchange over the presentation by the `1 ⊠ 1`
isomorphism is the first half switch. -/
theorem isFirstHalfSwitch_switchFirst {c₀ : op.VacuumPresentation D' E}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D') E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D' E).toCLM) {r l} (hx : IsVacuumExpansion op Ω D' E r l) :
    IsFirstHalfSwitch op H K r l c (Operations.switchFirst c c₀).symm := by
  obtain rfl := Subsingleton.elim Ω (vacuumFusion op)
  obtain ⟨u₁, l₁⟩ := Operations.switchFirst_boundary c c₀
  refine ⟨hx, map_inv_boundary _ u₁ l₁, fun a b P Q M Z ha hb hP hQ hM hZ => ?_⟩
  have bw := hb.isWhiteEndMap
  have cb : CommutesSecond K.sector (op.vacuum E).sector b := fun n =>
    comp_white_of_upper isUpper_toWhiteEnd_standard bw isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.net.map toGluingWhite n)
  have hM₀ := ((isHorizontalValue_expansionLeft hx hr).isPairMap rfl).comp (commutesFirst_id _)
    hQ.isPairMap
  simp only [SectorHom.id, ContinuousLinearMap.id_comp] at hM₀
  obtain ⟨Pd, hPd⟩ := exists_isPairMap c (op.rightFusion H E) (commutesFirst_id _) cb
  obtain ⟨Qd, hQd⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerRight H E) (op.whiskerLeft D' K))
    (op.isBimoduleUnitary_vacuumIso (op.comp D' E))
    (hM₀.comp_upper (commutesFirst_id _) (fun _ => rfl) bw.comp_rightPart)
  have key := Operations.switchFirst_slice bw hM₀ hPd hQd
  have hM' : P ∘L Pd = M := IsPairMap.eq_comp hP.isPairMap (commutesFirst_id _) hPd
    ha.commutesFirst hM.isPairMap (ContinuousLinearMap.comp_id _) (ContinuousLinearMap.id_comp _)
  have hinv : SectorHom.toCLM (Operations.switchFirst c c₀).hom ∘L
      SectorHom.toCLM (Operations.switchFirst c c₀).inv = ContinuousLinearMap.id ℂ _ :=
    congrArg SectorHom.toCLM (Operations.switchFirst c c₀).inv_hom_id
  rw [← eq_comp_slice hZ hQd, ← hM', ← key]
  simp only [ContinuousLinearMap.comp_assoc]
  exact (congrArg (fun T => r.toCLM ∘L P ∘L Qd ∘L T) hinv).trans
    (congrArg (fun T => r.toCLM ∘L P ∘L T) (ContinuousLinearMap.comp_id Qd))

/-- **The second half switch.** The interchange over the presentation by the `1 ⊠ 1` isomorphism is
the second half switch. -/
theorem isSecondHalfSwitch_switchSecond {c₁ : op.VacuumPresentation D E'}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E') c₁ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E').toCLM) {r l} (hx : IsVacuumExpansion op Ω D E' r l) :
    IsSecondHalfSwitch op Ω H K r l c (Operations.switchSecond c c₁) := by
  have hl := isHorizontalValue_expansionLeft hx hr
  obtain ⟨rfl, -⟩ := id hx
  refine ⟨hx, Operations.switchSecond_boundary c c₁, fun a b P Q M Z ha hb hP hQ hM hZ => ?_⟩
  have ab := ha.isBlackEndMap
  have ca : CommutesFirst H.sector (op.vacuum D).sector a := fun y =>
    comp_black_of_upper isUpper_toBlackEnd_standard ab isBlack_gluingBlack le_rfl
      (B.net.map toGluingBlack y)
  have hM₀ := (hr.isPairMap rfl).comp ca hQ.isPairMap
  simp only [SectorHom.id, ContinuousLinearMap.id_comp] at hM₀
  obtain ⟨Pd, hPd⟩ := exists_isPairMap c (op.leftFusion D K) ca
    (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Qd, hQd⟩ := exists_isSlice
    (c := op.verticalFusion (op.whiskerLeft D K) (op.whiskerRight H E'))
    (op.isBimoduleUnitary_vacuumIso (op.comp D E'))
    (hM₀.comp_upper ca ab.comp_leftPart fun _ => rfl)
  have key := Operations.switchSecond_slice ab hM₀ hPd hQd
  have h₁ := (hr.isPairMap rfl).comp ca hM.isPairMap
  have h₂ := (hl.isPairMap rfl).comp ca
    (hP.isPairMap.comp ca hPd)
  simp only [SectorHom.id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] at h₁ h₂
  have hM' : (Ω.hom D E').toCLM ∘L M = l.toCLM ∘L (P ∘L Pd) := h₁.unique ca h₂
  rw [← eq_comp_slice hZ hQd, hM', ← key]
  simp only [ContinuousLinearMap.comp_assoc]

end Switch

/-- **The switch.** The composite of two interchanges over presentations by the `1 ⊠ 1` isomorphism
is the switch. -/
theorem isSwitchMap_switchIso {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
    (K : DefectSector E E') {c₀ : op.VacuumPresentation D' E} {c₁ : op.VacuumPresentation D E'}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D') E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D' E).toCLM)
    (hr' : IsHorizontalValue (op.rightFusion (op.vacuum D) E') c₁ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E').toCLM) :
    IsSwitchMap op H K (Operations.switchIso H K c₀ c₁).hom := by
  obtain rfl := Subsingleton.elim Ω (vacuumFusion op)
  let c := (exists_horizontalFusion_over (op.middle B) (op.fusion D E) (op.fusion D' E')
    H K).choose_spec.some
  exact ⟨_, c, (Operations.switchFirst c c₀).symm, Operations.switchSecond c c₁,
    isFirstHalfSwitch_switchFirst hr ⟨rfl, rfl⟩, isSecondHalfSwitch_switchSecond hr' ⟨rfl, rfl⟩,
    rfl⟩

/-- The associator of composed defects is the associator map. -/
theorem isDefectAssociatorMap_compAssociator (D : Defect A B) (E : Defect B C) (G : Defect C N) :
    IsDefectAssociatorMap op D E G (op.compAssociator D E G).hom :=
  ⟨⟨rfl, rfl⟩, (op.exists_compAssociator D E G).choose, fun _ _ => rfl,
    (op.exists_compAssociator D E G).choose_spec⟩

section RightWhiskers

variable {D D' : Defect A B} {H : DefectSector D D'} {E : Defect B C} {G : Defect C N}
  {c₀ : op.VacuumPresentation E G}

/-- **The associator of two right whiskers** lies over the associators of defects and is that of
horizontal fusions through the presentation by the `1 ⊠ 1` isomorphism. -/
theorem IsRightWhiskerAssociatorMap.isTripleAssociator {f}
    (hf : IsRightWhiskerAssociatorMap op Ω H E G f)
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum E) G) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom E G).toCLM) :
    (IsDefectAssociatorMap op D E G (SectorObj.upperFunctor.map f) ∧
        IsDefectAssociatorMap op D' E G (SectorObj.lowerFunctor.map f)) ∧
      IsTripleAssociator (op.rightFusion H E) (op.rightFusion (op.whiskerRight H E) G) c₀
        (op.rightFusion H (op.comp E G)) (SectorHom.toCLM f) := by
  obtain ⟨Y, c, a, m, ⟨⟨ha₁, ha₂⟩, ha⟩, ⟨⟨hm₁, hm₂⟩, hm⟩, rfl⟩ := hf
  refine ⟨⟨?_, ?_⟩, fun ξ η θ ζ hθ => (congrArg m.hom.toCLM (ha ξ η θ ζ hθ)).trans
    ((hm.isPairMap.apply ξ ξ _ rfl).trans (congrArg (fun v =>
      (op.rightFusion H (op.comp E G)).iso ((op.rightFusion H (op.comp E G)).product.tmul ξ v))
        (hr.id_tmul η η (fun _ => rfl) ζ)))⟩
  · rw [Functor.map_comp, hm₁]
    exact ha₁
  · rw [Functor.map_comp, hm₂]
    exact ha₂

/-- An isomorphism over the associators of defects that is the associator of horizontal fusions
through the presentation by the `1 ⊠ 1` isomorphism is the associator of two right whiskers. -/
theorem isRightWhiskerAssociatorMap_of_isTripleAssociator
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum E) G) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom E G).toCLM)
    {e : (⟨A, N, _, _, op.whiskerRight (op.whiskerRight H E) G⟩ : SectorObj) ≅
      ⟨A, N, _, _, op.whiskerRight H (op.comp E G)⟩}
    (h₁ : IsDefectAssociatorMap op D E G (SectorObj.upperFunctor.map e.hom))
    (h₂ : IsDefectAssociatorMap op D' E G (SectorObj.lowerFunctor.map e.hom))
    (h : IsTripleAssociator (op.rightFusion H E) (op.rightFusion (op.whiskerRight H E) G) c₀
      (op.rightFusion H (op.comp E G)) (SectorHom.toCLM e.hom)) :
    IsRightWhiskerAssociatorMap op Ω H E G e.hom := by
  obtain ⟨Y, ⟨c⟩⟩ := exists_horizontalFusion_over (op.middle B) (op.fusion D (op.comp E G))
    (op.fusion D' (op.comp E G)) H (op.whiskerRight (op.vacuum E) G)
  have := Ω.isIso_hom E G
  obtain ⟨m, hm, hm'⟩ := exists_horizontalIso c (op.rightFusion H (op.comp E G)) (Iso.refl _)
    (asIso (Ω.hom E G)) ⟨rfl, rfl⟩ (Ω.hom_boundary E G)
  have hm' : IsFusedMap c (op.rightFusion H (op.comp E G)) (ContinuousLinearMap.id ℂ _)
    (Ω.hom E G).toCLM m.hom.toCLM := hm'
  obtain ⟨k₁, k₂⟩ := map_inv_boundary m hm.1 hm.2
  refine ⟨Y, c, e ≪≫ m.symm, m, ⟨⟨?_, ?_⟩, fun ξ η θ ζ hθ => ?_⟩, ⟨hm, hm'⟩, by simp⟩
  · rw [Iso.trans_hom, Functor.map_comp, Iso.symm_hom, k₁]
    exact h₁
  · rw [Iso.trans_hom, Functor.map_comp, Iso.symm_hom, k₂]
    exact h₂
  · refine (congrArg m.inv.toCLM ((h ξ η θ ζ hθ).trans (Eq.trans ?_
      (hm'.isPairMap.apply ξ ξ _ rfl).symm))).trans (Operations.toCLM_hom_inv m.symm _)
    exact congrArg (fun v => (op.rightFusion H (op.comp E G)).iso
      ((op.rightFusion H (op.comp E G)).product.tmul ξ v)) (hr.id_tmul η η (fun _ => rfl) ζ).symm

end RightWhiskers

section LeftWhiskers

variable {D : Defect A B} {E : Defect B C} {G G' : Defect C N} {K : DefectSector G G'}
  {c₀ : op.VacuumPresentation D E}

/-- **The associator of two left whiskers** lies over the associators of defects and is that of
horizontal fusions through the presentation by the `1 ⊠ 1` isomorphism. -/
theorem IsLeftWhiskerAssociatorMap.isTripleAssociator {f}
    (hf : IsLeftWhiskerAssociatorMap op Ω D E K f)
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E).toCLM) :
    (IsDefectAssociatorMap op D E G (SectorObj.upperFunctor.map f) ∧
        IsDefectAssociatorMap op D E G' (SectorObj.lowerFunctor.map f)) ∧
      IsTripleAssociator c₀ (op.leftFusion (op.comp D E) K) (op.leftFusion E K)
        (op.leftFusion D (op.whiskerLeft E K)) (SectorHom.toCLM f) := by
  obtain ⟨X, c, m, a, ⟨hm, hm'⟩, ⟨⟨ha₁, ha₂⟩, ha⟩, rfl⟩ := hf
  obtain ⟨k₁, k₂⟩ := map_inv_boundary m hm.1 hm.2
  refine ⟨⟨?_, ?_⟩, fun ξ η θ ζ hθ => ?_⟩
  · rw [Functor.map_comp, k₁]
    exact ha₁
  · rw [Functor.map_comp, k₂]
    exact ha₂
  · obtain ⟨θ', hθ'⟩ := exists_pairVector (op.rightFusion (op.vacuum D) E) ξ η
    refine (congrArg (fun v => a.hom.toCLM (m.inv.toCLM v)) (hm'.isPairMap.apply θ' θ ζ
      (ContinuousLinearMap.ext fun v => ?_)).symm).trans
        ((congrArg a.hom.toCLM (Operations.toCLM_hom_inv m.symm _)).trans (ha ξ η θ' ζ hθ'))
    exact (hθ v).trans ((hr.id_tmul ξ ξ (fun _ => rfl) _).symm.trans
      (congrArg (Ω.hom D E).toCLM (hθ' v)).symm)

/-- An isomorphism over the associators of defects that is the associator of horizontal fusions
through the presentation by the `1 ⊠ 1` isomorphism is the associator of two left whiskers. -/
theorem isLeftWhiskerAssociatorMap_of_isTripleAssociator
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E).toCLM)
    {e : (⟨A, N, _, _, op.whiskerLeft (op.comp D E) K⟩ : SectorObj) ≅
      ⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E K)⟩}
    (h₁ : IsDefectAssociatorMap op D E G (SectorObj.upperFunctor.map e.hom))
    (h₂ : IsDefectAssociatorMap op D E G' (SectorObj.lowerFunctor.map e.hom))
    (h : IsTripleAssociator c₀ (op.leftFusion (op.comp D E) K) (op.leftFusion E K)
      (op.leftFusion D (op.whiskerLeft E K)) (SectorHom.toCLM e.hom)) :
    IsLeftWhiskerAssociatorMap op Ω D E K e.hom := by
  obtain ⟨X, ⟨c⟩⟩ := exists_horizontalFusion_over (op.middle C) (op.fusion (op.comp D E) G)
    (op.fusion (op.comp D E) G') (op.whiskerRight (op.vacuum D) E) K
  have := Ω.isIso_hom D E
  obtain ⟨m, hm, hm'⟩ := exists_horizontalIso c (op.leftFusion (op.comp D E) K)
    (asIso (Ω.hom D E)) (Iso.refl _) (Ω.hom_boundary D E) ⟨rfl, rfl⟩
  have hm' : IsFusedMap c (op.leftFusion (op.comp D E) K) (Ω.hom D E).toCLM
    (ContinuousLinearMap.id ℂ _) m.hom.toCLM := hm'
  refine ⟨X, c, m, m ≪≫ e, ⟨hm, hm'⟩, ⟨⟨?_, ?_⟩, fun ξ η θ ζ hθ => ?_⟩, by simp⟩
  · rw [Iso.trans_hom, Functor.map_comp, hm.1]
    exact h₁
  · rw [Iso.trans_hom, Functor.map_comp, hm.2]
    exact h₂
  · let θ' := (op.middle C).boundedVectorsComp
      (X := (op.whiskerRight (op.vacuum D) E).sector.firstBimodule)
      (X' := (op.vacuum (op.comp D E)).sector.firstBimodule) (Ω.hom D E).toCLM hm'.first_linear θ
    exact (congrArg e.hom.toCLM (hm'.isPairMap.apply θ θ' ζ rfl)).trans (h ξ η θ' ζ fun v =>
      (congrArg (Ω.hom D E).toCLM (hθ v)).trans (hr.id_tmul ξ ξ (fun _ => rfl) _))

end LeftWhiskers

/-- **The associator of two right whiskers** through the presentation by the `1 ⊠ 1` isomorphism is
the right whisker associator. -/
theorem isRightWhiskerAssociatorMap_whiskerCompositeRight {D D' : Defect A B}
    (H : DefectSector D D') {E : Defect B C} {G : Defect C N} {c₀ : op.VacuumPresentation E G}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum E) G) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom E G).toCLM) :
    IsRightWhiskerAssociatorMap op Ω H E G (Operations.whiskerCompositeRight H c₀).hom := by
  obtain ⟨hu, hl, h⟩ := (Operations.exists_whiskerCompositeRight H c₀).choose_spec
  exact isRightWhiskerAssociatorMap_of_isTripleAssociator hr
    (hu ▸ isDefectAssociatorMap_compAssociator D E G)
    (hl ▸ isDefectAssociatorMap_compAssociator D' E G) h

/-- **The associator of two left whiskers** through the presentation by the `1 ⊠ 1` isomorphism is
the left whisker associator. -/
theorem isLeftWhiskerAssociatorMap_whiskerCompositeLeft {D : Defect A B} {E : Defect B C}
    {G G' : Defect C N} (K : DefectSector G G') {c₀ : op.VacuumPresentation D E}
    (hr : IsHorizontalValue (op.rightFusion (op.vacuum D) E) c₀ (SectorHom.id _) (SectorHom.id _)
      (Ω.hom D E).toCLM) :
    IsLeftWhiskerAssociatorMap op Ω D E K (Operations.whiskerCompositeLeft c₀ K).hom := by
  obtain ⟨hu, hl, h⟩ := (Operations.exists_whiskerCompositeLeft c₀ K).choose_spec
  exact isLeftWhiskerAssociatorMap_of_isTripleAssociator hr
    (hu ▸ isDefectAssociatorMap_compAssociator D E G)
    (hl ▸ isDefectAssociatorMap_compAssociator D E G') h

/-- **The associator of a left and a right whisker** is the middle whisker associator. -/
theorem isMiddleWhiskerAssociatorMap_whiskerAssociator (D : Defect A B) {E E' : Defect B C}
    (K : DefectSector E E') (G : Defect C N) :
    IsMiddleWhiskerAssociatorMap op D K G (op.whiskerAssociator D K G).hom := by
  obtain ⟨hu, hl, h⟩ := (op.exists_whiskerAssociator D K G).choose_spec
  exact ⟨⟨hu ▸ isDefectAssociatorMap_compAssociator D E G,
    hl ▸ isDefectAssociatorMap_compAssociator D E' G⟩, h⟩

end FurtherTheory.ConformalNets

end
