/-
The half switches as the source constructs them.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeExist
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeOver

/-!
# The half switches of the source

The source gives the half switches on vacuum sectors, as composites of `1 ⊠ 1` isomorphisms and a
unitor, and extends them to all sectors by naturality in the morphisms of `CN^∼` and `CN_∼`.
`IsFirstHalfSwitch` and `IsSecondHalfSwitch` describe the components of these natural isomorphisms.

## Main results

* `FurtherTheory.ConformalNets.existsUnique_isFirstHalfSwitch`,
  `FurtherTheory.ConformalNets.existsUnique_isSecondHalfSwitch`: there is exactly one of each.
* `FurtherTheory.ConformalNets.isFirstHalfSwitch_vacuum_iff`,
  `FurtherTheory.ConformalNets.isSecondHalfSwitch_vacuum_iff`: their values on vacuum sectors.
* `FurtherTheory.ConformalNets.IsFirstHalfSwitch.iff_comparison`: those to other fusions.
* `FurtherTheory.ConformalNets.forall_isFirstHalfSwitch_iff`,
  `FurtherTheory.ConformalNets.forall_isSecondHalfSwitch_iff`: the construction of the source.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {A B C : FiniteNet}

/-- **There is exactly one first half switch** from the vertical composite of whiskers of `H` and
`K` to their horizontal fusion `c`. -/
theorem existsUnique_isFirstHalfSwitch {D D' : Defect A B} {E E' : Defect B C}
    (H : DefectSector D D') (K : DefectSector E E') {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    ∃! σ, IsFirstHalfSwitch O H K ((vacuumFusion O).hom D' E) ((vacuumFusion O).hom D' E) c σ := by
  obtain ⟨σ, hσ⟩ := exists_isFirstHalfSwitch (O := O) c
    (r := (vacuumFusion O).hom D' E) (l := (vacuumFusion O).hom D' E) ⟨rfl, rfl⟩
  exact ⟨σ, hσ, fun τ hτ => Iso.ext (Operations.sectorHom_eq (hτ.2.1.1.trans hσ.2.1.1.symm)
    (hτ.2.1.2.trans hσ.2.1.2.symm) (DFunLike.congr_fun (hσ.comp_comparison hτ (isPairMap_id _))))⟩

/-- **On vacuum sectors the first half switch is `1 ⊠ 1` in both rows, the top identity [2-1] and
`1 ⊠ 1` backwards.** -/
theorem isFirstHalfSwitch_vacuum_iff {D : Defect A B} {E : Defect B C} {σ} :
    IsFirstHalfSwitch O (O.vacuum D) (O.vacuum E) ((vacuumFusion O).hom D E)
        ((vacuumFusion O).hom D E) (O.horizontalFusion (O.vacuum D) (O.vacuum E)) σ ↔
      (SectorObj.upperFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
      ∃ r w j, Iso.hom r = (vacuumFusion O).hom D E ∧
        IsVerticalMap
          (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerLeft D (O.vacuum E)))
          (O.verticalFusion (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E)))
          r.hom.toCLM r.hom.toCLM w ∧
        IsTopUnitMap O (O.vacuum (O.comp D E)) j ∧
          σ.hom.toCLM = r.inv.toCLM ∘L j.toCLM ∘L w := by
  have value {σ} (h : IsFirstHalfSwitch O (O.vacuum D) (O.vacuum E) ((vacuumFusion O).hom D E)
      ((vacuumFusion O).hom D E) (O.horizontalFusion (O.vacuum D) (O.vacuum E)) σ)
      {r w j} (hr : Iso.hom r = (vacuumFusion O).hom D E)
      (hw : IsVerticalMap
        (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerLeft D (O.vacuum E)))
        (O.verticalFusion (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E)))
        r.hom.toCLM r.hom.toCLM w)
      (hj : IsTopUnitMap O (O.vacuum (O.comp D E)) j) :
      σ.hom.toCLM = r.inv.toCLM ∘L j.toCLM ∘L w := by
    have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
      (isPairMap_id (O.horizontalFusion (O.vacuum D) (O.vacuum E)))
    have key := h.2.2 _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) hid hid hid
      (hr ▸ (isVacuumPairing_of_isTopUnitMap hj).comp hw)
    exact ContinuousLinearMap.ext fun z => (Operations.toCLM_hom_inv r.symm _).symm.trans
      (congrArg r.inv.toCLM ((congrArg (fun f => SectorHom.toCLM f (σ.hom.toCLM z)) hr).trans
        (DFunLike.congr_fun key z)))
  constructor
  · intro h
    have := (vacuumFusion O).isIso_hom D E
    obtain ⟨hu, hl⟩ := (vacuumFusion O).hom_boundary D E
    obtain ⟨j, q, hj, hq⟩ := exists_vacuumDoubling (O := O) (asIso ((vacuumFusion O).hom D E)) hu hl
    exact ⟨h.2.1, _, q, j.hom, rfl, hq, hj, value h rfl hq hj⟩
  · rintro ⟨⟨hu, hl⟩, r, w, j, hr, hw, hj, e⟩
    obtain ⟨τ, hτ, -⟩ := existsUnique_isFirstHalfSwitch (O.vacuum D) (O.vacuum E)
      (O.horizontalFusion (O.vacuum D) (O.vacuum E))
    obtain rfl : σ = τ := Iso.ext (Operations.sectorHom_eq (hu.trans hτ.2.1.1.symm)
      (hl.trans hτ.2.1.2.symm) (DFunLike.congr_fun (e.trans (value hτ hr hw hj).symm)))
    exact hτ

/-- **The first half switches are the half switch that the source constructs.** Isomorphisms `s`
from the vertical composites of two whiskers to the horizontal fusions are first half switches if
and only if they lie over identities, are `1 ⊠ 1` in both rows, the top identity [2-1] and `1 ⊠ 1`
backwards on vacuum sectors, and are natural in the morphisms `a` of `CN^∼` from `H`, over
isomorphisms `ε` of the lower defects, and `b` of `CN_∼` from `K`, over isomorphisms `δ` of the
upper defects. These act on the composite of whiskers by `W = (a ⊠ H₀(δ)) ⊠ (H₀(ε) ⊠ b)` and on the
horizontal fusion by `M = a ⊠ b`. -/
theorem forall_isFirstHalfSwitch_iff
    {s : ∀ ⦃A B C : FiniteNet⦄ ⦃D D' : Defect A B⦄ ⦃E E' : Defect B C⦄ (H : DefectSector D D')
      (K : DefectSector E E'),
      (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ≅
        ⟨A, C, _, _, O.horizontal H K⟩} :
    (∀ {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
      (K : DefectSector E E'), IsFirstHalfSwitch O H K ((vacuumFusion O).hom D' E)
        ((vacuumFusion O).hom D' E) (O.horizontalFusion H K) (s H K)) ↔
    (∀ {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
      (K : DefectSector E E'),
      SectorObj.upperFunctor.map (s H K).hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map (s H K).hom = 𝟙 (⟨A, C, O.comp D' E'⟩ : DefectObj)) ∧
    (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), ∃ r w j,
      Iso.hom r = (vacuumFusion O).hom D E ∧
        IsVerticalMap
          (O.verticalFusion (O.whiskerRight (O.vacuum D) E) (O.whiskerLeft D (O.vacuum E)))
          (O.verticalFusion (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E)))
          r.hom.toCLM r.hom.toCLM w ∧
        IsTopUnitMap O (O.vacuum (O.comp D E)) j ∧
          (s (O.vacuum D) (O.vacuum E)).hom.toCLM = r.inv.toCLM ∘L j.toCLM ∘L w) ∧
    ∀ {A B C A₁ B₁ C₁ : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} {D₁ D₁' : Defect A₁ B₁}
      {E₁ E₁' : Defect B₁ C₁} {H : DefectSector D D'} {K : DefectSector E E'}
      {H₁ : DefectSector D₁ D₁'} {K₁ : DefectSector E₁ E₁'} {α : NetIso A.net A₁.net}
      {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net} {ε : DefectIsoOver α β D'.net D₁'.net}
      {δ : DefectIsoOver β γ E.net E₁.net}
      {κ : DefectIsoOver α γ (O.comp D' E).net (O.comp D₁' E₁).net} {a b v w P Q M W},
      IsFusedIso (O.fusion D' E) (O.fusion D₁' E₁) ε δ κ →
      IsUpperRelaxedMap ε H.sector H₁.sector a → IsLowerRelaxedMap δ K.sector K₁.sector b →
      IsVacuumMapOver O ε v → IsVacuumMapOver O δ w →
      IsFusedMapOver β (O.rightFusion H E) (O.rightFusion H₁ E₁) a w P →
      IsFusedMapOver β (O.leftFusion D' K) (O.leftFusion D₁' K₁) v b Q →
      IsFusedMapOver β (O.horizontalFusion H K) (O.horizontalFusion H₁ K₁) a b M →
      IsVerticalMapOver κ (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
        (O.verticalFusion (O.whiskerRight H₁ E₁) (O.whiskerLeft D₁' K₁)) P Q W →
        M ∘L (s H K).hom.toCLM = (s H₁ K₁).hom.toCLM ∘L W := by
  refine ⟨fun h => ⟨fun H K => (h H K).2.1, fun D E => (isFirstHalfSwitch_vacuum_iff.1 (h _ _)).2,
    fun hκ ha hb => (h _ _).natural_over (h _ _) hκ ha hb⟩, ?_⟩
  intro ⟨boundary, vacuum, natural⟩ A B C D D' E E' H K
  refine ⟨⟨rfl, rfl⟩, boundary H K, fun a b P Q M Z ha hb hP hQ hM hZ => ?_⟩
  obtain ⟨r, w, j, hr, hw, hj, h⟩ := vacuum D' E
  obtain ⟨W, hW⟩ := exists_isVerticalMap
    (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
    (O.verticalFusion (O.whiskerRight (O.vacuum D') E) (O.whiskerLeft D' (O.vacuum E)))
    (a := P) (b := Q)
    (fun y => hP.isPairMap.comp_lower hP.first_linear
      (ha.comp_lower _ (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
        (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)) (fun _ => rfl) _)
    fun x => hQ.isPairMap.comp_upper hQ.first_linear (fun _ => rfl)
      (hb.comp_upper _ (show -(5 / 3 : ℝ) ≤ -(1 / 3) by norm_num)
        (show (1 : ℝ) ≤ 5 / 3 by norm_num)) x
  have key := natural (H := H) (K := K) (H₁ := O.vacuum D') (K₁ := O.vacuum E)
    (κ := DefectIsoOver.id (O.comp D' E).net) (fun I => ⟨fun _ => rfl, fun _ => rfl⟩) ha hb
    (isVacuumMapOver_id D') (isVacuumMapOver_id E) ⟨_, hP⟩ ⟨_, hQ⟩ ⟨_, hM⟩ ⟨_, hW⟩
  rw [← hr] at hZ ⊢
  obtain rfl := hZ.unique (((isVacuumPairing_of_isTopUnitMap hj).comp hw).comp hW)
  exact ContinuousLinearMap.ext fun z =>
    (congrArg r.hom.toCLM ((DFunLike.congr_fun key z).trans (DFunLike.congr_fun h (W z)))).trans
      (Operations.toCLM_hom_inv r _)

/-- For another horizontal fusion `c` of `H` and `K` the first half switch is the one to `c₀`,
followed by the comparison `e` of the two fusions. -/
theorem IsFirstHalfSwitch.iff_comparison {D D' : Defect A B} {E E' : Defect B C}
    {H : DefectSector D D'} {K : DefectSector E E'}
    {Y₀ Y : DefectSector (O.comp D E) (O.comp D' E')}
    {c₀ : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y₀.sector}
    {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
    {r l σ₀ σ} (h₀ : IsFirstHalfSwitch O H K r l c₀ σ₀) :
    IsFirstHalfSwitch O H K r l c σ ↔ ∃ e : (⟨A, C, _, _, Y₀⟩ : SectorObj) ≅ ⟨A, C, _, _, Y⟩,
      (SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, O.comp D' E'⟩ : DefectObj)) ∧
      IsFusedMap c₀ c (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) e.hom.toCLM ∧
        σ = σ₀ ≪≫ e := by
  constructor
  · intro h
    obtain ⟨e, he₁, he₂, he⟩ := exists_fusionComparison c₀ c
    have hp := he.isPairMap rfl
    refine ⟨e, ⟨he₁, he₂⟩, isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) hp,
      Iso.ext (Operations.sectorHom_eq (h.2.1.1.trans ?_) (h.2.1.2.trans ?_)
        (DFunLike.congr_fun (h₀.comp_comparison h hp)))⟩
    · rw [Iso.trans_hom, Functor.map_comp, h₀.2.1.1, he₁]
      exact (Category.id_comp _).symm
    · rw [Iso.trans_hom, Functor.map_comp, h₀.2.1.2, he₂]
      exact (Category.id_comp _).symm
  · rintro ⟨e, ⟨he₁, he₂⟩, he, rfl⟩
    refine ⟨h₀.1, ⟨?_, ?_⟩, fun a b P Q M Z ha hb hP hQ hM hZ =>
      h₀.2.2 a b P Q _ Z ha hb hP hQ (hM.comp he) hZ⟩
    · rw [Iso.trans_hom, Functor.map_comp, h₀.2.1.1, he₁]
      exact Category.id_comp _
    · rw [Iso.trans_hom, Functor.map_comp, h₀.2.1.2, he₂]
      exact Category.id_comp _

/-- **There is exactly one second half switch** from the horizontal fusion `c` of `H` and `K` to the
vertical composite of their whiskers. -/
theorem existsUnique_isSecondHalfSwitch {D D' : Defect A B} {E E' : Defect B C}
    (H : DefectSector D D') (K : DefectSector E E') {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector) :
    ∃! σ, IsSecondHalfSwitch O Ω H K (Ω.hom D E') (Ω.hom D E') c σ := by
  obtain ⟨σ, hσ⟩ := exists_isSecondHalfSwitch (O := O) (Ω := Ω) c
    (r := Ω.hom D E') (l := Ω.hom D E') ⟨rfl, rfl⟩
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  have h := DFunLike.congr_fun (hσ.comp_comparison hτ (isPairMap_id _))
  refine Iso.ext (Operations.sectorHom_eq (hτ.2.1.1.trans hσ.2.1.1.symm)
    (hτ.2.1.2.trans hσ.2.1.2.symm) fun v => ?_)
  exact (congrArg τ.hom.toCLM ((Operations.toCLM_hom_inv σ.symm v).symm.trans (h _).symm)).trans
    (Operations.toCLM_hom_inv τ _)

/-- **On vacuum sectors the second half switch is `1 ⊠ 1`, the top identity [2-1] backwards and
`1 ⊠ 1` backwards in both rows.** -/
theorem isSecondHalfSwitch_vacuum_iff {D : Defect A B} {E : Defect B C} {σ} :
    IsSecondHalfSwitch O Ω (O.vacuum D) (O.vacuum E) (Ω.hom D E) (Ω.hom D E)
        (O.horizontalFusion (O.vacuum D) (O.vacuum E)) σ ↔
      (SectorObj.upperFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map σ.hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj)) ∧
      ∃ j, ∃ w : (O.vertical (O.whiskerLeft D (O.vacuum E))
          (O.whiskerRight (O.vacuum D) E)).sector.space ≃L[ℂ]
            (O.vertical (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E))).sector.space,
        IsTopUnitMap O (O.vacuum (O.comp D E)) (Iso.hom j) ∧
        IsVerticalMap
          (O.verticalFusion (O.whiskerLeft D (O.vacuum E)) (O.whiskerRight (O.vacuum D) E))
          (O.verticalFusion (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E)))
          (Ω.hom D E).toCLM (Ω.hom D E).toCLM w ∧
        σ.hom.toCLM = w.symm ∘L j.inv.toCLM ∘L (Ω.hom D E).toCLM := by
  have value {σ} (h : IsSecondHalfSwitch O Ω (O.vacuum D) (O.vacuum E) (Ω.hom D E) (Ω.hom D E)
      (O.horizontalFusion (O.vacuum D) (O.vacuum E)) σ) {t}
      (ht : IsVacuumDoubling O (Ω.hom D E) t) : σ.hom.toCLM = t := by
    obtain ⟨j, q, hj, hq, rfl⟩ := ht
    have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
      (isPairMap_id (O.horizontalFusion (O.vacuum D) (O.vacuum E)))
    have key := h.2.2 _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) hid hid hid
      ((isVacuumPairing_of_isTopUnitMap hj).comp hq)
    exact ContinuousLinearMap.ext fun z => q.injective <|
      (Operations.toCLM_hom_inv j.symm _).symm.trans <|
        (congrArg j.inv.toCLM (DFunLike.congr_fun key z)).symm.trans (q.apply_symm_apply _).symm
  constructor
  · intro h
    have := Ω.isIso_hom D E
    obtain ⟨t, ht⟩ := exists_isVacuumDoubling (Ω.hom_boundary D E).1 (Ω.hom_boundary D E).2
    exact ⟨h.2.1, value h ht ▸ ht⟩
  · rintro ⟨⟨hu, hl⟩, ht⟩
    obtain ⟨τ, hτ, -⟩ := existsUnique_isSecondHalfSwitch (Ω := Ω) (O.vacuum D) (O.vacuum E)
      (O.horizontalFusion (O.vacuum D) (O.vacuum E))
    obtain rfl : σ = τ := Iso.ext (Operations.sectorHom_eq (hu.trans hτ.2.1.1.symm)
      (hl.trans hτ.2.1.2.symm) (DFunLike.congr_fun (value hτ ht).symm))
    exact hτ

/-- **The second half switches are the half switch that the source constructs.** Isomorphisms `s`
from the horizontal fusions to the vertical composites of two whiskers are second half switches if
and only if they lie over identities, are `1 ⊠ 1`, the top identity [2-1] backwards and `1 ⊠ 1`
backwards in both rows on vacuum sectors, and are natural in the morphisms `a` of `CN_∼` from `H`,
over isomorphisms `δ` of the upper defects, and `b` of `CN^∼` from `K`, over isomorphisms `ε` of the
lower defects. These act on the horizontal fusion by `M = a ⊠ b` and on the composite of whiskers by
`W = (H₀(δ) ⊠ b) ⊠ (a ⊠ H₀(ε))`. -/
theorem forall_isSecondHalfSwitch_iff
    {s : ∀ ⦃A B C : FiniteNet⦄ ⦃D D' : Defect A B⦄ ⦃E E' : Defect B C⦄ (H : DefectSector D D')
      (K : DefectSector E E'), (⟨A, C, _, _, O.horizontal H K⟩ : SectorObj) ≅
        ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩} :
    (∀ {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
      (K : DefectSector E E'), IsSecondHalfSwitch O Ω H K (Ω.hom D E') (Ω.hom D E')
        (O.horizontalFusion H K) (s H K)) ↔
    (∀ {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} (H : DefectSector D D')
      (K : DefectSector E E'),
      SectorObj.upperFunctor.map (s H K).hom = 𝟙 (⟨A, C, O.comp D E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map (s H K).hom = 𝟙 (⟨A, C, O.comp D' E'⟩ : DefectObj)) ∧
    (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      ∃ j, ∃ w : (O.vertical (O.whiskerLeft D (O.vacuum E))
          (O.whiskerRight (O.vacuum D) E)).sector.space ≃L[ℂ]
            (O.vertical (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E))).sector.space,
        IsTopUnitMap O (O.vacuum (O.comp D E)) (Iso.hom j) ∧
        IsVerticalMap
          (O.verticalFusion (O.whiskerLeft D (O.vacuum E)) (O.whiskerRight (O.vacuum D) E))
          (O.verticalFusion (O.vacuum (O.comp D E)) (O.vacuum (O.comp D E)))
          (Ω.hom D E).toCLM (Ω.hom D E).toCLM w ∧
        (s (O.vacuum D) (O.vacuum E)).hom.toCLM = w.symm ∘L j.inv.toCLM ∘L (Ω.hom D E).toCLM) ∧
    ∀ {A B C A₁ B₁ C₁ : FiniteNet} {D D' : Defect A B} {E E' : Defect B C} {D₁ D₁' : Defect A₁ B₁}
      {E₁ E₁' : Defect B₁ C₁} {H : DefectSector D D'} {K : DefectSector E E'}
      {H₁ : DefectSector D₁ D₁'} {K₁ : DefectSector E₁ E₁'} {α : NetIso A.net A₁.net}
      {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net} {δ : DefectIsoOver α β D.net D₁.net}
      {ε : DefectIsoOver β γ E'.net E₁'.net}
      {κ : DefectIsoOver α γ (O.comp D E').net (O.comp D₁ E₁').net} {a b v w P Q M W},
      IsFusedIso (O.fusion D E') (O.fusion D₁ E₁') δ ε κ →
      IsLowerRelaxedMap δ H.sector H₁.sector a → IsUpperRelaxedMap ε K.sector K₁.sector b →
      IsVacuumMapOver O δ v → IsVacuumMapOver O ε w →
      IsFusedMapOver β (O.leftFusion D K) (O.leftFusion D₁ K₁) v b P →
      IsFusedMapOver β (O.rightFusion H E') (O.rightFusion H₁ E₁') a w Q →
      IsFusedMapOver β (O.horizontalFusion H K) (O.horizontalFusion H₁ K₁) a b M →
      IsVerticalMapOver κ (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
        (O.verticalFusion (O.whiskerLeft D₁ K₁) (O.whiskerRight H₁ E₁')) P Q W →
        W ∘L (s H K).hom.toCLM = (s H₁ K₁).hom.toCLM ∘L M := by
  refine ⟨fun h => ⟨fun H K => (h H K).2.1, fun D E => (isSecondHalfSwitch_vacuum_iff.1 (h _ _)).2,
    fun hκ ha hb => (h _ _).natural_over (h _ _) hκ ha hb⟩, ?_⟩
  intro ⟨boundary, vacuum, natural⟩ A B C D D' E E' H K
  refine ⟨⟨rfl, rfl⟩, boundary H K, fun a b P Q M Z ha hb hP hQ hM hZ => ?_⟩
  obtain ⟨W, hW⟩ := exists_isVerticalMap
    (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
    (O.verticalFusion (O.whiskerLeft D (O.vacuum E')) (O.whiskerRight (O.vacuum D) E'))
    (a := P) (b := Q)
    (fun y => hP.isPairMap.comp_lower hP.first_linear (fun _ => rfl)
      (hb.comp_lower _ (show -(5 / 3 : ℝ) ≤ -(1 / 3) by norm_num)
        (show (1 : ℝ) ≤ 5 / 3 by norm_num)) _)
    fun x => hQ.isPairMap.comp_upper hQ.first_linear
      (ha.comp_upper _ (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
        (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)) (fun _ => rfl) x
  have key := natural (H := H) (K := K) (H₁ := O.vacuum D) (K₁ := O.vacuum E')
    (κ := DefectIsoOver.id (O.comp D E').net) (fun I => ⟨fun _ => rfl, fun _ => rfl⟩) ha hb
    (isVacuumMapOver_id D) (isVacuumMapOver_id E') ⟨_, hP⟩ ⟨_, hQ⟩ ⟨_, hM⟩ ⟨_, hW⟩
  exact ((IsVacuumDoubling.comp_eq_iff (vacuum D E') hW hZ).1 key).symm

end FurtherTheory.ConformalNets

end
