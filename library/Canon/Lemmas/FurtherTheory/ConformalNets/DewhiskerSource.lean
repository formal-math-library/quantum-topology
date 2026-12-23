/-
The dewhiskers as the source constructs them.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeExist
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeOver

/-!
# The dewhiskers of the source

The source gives the dewhiskers on vacuum sectors, as composites of unitors and `1 ⊠ 1`
isomorphisms, and extends them to all sectors by naturality in the morphisms of `CN^∼` and `CN_∼`
and in isomorphisms of the whiskered defect. `IsRightDewhiskerMap` and `IsLeftDewhiskerMap` describe
the components of these natural isomorphisms.

## Main results

* `FurtherTheory.ConformalNets.existsUnique_isRightDewhiskerMap`,
  `FurtherTheory.ConformalNets.existsUnique_isLeftDewhiskerMap`: there is exactly one of each.
* `FurtherTheory.ConformalNets.forall_isRightDewhiskerMap_iff`,
  `FurtherTheory.ConformalNets.forall_isLeftDewhiskerMap_iff`: the construction of the source.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {A B C : FiniteNet}

/-- **There is exactly one right dewhisker** of `H`, `K` and `E`, and it is invertible. -/
theorem existsUnique_isRightDewhiskerMap {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
    (K : DefectSector D₂ D₃) (E : Defect B C) :
    ∃! f : (⟨A, C, _, _, O.whiskerRight (O.vertical H K) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight K E)⟩,
      IsRightDewhiskerMap O Ω H K E f.hom :=
  let ⟨f, hf⟩ := exists_isRightDewhiskerMap Ω H K E
  ⟨f, hf, fun _ hg => Iso.ext (hg.unique hf)⟩

/-- **The right dewhiskers are the dewhisker that the source constructs.** Maps `s` from whiskers of
vertical composites to vertical composites of whiskers are right dewhiskers if and only if they lie
over identities, are `τ₀` on vacuum sectors, and are natural in the morphisms `a` of `CN^∼` from `H`
and `b` of `CN_∼` from `K`, over isomorphisms `ε` of the defect between them, and in isomorphisms
`δ` of the defect `E`. Here `τ₀` is the top identity [2-1] beside the vacuum sector of `E`, `1 ⊠ 1`,
[2-1] backwards and `1 ⊠ 1` backwards in both rows. The morphisms act on the whiskers of composites
by `Y = (a ⊠ b) ⊠ H₀(δ)` and on the composites of whiskers by `W = (a ⊠ H₀(δ)) ⊠ (b ⊠ H₀(δ))`. -/
theorem forall_isRightDewhiskerMap_iff
    {s : ∀ ⦃A B C : FiniteNet⦄ ⦃D₁ D₂ D₃ : Defect A B⦄ (H : DefectSector D₁ D₂)
      (K : DefectSector D₂ D₃) (E : Defect B C),
      (⟨A, C, _, _, O.whiskerRight (O.vertical H K) E⟩ : SectorObj) ⟶
        ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight K E)⟩} :
    (∀ {A B C : FiniteNet} {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
      (K : DefectSector D₂ D₃) (E : Defect B C), IsRightDewhiskerMap O Ω H K E (s H K E)) ↔
    (∀ {A B C : FiniteNet} {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
      (K : DefectSector D₂ D₃) (E : Defect B C),
      SectorObj.upperFunctor.map (s H K E) = 𝟙 (⟨A, C, O.comp D₁ E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map (s H K E) = 𝟙 (⟨A, C, O.comp D₃ E⟩ : DefectObj)) ∧
    (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), ∃ i p t,
      IsTopUnitMap O (O.vacuum D) i ∧
        IsFusedMap (O.rightFusion (O.vertical (O.vacuum D) (O.vacuum D)) E)
          (O.rightFusion (O.vacuum D) E) i.toCLM (ContinuousLinearMap.id ℂ _) p ∧
        IsVacuumDoubling O (Ω.hom D E) t ∧ (s (O.vacuum D) (O.vacuum D) E).toCLM = t ∘L p) ∧
    ∀ {A B C A₁ B₁ C₁ : FiniteNet} {D₁ D₂ D₃ : Defect A B} {E : Defect B C}
      {D₁' D₂' D₃' : Defect A₁ B₁} {E' : Defect B₁ C₁} {H : DefectSector D₁ D₂}
      {K : DefectSector D₂ D₃} {H' : DefectSector D₁' D₂'} {K' : DefectSector D₂' D₃'}
      {α : NetIso A.net A₁.net} {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net}
      {ε : DefectIsoOver α β D₂.net D₂'.net} {δ : DefectIsoOver β γ E.net E'.net}
      {κ : DefectIsoOver α γ (O.comp D₂ E).net (O.comp D₂' E').net} {a b w V Y P Q W},
      IsFusedIso (O.fusion D₂ E) (O.fusion D₂' E') ε δ κ →
      IsUpperRelaxedMap ε H.sector H'.sector a → IsLowerRelaxedMap ε K.sector K'.sector b →
      IsVacuumMapOver O δ w →
      IsVerticalMapOver ε (O.verticalFusion H K) (O.verticalFusion H' K') a b V →
      IsFusedMapOver β (O.rightFusion (O.vertical H K) E) (O.rightFusion (O.vertical H' K') E')
        V w Y →
      IsFusedMapOver β (O.rightFusion H E) (O.rightFusion H' E') a w P →
      IsFusedMapOver β (O.rightFusion K E) (O.rightFusion K' E') b w Q →
      IsVerticalMapOver κ (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
        (O.verticalFusion (O.whiskerRight H' E') (O.whiskerRight K' E')) P Q W →
        W ∘L (s H K E).toCLM = (s H' K' E').toCLM ∘L Y := by
  refine ⟨fun h => ⟨fun H K E => (h H K E).1, fun D E => ?_,
    fun hκ ha hb => (h _ _ _).natural_over (h _ _ _) hκ ha hb⟩, ?_⟩
  · obtain ⟨-, i, p, t, hi, hp, ht, h⟩ := h (O.vacuum D) (O.vacuum D) E
    have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
      (isPairMap_id (O.rightFusion (O.vacuum D) E))
    exact ⟨i, p, t, hi, hp, ht, h _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (.refl _)
      (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _)) hid hid
      (.refl _)⟩
  · intro ⟨boundary, vacuum, natural⟩ A B C D₁ D₂ D₃ H K E
    obtain ⟨i, p, t, hi, hp, ht, h⟩ := vacuum D₂ E
    refine ⟨boundary H K E, i, p, t, hi, hp, ht, fun a b V X P Q Z ha hb hV hX hP hQ hZ => ?_⟩
    have key := natural (H := H) (K := K) (H' := O.vacuum D₂) (K' := O.vacuum D₂) (E' := E)
      (κ := DefectIsoOver.id (O.comp D₂ E).net) (fun I => ⟨fun _ => rfl, fun _ => rfl⟩) ha hb
      (isVacuumMapOver_id E) ⟨_, hV⟩ ⟨_, hX⟩ ⟨_, hP⟩ ⟨_, hQ⟩ ⟨_, hZ⟩
    exact key.trans (ContinuousLinearMap.ext fun z => DFunLike.congr_fun h (X z))

/-- **There is exactly one left dewhisker** of `D`, `H` and `K`, and it is invertible. -/
theorem existsUnique_isLeftDewhiskerMap (D : Defect A B) {E₁ E₂ E₃ : Defect B C}
    (H : DefectSector E₁ E₂) (K : DefectSector E₂ E₃) :
    ∃! f : (⟨A, C, _, _, O.whiskerLeft D (O.vertical H K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D H) (O.whiskerLeft D K)⟩,
      IsLeftDewhiskerMap O Ω D H K f.hom :=
  let ⟨f, hf⟩ := exists_isLeftDewhiskerMap Ω D H K
  ⟨f, hf, fun _ hg => Iso.ext (hg.unique hf)⟩

/-- **The left dewhiskers are the dewhisker that the source constructs**, the mirror image of the
right one: they lie over identities, are the composite of [2-1], `1 ⊠ 1` and their inverses on
vacuum sectors, and are natural in the morphisms `a` of `CN^∼` from `H` and `b` of `CN_∼` from `K`,
over isomorphisms `ε` of the defect between them, and in isomorphisms `δ` of the defect `D`. -/
theorem forall_isLeftDewhiskerMap_iff
    {s : ∀ ⦃A B C : FiniteNet⦄ (D : Defect A B) ⦃E₁ E₂ E₃ : Defect B C⦄ (H : DefectSector E₁ E₂)
      (K : DefectSector E₂ E₃),
      (⟨A, C, _, _, O.whiskerLeft D (O.vertical H K)⟩ : SectorObj) ⟶
        ⟨A, C, _, _, O.vertical (O.whiskerLeft D H) (O.whiskerLeft D K)⟩} :
    (∀ {A B C : FiniteNet} (D : Defect A B) {E₁ E₂ E₃ : Defect B C} (H : DefectSector E₁ E₂)
      (K : DefectSector E₂ E₃), IsLeftDewhiskerMap O Ω D H K (s D H K)) ↔
    (∀ {A B C : FiniteNet} (D : Defect A B) {E₁ E₂ E₃ : Defect B C} (H : DefectSector E₁ E₂)
      (K : DefectSector E₂ E₃),
      SectorObj.upperFunctor.map (s D H K) = 𝟙 (⟨A, C, O.comp D E₁⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map (s D H K) = 𝟙 (⟨A, C, O.comp D E₃⟩ : DefectObj)) ∧
    (∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C), ∃ i p t,
      IsTopUnitMap O (O.vacuum E) i ∧
        IsFusedMap (O.leftFusion D (O.vertical (O.vacuum E) (O.vacuum E)))
          (O.leftFusion D (O.vacuum E)) (ContinuousLinearMap.id ℂ _) i.toCLM p ∧
        IsVacuumDoubling O (Ω.hom D E) t ∧ (s D (O.vacuum E) (O.vacuum E)).toCLM = t ∘L p) ∧
    ∀ {A B C A₁ B₁ C₁ : FiniteNet} {D : Defect A B} {E₁ E₂ E₃ : Defect B C} {D' : Defect A₁ B₁}
      {E₁' E₂' E₃' : Defect B₁ C₁} {H : DefectSector E₁ E₂} {K : DefectSector E₂ E₃}
      {H' : DefectSector E₁' E₂'} {K' : DefectSector E₂' E₃'} {α : NetIso A.net A₁.net}
      {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net} {δ : DefectIsoOver α β D.net D'.net}
      {ε : DefectIsoOver β γ E₂.net E₂'.net}
      {κ : DefectIsoOver α γ (O.comp D E₂).net (O.comp D' E₂').net} {a b w V Y P Q W},
      IsFusedIso (O.fusion D E₂) (O.fusion D' E₂') δ ε κ →
      IsUpperRelaxedMap ε H.sector H'.sector a → IsLowerRelaxedMap ε K.sector K'.sector b →
      IsVacuumMapOver O δ w →
      IsVerticalMapOver ε (O.verticalFusion H K) (O.verticalFusion H' K') a b V →
      IsFusedMapOver β (O.leftFusion D (O.vertical H K)) (O.leftFusion D' (O.vertical H' K'))
        w V Y →
      IsFusedMapOver β (O.leftFusion D H) (O.leftFusion D' H') w a P →
      IsFusedMapOver β (O.leftFusion D K) (O.leftFusion D' K') w b Q →
      IsVerticalMapOver κ (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
        (O.verticalFusion (O.whiskerLeft D' H') (O.whiskerLeft D' K')) P Q W →
        W ∘L (s D H K).toCLM = (s D' H' K').toCLM ∘L Y := by
  refine ⟨fun h => ⟨fun D _ _ _ H K => (h D H K).1, fun D E => ?_,
    fun hκ ha hb => (h _ _ _).natural_over (h _ _ _) hκ ha hb⟩, ?_⟩
  · obtain ⟨-, i, p, l, t, hi, hp, ⟨-, rfl⟩, ht, h⟩ := h D (O.vacuum E) (O.vacuum E)
    have hid := isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl)
      (isPairMap_id (O.leftFusion D (O.vacuum E)))
    exact ⟨i, p, t, hi, hp, ht, h _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (.refl _)
      (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _)) hid hid
      (.refl _)⟩
  · intro ⟨boundary, vacuum, natural⟩ A B C D E₁ E₂ E₃ H K
    obtain ⟨i, p, t, hi, hp, ht, h⟩ := vacuum D E₂
    refine ⟨boundary D H K, i, p, _, t, hi, hp, ⟨rfl, rfl⟩, ht,
      fun a b V X P Q Z ha hb hV hX hP hQ hZ => ?_⟩
    have key := natural (H := H) (K := K) (H' := O.vacuum E₂) (K' := O.vacuum E₂) (D' := D)
      (κ := DefectIsoOver.id (O.comp D E₂).net) (fun I => ⟨fun _ => rfl, fun _ => rfl⟩) ha hb
      (isVacuumMapOver_id D) ⟨_, hV⟩ ⟨_, hX⟩ ⟨_, hP⟩ ⟨_, hQ⟩ ⟨_, hZ⟩
    exact key.trans (ContinuousLinearMap.ext fun z => DFunLike.congr_fun h (X z))

end FurtherTheory.ConformalNets

end
