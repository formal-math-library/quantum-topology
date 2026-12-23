/-
The interchange maps exist for every `1 ⊠ 1` isomorphism.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeMaps

/-!
# Existence of the interchange maps

The `1 ⊠ 1` isomorphism presents the vacuum sector of a fused defect. The canonical interchanges
over this presentation are the dewhiskers, the half switches and the whisker associators, so all of
them exist, and they are isomorphisms.

## Main results

* `FurtherTheory.ConformalNets.exists_isRightDewhiskerMap`,
  `FurtherTheory.ConformalNets.exists_isLeftDewhiskerMap`,
  `FurtherTheory.ConformalNets.exists_isSwitchMap`: the dewhiskers and the switch.
* `FurtherTheory.ConformalNets.exists_isRightWhiskerAssociatorMap`,
  `FurtherTheory.ConformalNets.exists_isLeftWhiskerAssociatorMap`: the associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} (Ω : VacuumFusion O) {A B C N : FiniteNet}

/-- **The right dewhisker exists.** -/
theorem exists_isRightDewhiskerMap {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
    (K : DefectSector D₂ D₃) (E : Defect B C) :
    ∃ e : (⟨A, C, _, _, O.whiskerRight (O.vertical H K) E⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerRight K E)⟩,
      IsRightDewhiskerMap O Ω H K E e.hom := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D₂ E
  exact ⟨_, isRightDewhiskerMap_dewhiskerRight H K hr⟩

/-- **The left dewhisker exists.** -/
theorem exists_isLeftDewhiskerMap (D : Defect A B) {E₁ E₂ E₃ : Defect B C}
    (H : DefectSector E₁ E₂) (K : DefectSector E₂ E₃) :
    ∃ e : (⟨A, C, _, _, O.whiskerLeft D (O.vertical H K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D H) (O.whiskerLeft D K)⟩,
      IsLeftDewhiskerMap O Ω D H K e.hom := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D E₂
  exact ⟨_, isLeftDewhiskerMap_dewhiskerLeft H K hr⟩

section Switch

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}

/-- **The first half switch exists** to every horizontal fusion. -/
theorem exists_isFirstHalfSwitch {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    {r l} (h : IsVacuumExpansion O (vacuumFusion O) D' E r l) :
    ∃ σ, IsFirstHalfSwitch O H K r l c σ := by
  obtain ⟨c₀, hr, -⟩ := (vacuumFusion O).exists_presentation D' E
  exact ⟨_, isFirstHalfSwitch_switchFirst hr h⟩

variable {Ω} in
/-- **The second half switch exists** from every horizontal fusion. -/
theorem exists_isSecondHalfSwitch {Y : DefectSector (O.comp D E) (O.comp D' E')}
    (c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector)
    {r l} (h : IsVacuumExpansion O Ω D E' r l) : ∃ σ, IsSecondHalfSwitch O Ω H K r l c σ := by
  obtain ⟨c₀, hr, -⟩ := Ω.exists_presentation D E'
  exact ⟨_, isSecondHalfSwitch_switchSecond hr h⟩

/-- **The switch exists.** -/
theorem exists_isSwitchMap (H : DefectSector D D') (K : DefectSector E E') :
    ∃ e : (⟨A, C, _, _, O.vertical (O.whiskerRight H E) (O.whiskerLeft D' K)⟩ : SectorObj) ≅
      ⟨A, C, _, _, O.vertical (O.whiskerLeft D K) (O.whiskerRight H E')⟩,
      IsSwitchMap O H K e.hom := by
  obtain ⟨c₀, hr, -⟩ := (vacuumFusion O).exists_presentation D' E
  obtain ⟨c₁, hr', -⟩ := (vacuumFusion O).exists_presentation D E'
  exact ⟨_, isSwitchMap_switchIso H K hr hr'⟩

end Switch

/-- **The associator of two right whiskers exists.** -/
theorem exists_isRightWhiskerAssociatorMap {D D' : Defect A B} (H : DefectSector D D')
    (E : Defect B C) (G : Defect C N) :
    ∃ e : (⟨A, N, _, _, O.whiskerRight (O.whiskerRight H E) G⟩ : SectorObj) ≅
      ⟨A, N, _, _, O.whiskerRight H (O.comp E G)⟩,
      IsRightWhiskerAssociatorMap O Ω H E G e.hom := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation E G
  exact ⟨_, isRightWhiskerAssociatorMap_whiskerCompositeRight H hr⟩

/-- **The associator of two left whiskers exists.** -/
theorem exists_isLeftWhiskerAssociatorMap (D : Defect A B) (E : Defect B C) {G G' : Defect C N}
    (K : DefectSector G G') :
    ∃ e : (⟨A, N, _, _, O.whiskerLeft (O.comp D E) K⟩ : SectorObj) ≅
      ⟨A, N, _, _, O.whiskerLeft D (O.whiskerLeft E K)⟩,
      IsLeftWhiskerAssociatorMap O Ω D E K e.hom := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D E
  exact ⟨_, isLeftWhiskerAssociatorMap_whiskerCompositeLeft K hr⟩

end FurtherTheory.ConformalNets

end
