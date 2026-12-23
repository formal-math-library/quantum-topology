/-
The chosen coherence cells of nets are the maps of the source.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.CellSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ExpansionSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VacuumFusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch

/-!
# The chosen coherence cells are the maps of the source

They have the canonical unitors and associators, their expansions are the `1 ⊠ 1` isomorphism, and
their dewhiskers, switch and associators of two right and of two left whiskers are the maps that it
determines.

## Main results

* `FurtherTheory.ConformalNets.exists_interchange`: the cells built from the `1 ⊠ 1` isomorphism.
* `FurtherTheory.ConformalNets.exists_topId`, `FurtherTheory.ConformalNets.exists_bottomId`: the
  unitors.
* `FurtherTheory.ConformalNets.exists_vassoc`, `FurtherTheory.ConformalNets.exists_hassoc`,
  `FurtherTheory.ConformalNets.exists_whiskerAssocM`: the associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- The right expansion is the comparison with the chosen presentation. -/
theorem expandRight_value (C : Choices) {A B B' : FiniteNet} (D : Defect A B) (E : Defect B B') :
    IsHorizontalValue (C.op.rightFusion (C.op.vacuum D) E) (C.presentation D E)
      (SectorHom.id ⟨A, B, D, D, C.op.vacuum D⟩) (SectorHom.id ⟨B, B', E, E, C.op.vacuum E⟩)
      (SectorHom.toCLM (C.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, B', E⟩) rfl).hom) :=
  (exists_fusionComparison (C.op.rightFusion (C.op.vacuum D) E)
    (C.presentation D E)).choose_spec.2.2

variable (C : LawfulChoices) {A B B' N : FiniteNet}

/-- **The chosen cells are built from the `1 ⊠ 1` isomorphism** `Ω`: the right and the left
expansion, the right and the left dewhisker, the switch and the associators of two right and of two
left whiskers. -/
theorem exists_interchange : ∃ Ω : VacuumFusion C.op,
    (∀ {A B B' : FiniteNet} (D : Defect A B) (E : Defect B B') x y e,
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        ∃ f g, HEq (C.transformations.expandR x y e).hom f ∧
          HEq (C.transformations.expandL x y e).hom g ∧ IsVacuumExpansion C.op Ω D E f g) ∧
    (∀ {A B B' : FiniteNet} {D₁ D₂ D₃ : Defect A B} (H : DefectSector D₁ D₂)
      (L : DefectSector D₂ D₃) (E : Defect B B') h k y e eE,
      HEq h (⟨A, B, D₁, D₂, H⟩ : SectorObj) → HEq k (⟨A, B, D₂, D₃, L⟩ : SectorObj) →
        HEq y (⟨B, B', E⟩ : DefectObj) →
          ∃ f, HEq (C.transformations.dewhiskerR h k y e eE).hom f ∧
            IsRightDewhiskerMap C.op Ω H L E f) ∧
    (∀ {A B B' : FiniteNet} (D : Defect A B) {E₁ E₂ E₃ : Defect B B'} (H : DefectSector E₁ E₂)
      (L : DefectSector E₂ E₃) x h k e eD,
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq h (⟨B, B', E₁, E₂, H⟩ : SectorObj) →
        HEq k (⟨B, B', E₂, E₃, L⟩ : SectorObj) →
          ∃ f, HEq (C.transformations.dewhiskerL x h k e eD).hom f ∧
            IsLeftDewhiskerMap C.op Ω D H L f) ∧
    (∀ {A B B' : FiniteNet} {D D' : Defect A B} {E E' : Defect B B'} (H : DefectSector D D')
      (L : DefectSector E E') h k e,
      HEq h (⟨A, B, D, D', H⟩ : SectorObj) → HEq k (⟨B, B', E, E', L⟩ : SectorObj) →
        ∃ f, HEq (C.transformations.switch h k e).hom f ∧ IsSwitchMap C.op H L f) ∧
    (∀ {A B B' N : FiniteNet} {D D' : Defect A B} (H : DefectSector D D') (E : Defect B B')
      (G : Defect B' N) h y z e e',
      HEq h (⟨A, B, D, D', H⟩ : SectorObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        HEq z (⟨B', N, G⟩ : DefectObj) →
          ∃ f, HEq (C.transformations.whiskerAssocR h y z e e').hom f ∧
            IsRightWhiskerAssociatorMap C.op Ω H E G f) ∧
    ∀ {A B B' N : FiniteNet} (D : Defect A B) (E : Defect B B') {G G' : Defect B' N}
      (L : DefectSector G G') x y k e e',
      HEq x (⟨A, B, D⟩ : DefectObj) → HEq y (⟨B, B', E⟩ : DefectObj) →
        HEq k (⟨B', N, G, G', L⟩ : SectorObj) →
          ∃ f, HEq (C.transformations.whiskerAssocL x y k e e').hom f ∧
            IsLeftWhiskerAssociatorMap C.op Ω D E L f := by
  obtain ⟨Ω, hΩ⟩ := exists_vacuumFusion C.toChoices
  have hR := fun {A B B' : FiniteNet} (D : Defect A B) (E : Defect B B') =>
    (hΩ D E).symm ▸ expandRight_value C.toChoices D E
  refine ⟨Ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B B' D E x y e hx hy
    cases hx; cases hy
    exact ⟨_, _, HEq.rfl, HEq.rfl, C.isVacuumExpansion (hΩ D E)⟩
  · intro A B B' D₁ D₂ D₃ H L E h k y e eE hh hk hy
    cases hh; cases hk; cases hy; cases e
    exact ⟨_, HEq.rfl, isRightDewhiskerMap_dewhiskerRight H L (hR D₂ E)⟩
  · intro A B B' D E₁ E₂ E₃ H L x h k e eD hx hh hk
    cases hx; cases hh; cases hk; cases e
    exact ⟨_, HEq.rfl, isLeftDewhiskerMap_dewhiskerLeft H L (hR D E₂)⟩
  · intro A B B' D D' E E' H L h k e hh hk
    cases hh; cases hk
    exact ⟨_, HEq.rfl, isSwitchMap_switchIso H L (hR _ _) (hR _ _)⟩
  · intro A B B' N D D' H E G h y z e e' hh hy hz
    cases hh; cases hy; cases hz
    exact ⟨_, HEq.rfl, isRightWhiskerAssociatorMap_whiskerCompositeRight H (hR E G)⟩
  · intro A B B' N D E G G' L x y k e e' hx hy hk
    cases hx; cases hy; cases hk
    exact ⟨_, HEq.rfl, isLeftWhiskerAssociatorMap_whiskerCompositeLeft L (hR D E)⟩

/-- The top identity is the unitor. -/
theorem exists_topId {D E : Defect A B} (H : DefectSector D E) x
    (hx : HEq x (⟨A, B, D, E, H⟩ : SectorObj)) :
    ∃ f, HEq (C.transformations.topId x).hom f ∧ IsTopUnitMap C.op H f := by
  cases hx
  exact ⟨_, HEq.rfl, (C.op.exists_isTopUnit H).choose_spec.isTopUnitMap⟩

/-- The bottom identity is the unitor. -/
theorem exists_bottomId {D E : Defect A B} (H : DefectSector D E) x
    (hx : HEq x (⟨A, B, D, E, H⟩ : SectorObj)) :
    ∃ f, HEq (C.transformations.bottomId x).hom f ∧ IsBottomUnitMap C.op H f := by
  cases hx
  exact ⟨_, HEq.rfl, (C.op.exists_isBottomUnit H).choose_spec.isBottomUnitMap⟩

/-- The vertical associator is that of Connes fusion. -/
theorem exists_vassoc {D E F G : Defect A B} (H : DefectSector D E) (L : DefectSector E F)
    (M : DefectSector F G) x y z e e' (hx : HEq x (⟨A, B, D, E, H⟩ : SectorObj))
    (hy : HEq y (⟨A, B, E, F, L⟩ : SectorObj)) (hz : HEq z (⟨A, B, F, G, M⟩ : SectorObj)) :
    ∃ f, HEq (C.transformations.vassoc x y z e e').hom f ∧ IsFusionAssociatorMap C.op H L M f := by
  cases hx; cases hy; cases hz; cases e; cases e'
  exact ⟨_, HEq.rfl, (C.op.exists_isAssociatorIso H L M).choose_spec.isFusionAssociatorMap⟩

/-- The associator of defects lies over identities of nets and matches the maps of the three
defects. -/
theorem exists_hassoc (D : Defect A B) (E : Defect B B') (G : Defect B' N) x y z e e'
    (hx : HEq x (⟨A, B, D⟩ : DefectObj)) (hy : HEq y (⟨B, B', E⟩ : DefectObj))
    (hz : HEq z (⟨B', N, G⟩ : DefectObj)) :
    ∃ (f : (⟨A, N, C.op.comp (C.op.comp D E) G⟩ : DefectObj) ⟶
        ⟨A, N, C.op.comp D (C.op.comp E G)⟩)
      (α : DefectIsoOver (NetIso.id A.net) (NetIso.id N.net) (C.op.comp (C.op.comp D E) G).net
        (C.op.comp D (C.op.comp E G)).net),
      HEq (C.transformations.hassoc x y z e e').hom f ∧
        (DefectObj.srcFunctor.map f = 𝟙 A ∧ DefectObj.tgtFunctor.map f = 𝟙 N) ∧
        (∀ I y, f.iso.hom I y = α.hom I y) ∧
        BicolouredNet.IsAssociator (C.op.fusion D E) (C.op.fusion (C.op.comp D E) G)
          (C.op.fusion E G) (C.op.fusion D (C.op.comp E G)) α := by
  cases hx; cases hy; cases hz
  obtain ⟨α, h₁, h₂⟩ := C.op.compAssocIso_isAssociator D E G
  exact ⟨_, α, HEq.rfl, C.op.compAssocIso_boundary ⟨A, B, D⟩ ⟨B, B', E⟩ ⟨B', N, G⟩ rfl rfl, h₁, h₂⟩

/-- The associator of a left and a right whisker is that of Connes fusion. -/
theorem exists_whiskerAssocM (D : Defect A B) {E E' : Defect B B'} (H : DefectSector E E')
    (G : Defect B' N) x h z e e' (hx : HEq x (⟨A, B, D⟩ : DefectObj))
    (hh : HEq h (⟨B, B', E, E', H⟩ : SectorObj)) (hz : HEq z (⟨B', N, G⟩ : DefectObj)) :
    ∃ f, HEq (C.transformations.whiskerAssocM x h z e e').hom f ∧
      IsMiddleWhiskerAssociatorMap C.op D H G f := by
  cases hx; cases hh; cases hz
  exact ⟨_, HEq.rfl, isMiddleWhiskerAssociatorMap_whiskerAssociator D H G⟩

end FurtherTheory.ConformalNets

end
