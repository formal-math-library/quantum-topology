import Canon.Lemmas.CategoryTheory.PositivitySpanClasses
import Canon.Lemmas.FurtherNotions.TheorySpaces.ClassComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.ConstantPullback
import Canon.Lemmas.FurtherNotions.TheorySpaces.EquivariantClasses
import Canon.Lemmas.FurtherNotions.TheorySpaces.SingularSpan

/-!
# Classes of maps of spans are the components of the homotopy pullback of positivity

For a span `D` of naive `ℤ/2`-spectra and a spectrum `A` the maps from `D` to the constant span on
`A` in the homotopy category of spans are the components of the homotopy pullback of
`Map_{ℤ/2}(B, A) → Map_{ℤ/2}(C, A) ← Map(P, A_pos)`.

## Main definitions

* `FurtherNotions.TheorySpaces.spanClassesEquiv D A`: the bijection.

## Main statements

* `FurtherNotions.TheorySpaces.spanClassesEquiv_restrict`: it is natural in the span.
* `FurtherNotions.TheorySpaces.mapπ₀_fst_spanClassesEquiv`: the part of a class on the bulk.
* `FurtherNotions.TheorySpaces.mapπ₀_snd_spanClassesEquiv`: the positive part.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram Supplements Localization.Construction

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- Restriction of the homotopy pullbacks along a map of spans is a weak equivalence when the three
restrictions of coherent maps are. -/
theorem isWeakEquivalence_spanSpace_map {G : Type} [Group G] {F : Action SSet.Spectrum.{0} G}
    (hF : ∀ g, F.ρ g = 𝟙 F.V) (hK : ∀ n, SSet.KanComplex (F.V.X n)) {i : F ⟶ F} (hi : i = 𝟙 F)
    {X X' : PositivitySpan (trivialAction G)} (f : X ⟶ X')
    (hb : IsWeakEquivalence (coherentMapsSpace.restriction f.bulk.hom F.V))
    (hc : IsWeakEquivalence (coherentMapsSpace.restriction f.boundary.hom F.V))
    (hp : IsWeakEquivalence (coherentMapsSpace.restriction f.positive F.V)) :
    IsWeakEquivalence (spanSpace.map hF hi f) := by
  subst hi
  have h₁ : ∀ Q, SSet.KanComplex (coherentMapsSpace Q F.V) := coherentMapsSpace.kanComplex hK
  have h₂ : ∀ E, SSet.KanComplex (equivariantSpace E F) := fun E =>
    have : SSet.KanComplex (actionSpace (conjugationAction E F)) := h₁ E.V
    CobordismLurie.Equivariant.kanComplex_equivariantHom (injective_smulApp_universalSpace _)
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_equivariantSpace_map hK f.bulk hb) hp
    (isWeakEquivalence_equivariantSpace_map hK f.boundary hc) _ _

variable (A : SequentialSpectrum.{0})

/-- The Ω-spectrum of a spectrum with the trivial action. -/
abbrev targetAction : Action SSet.Spectrum.{0} ℤˣ :=
  (stabilisedAction ℤˣ).obj ((GSpectrum.trivial ℤˣ).obj A)

theorem targetAction_ρ (g : ℤˣ) : (targetAction A).ρ g = 𝟙 (targetAction A).V :=
  simplicialStabilisation.map_id A

theorem stabilisedAction_map_id :
    (stabilisedAction ℤˣ).map (𝟙 ((GSpectrum.trivial ℤˣ).obj A)) = 𝟙 (targetAction A) :=
  (stabilisedAction ℤˣ).map_id _

/-- The homotopy pullbacks of spans of spectra of simplicial sets with an action. -/
abbrev targetFunctor : PositivitySpan (trivialAction ℤˣ) ⥤ SSet.{0}ᵒᵖ :=
  spanFunctor (targetAction_ρ A) (stabilisedAction_map_id A)

variable {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)}

/-- The components of the homotopy pullbacks. -/
abbrev spanComponents : PositivitySpan (GSpectrum.trivial ℤˣ) ⥤ (Type)ᵒᵖ :=
  singularSpan ⋙ components (targetFunctor A)

/-- The weak equivalences of spans with the trivial action on the positive spectrum. -/
abbrev trivialSpanEquivalences : MorphismProperty (PositivitySpan (GSpectrum.trivial ℤˣ)) :=
  spanWeakEquivalences (GSpectrum.trivial ℤˣ)

theorem isInvertedBy_spanComponents : trivialSpanEquivalences.IsInvertedBy (spanComponents A) :=
  fun _ _ f hf => isIso_components_map _ _ (isWeakEquivalence_constantPullback_restrict f hf A)

/-- The components of the homotopy pullbacks, on the homotopy category. -/
abbrev hoSpanComponents : trivialSpanEquivalences.Localization ⥤ (Type)ᵒᵖ :=
  lift (spanComponents A) (isInvertedBy_spanComponents A)

/-- The map from the singular complex of the constant span on `A` to the constant span on the
Ω-spectrum. -/
def constantUnit : singularSpan.obj (PositivitySpan.constant (GSpectrum.trivial ℤˣ) A) ⟶
    identitySpan (targetAction_ρ A) where
  bulk := stabilisedUnit _
  boundary := stabilisedUnit _
  positive := simplicialStabilisationUnit.app A
  incl_comm := (congrArg (· ≫ stabilisedUnit ((GSpectrum.trivial ℤˣ).obj A))
    ((GSpectrum.singularAction ℤˣ).map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  proj_comm := Action.hom_ext _ _ ((congrArg (· ≫ simplicialStabilisationUnit.app A)
    (singularSpectrum.map_id A)).trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The class of the identity of the constant span. -/
def constantClass :
    ((hoSpanComponents A).obj (trivialSpanEquivalences.Q.obj (PositivitySpan.constant _ A))).unop :=
  SSet.π₀.mk (((targetFunctor A).map (constantUnit A)).unop.app _
    (identityElement (targetAction_ρ A) (stabilisedAction_map_id A)))

/-- The constant families with contractible parameters are a weak equivalence of spans after
realisation. -/
theorem spanWeakEquivalences_unitSpan {K : SSet.{0}} (hK : IsWeakEquivalence (toUnit K))
    (p : K _⦋0⦌) : trivialSpanEquivalences (realisationSpan.map
      (unitSpan (targetAction_ρ A) K)) := by
  have hF := coherentMapsSpace.kanComplex_simplicialStabilisation A
  exact ⟨weakEquivalences_realisation_unit hF (isWeakEquivalence_toUnit_universalAction hK)
      (p, universalSpaceUnit _),
    weakEquivalences_realisation_unit hF (isWeakEquivalence_toUnit_coneAction ℤˣ hK)
      ((coneAction.base ℤˣ K).hom.app _ p),
    weakEquivalences_spectrumRealisation_map _ (familySpectrum.isWeakEquivalence_unit hK p hF)⟩

/-- The unit of the constant span is a weak equivalence after realisation. -/
theorem spanWeakEquivalences_constantUnit :
    trivialSpanEquivalences (realisationSpan.map (constantUnit A)) :=
  have h := weakEquivalences_spectrumRealisation_map_unit (singularSpectrum.obj A)
    fun m => TopCat.kanComplex_toSSet_obj (TopCat.of (A.space m))
  ⟨h, h, h⟩

/-- Every component is the pullback of the identity along exactly one class. -/
theorem bijective_pull_constantClass (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    Function.Bijective fun φ : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences D (PositivitySpan.constant (GSpectrum.trivial ℤˣ) A) =>
      pull (hoSpanComponents A) φ (constantClass A) := by
  have hF := coherentMapsSpace.kanComplex_simplicialStabilisation A
  have hu : ∀ K, (familySpan.homEquiv (stabilisedAction_map_id A)).symm
      (SSet.const (identityElement (targetAction_ρ A) (stabilisedAction_map_id A))) =
        unitSpan (targetAction_ρ A) K :=
    fun K => (Equiv.symm_apply_eq _).2 (homEquiv_unitSpan _ _ K).symm
  have hr : ∀ {E E' : SSet.Spectrum.{0}} (f : E ⟶ E') (_ : ∀ n, IsWeakEquivalence (f.app n)),
      IsWeakEquivalence (coherentMapsSpace.restriction f (targetAction A).V) := fun f h =>
    coherentMapsSpace.isWeakEquivalence_restriction f h hF
  have hη : ∀ (E : SSet.Spectrum.{0}) n, IsWeakEquivalence ((realisationUnit.app E).app n) :=
    fun E n => Realization.isWeakEquivalence_sSetTopAdj_unit (E.X n)
  have h₀ := spanWeakEquivalences_constantUnit A
  have h₁ := spanWeakEquivalences_unitSpan A isWeakEquivalence_toUnit_point
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hj : trivialSpanEquivalences (realisationSpan.map
      (constantUnit A ≫ unitSpan (targetAction_ρ A) Δ[0])) := by
    rw [realisationSpan.map_comp]
    exact ⟨MorphismProperty.comp_mem _ _ _ h₀.1 h₁.1, MorphismProperty.comp_mem _ _ _ h₀.2.1 h₁.2.1,
      MorphismProperty.comp_mem _ _ _ h₀.2.2 h₁.2.2⟩
  exact bijective_pull_of_represents (targetFunctor A) (familySpan (targetAction_ρ A))
    (fun K E => familySpan.homEquiv (stabilisedAction_map_id A))
    (fun K E E' f g => familySpan.homEquiv_comp (stabilisedAction_map_id A) f g)
    (identityElement (targetAction_ρ A) (stabilisedAction_map_id A))
    realisationSpanAdjunction
    (fun D => ⟨GSpectrum.borelWeakEquivalences_counit ℤˣ D.bulk,
      GSpectrum.borelWeakEquivalences_counit ℤˣ D.boundary,
      weakEquivalences_realisationCounit D.positive⟩) _
    (fun E => isIso_components_map _ _ (isWeakEquivalence_spanSpace_map (targetAction_ρ A) hF
      (stabilisedAction_map_id A) (spanUnit E) (hr _ (hη _)) (hr _ (hη _)) (hr _ (hη _))))
    ((congrArg (fun u => trivialSpanEquivalences (realisationSpan.map u)) (hu Δ[1])).mpr
      (spanWeakEquivalences_unitSpan A isWeakEquivalence_toUnit_interval
        (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (constantUnit A) ((congrArg (fun u => trivialSpanEquivalences
      (realisationSpan.map (constantUnit A ≫ u))) (hu Δ[0])).mpr hj) D

/-- The components of the homotopy pullback of positivity are those of the singular complexes. -/
def componentsEquiv (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    ((hoSpanComponents A).obj (trivialSpanEquivalences.Q.obj D)).unop ≃
      SSet.π₀ (positivityPullback D A) :=
  constantComponents A D

/-- Pulling back along a map of spans is restriction. -/
theorem componentsEquiv_pull (f : D ⟶ D')
    (c : ((hoSpanComponents A).obj (trivialSpanEquivalences.Q.obj D')).unop) :
    componentsEquiv A D (pull (hoSpanComponents A) (trivialSpanEquivalences.Q.map f) c) =
      SSet.mapπ₀ (positivityPullback.restrict f A) (componentsEquiv A D' c) :=
  (congrArg (componentsEquiv A D) (pull_lift_map (spanComponents A) (isInvertedBy_spanComponents A)
    f c)).trans (constantComponents_restrict A f c)

/-- The classes of maps of spans from `D` to the constant span on `A`. -/
abbrev ConstantClasses (D : PositivitySpan (GSpectrum.trivial ℤˣ)) (A : SequentialSpectrum.{0}) :
    Type 1 :=
  PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences D
    (PositivitySpan.constant (GSpectrum.trivial ℤˣ) A)

/-- **The classes of maps of spans to a constant span are the components of the homotopy pullback of
positivity.** -/
def spanClassesEquiv (D : PositivitySpan (GSpectrum.trivial ℤˣ)) (A : SequentialSpectrum.{0}) :
    ConstantClasses D A ≃ SSet.π₀ (positivityPullback D A) :=
  (Equiv.ofBijective _ (bijective_pull_constantClass A D)).trans (componentsEquiv A D)

/-- The bijection is natural in the span. -/
theorem spanClassesEquiv_restrict (r : D ⟶ D') (x : ConstantClasses D' A) :
    spanClassesEquiv D A (PositivitySpan.restrict r x) =
      SSet.mapπ₀ (positivityPullback.restrict r A) (spanClassesEquiv D' A x) :=
  (congrArg (componentsEquiv A D) (pull_comp (hoSpanComponents A)
    (trivialSpanEquivalences.Q.map r) x (constantClass A))).trans (componentsEquiv_pull A r _)

/-- The bulk, as a functor of the homotopy categories. -/
abbrev hoBulk : trivialSpanEquivalences.Localization ⥤
    (GSpectrum.borelWeakEquivalences ℤˣ).Localization :=
  lift (PositivitySpan.bulkFunctor _ ⋙ (GSpectrum.borelWeakEquivalences ℤˣ).Q)
    fun _ _ f hf => (GSpectrum.borelWeakEquivalences ℤˣ).Q_inverts f.bulk hf.1

/-- The part on the bulk of a component of the homotopy pullback of the constant homotopy fixed
points. -/
def bulkComponent (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    ((hoSpanComponents A).obj (trivialSpanEquivalences.Q.obj D)).unop →
      SSet.π₀ (equivariantMaps D.bulk ((GSpectrum.trivial ℤˣ).obj A)) :=
  fun c => SSet.mapπ₀ (hoPullback.fst _ _ : constantPullback D A ⟶ _) c

/-- The part on the bulk is natural. -/
theorem bulkComponent_restrict (f : D ⟶ D') (c : SSet.π₀ (constantPullback D' A)) :
    bulkComponent A D (SSet.mapπ₀ (constantPullback.restrict f A) c) =
      SSet.mapπ₀ (equivariantMaps.map f.bulk (𝟙 _)) (bulkComponent A D' c) :=
  (SSet.mapπ₀_comp_apply _ _ c).symm.trans
    ((congrArg (fun k => SSet.mapπ₀ k c) (hoPullback.map_fst _ _ _ _ _)).trans
      (SSet.mapπ₀_comp_apply _ _ c))

/-- The part on the bulk of the identity is the identity. -/
theorem bulkComponent_constantClass :
    bulkComponent A _ (constantClass A) = identityClass ((GSpectrum.trivial ℤˣ).obj A) := by
  let ι := identityElement (targetAction_ρ A) (stabilisedAction_map_id A)
  let u := stabilisedUnit ((GSpectrum.trivial ℤˣ).obj A)
  have h₁ : (hoPullback.fst _ _).app _ ((spanSpace.map (targetAction_ρ A)
      (stabilisedAction_map_id A) (constantUnit A)).app _ ι) =
        (equivariantSpace.map u ((stabilisedAction ℤˣ).map (𝟙 _))).app _ (identityVertex _) :=
    (congrArg (fun k => k.app _ ι) (spanSpace.map_fst (targetAction_ρ A)
      (stabilisedAction_map_id A) (constantUnit A))).trans
        (congrArg ((equivariantSpace.map u ((stabilisedAction ℤˣ).map (𝟙 _))).app _)
          (fst_identityElement (targetAction_ρ A) (stabilisedAction_map_id A)))
  exact congrArg SSet.π₀.mk (h₁.trans (congrArg (fun i => (equivariantSpace.map u i).app _
    (identityVertex (targetAction A))) (stabilisedAction_map_id A)))

/-- The part on the bulk of the component of a class. -/
theorem bulkComponent_pull (x : ConstantClasses D A) :
    bulkComponent A D (pull (hoSpanComponents A) x (constantClass A)) =
      equivariantClassesEquiv D.bulk ((GSpectrum.trivial ℤˣ).obj A) (PositivitySpan.toBulk x) := by
  have h := apply_pull_of_natural (Φ := hoSpanComponents A)
    (Ψ := hoBulk ⋙ hoEquivariantComponents ((GSpectrum.trivial ℤˣ).obj A))
    (fun D c => bulkComponent A D c) (fun D D' f c => by
      have e : hoBulk.map (trivialSpanEquivalences.Q.map f) =
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map f.bulk := (Category.id_comp _).trans rfl
      refine (congrArg (bulkComponent A D) (pull_lift_map (spanComponents A)
        (isInvertedBy_spanComponents A) f c)).trans ((bulkComponent_restrict A f _).trans ?_)
      exact (pull_toBorelHomotopyCategory_map f.bulk _).symm.trans
        (congrArg (fun k : GSpectrum.BorelHomotopyClasses D.bulk D'.bulk =>
          pull (hoEquivariantComponents ((GSpectrum.trivial ℤˣ).obj A)) k
            (bulkComponent A D' c)) e.symm))
    x (constantClass A)
  exact h.trans (congrArg (pull (hoEquivariantComponents ((GSpectrum.trivial ℤˣ).obj A))
    (PositivitySpan.toBulk x)) (bulkComponent_constantClass A))

/-- The identification of `A` with `A^γ ∧ S^{σ-1}`, followed by the evaluation, is the unit. -/
theorem barStarClass_comp_familyEval : GSpectrum.barStarClass A ≫
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (familyEval A) =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map (familyUnit A) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id (Localization.isoOfHom _
    (GSpectrum.borelWeakEquivalences ℤˣ) _ (borelWeakEquivalences_familyEval A)))).trans
      (Category.comp_id _))

/-- A change of the target of equivariant maps acts on classes by composition. -/
theorem mapπ₀_equivariantMaps_target {X Y Y' : GSpectrum.{0} ℤˣ} (h : Y ⟶ Y')
    (u : GSpectrum.BorelHomotopyClasses X Y) :
    SSet.mapπ₀ (equivariantMaps.map (𝟙 X) h) (equivariantClassesEquiv X Y u) =
      equivariantClassesEquiv X Y' (u ≫ (GSpectrum.toBorelHomotopyCategory ℤˣ).map h) :=
  (equivariantClassesEquiv_map (𝟙 X) h u).symm.trans (congrArg (equivariantClassesEquiv X Y')
    ((congrArg (· ≫ _) ((GSpectrum.toBorelHomotopyCategory ℤˣ).map_id X)).trans
      (Category.id_comp _)))

/-- **The part on the bulk** of a class. -/
theorem mapπ₀_fst_spanClassesEquiv (x : ConstantClasses D A) :
    SSet.mapπ₀ (hoPullback.fst _ _) (spanClassesEquiv D A x) =
      equivariantClassesEquiv D.bulk (barStarTwist A)
        (PositivitySpan.toBulk x ≫ GSpectrum.barStarClass A) := by
  refine (isWeakEquivalence_equivariantMaps_map (𝟙 D.bulk) (familyEval A)
    (MorphismProperty.id_mem _ _) (borelWeakEquivalences_familyEval A)).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((mapπ₀_fst_constantComponents A D _).trans
    ((SSet.mapπ₀_comp_apply _ _ _).trans
      ((congrArg (SSet.mapπ₀ _) (bulkComponent_pull A x)).trans ?_)))
  refine (mapπ₀_equivariantMaps_target (familyUnit A) _).trans
    (Eq.trans ?_ (mapπ₀_equivariantMaps_target (familyEval A) _).symm)
  exact congrArg (equivariantClassesEquiv D.bulk (familyTarget A)) ((congrArg (_ ≫ ·)
    (barStarClass_comp_familyEval A).symm).trans (Category.assoc _ _ _).symm)

open SequentialSpectrum (toHomotopyCategory)

/-- The map out of the positive spectrum of a theory on a span. -/
def positivePart (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    positivityPullback D A ⟶ spectrumMaps D.positive A :=
  hoPullback.snd _ _ ≫ positiveMaps.toMap D.positive A

/-- The positive part is natural. -/
theorem restrict_positivePart (f : D ⟶ D') :
    positivityPullback.restrict f A ≫ positivePart A D =
      positivePart A D' ≫ restriction f.positive A :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ positiveMaps.toMap _ A)
    (hoPullback.map_snd _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (hoPullback.snd _ _ ≫ ·) (positiveMaps.restrict_toMap f.positive A)).trans
        (Category.assoc _ _ _).symm)))

/-- The class of the positive part of a component. -/
def positiveClass (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    (c : SSet.π₀ (positivityPullback D A)) : SequentialSpectrum.HomotopyClasses D.positive A :=
  (Equiv.ofBijective _ bijective_componentOfClass).symm (SSet.mapπ₀ (positivePart A D) c)

theorem componentOfClass_positiveClass (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    (c : SSet.π₀ (positivityPullback D A)) :
    componentOfClass (positiveClass A D c) = SSet.mapπ₀ (positivePart A D) c :=
  (Equiv.ofBijective _ bijective_componentOfClass).apply_symm_apply _

/-- The class of the positive part is natural. -/
theorem positiveClass_restrict (f : D ⟶ D') (c : SSet.π₀ (positivityPullback D' A)) :
    positiveClass A D (SSet.mapπ₀ (positivityPullback.restrict f A) c) =
      toHomotopyCategory.map f.positive ≫ positiveClass A D' c := by
  refine bijective_componentOfClass.1 ((componentOfClass_positiveClass A D _).trans ?_)
  rw [componentOfClass_map_comp, componentOfClass_positiveClass]
  exact (SSet.mapπ₀_comp_apply _ _ c).symm.trans
    ((congrArg (fun k => SSet.mapπ₀ k c) (restrict_positivePart A f)).trans
      (SSet.mapπ₀_comp_apply _ _ c))

/-- The class of the positive part of the identity is the identity. -/
theorem positiveClass_constantClass :
    positiveClass A _ (componentsEquiv A _ (constantClass A)) = 𝟙 _ := by
  refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ ((componentOfClass_map (𝟙 A)).symm.trans
    (congrArg componentOfClass (toHomotopyCategory.map_id A))))
  let ι := identityElement (targetAction_ρ A) (stabilisedAction_map_id A)
  let u := simplicialStabilisationUnit.app A
  have h₁ : (hoPullback.snd _ _).app _ ((spanSpace.map (targetAction_ρ A)
      (stabilisedAction_map_id A) (constantUnit A)).app _ ι) =
        (coherentMapsSpace.restriction u (simplicialStabilisation.obj A)).app _
          (coherentMapsSpace.ofHom (𝟙 _)) :=
    (congrArg (fun k => k.app _ ι) (spanSpace.map_snd (targetAction_ρ A)
      (stabilisedAction_map_id A) (constantUnit A))).trans
        (congrArg ((coherentMapsSpace.restriction u _).app _)
          (snd_identityElement (targetAction_ρ A) (stabilisedAction_map_id A)))
  refine (mapπ₀_snd_constantComponents A _ (constantClass A)).trans
    (congrArg SSet.π₀.mk (h₁.trans ((coherentMapsSpace.source_ofHom u (𝟙 _)).trans
      (congrArg coherentMapsSpace.ofHom ?_))))
  exact (Category.comp_id u).trans ((congrArg (· ≫ u) (singularSpectrum.map_id A)).trans
    (Category.id_comp u)).symm

/-- **The positive part** of a class. -/
theorem mapπ₀_snd_spanClassesEquiv (x : ConstantClasses D A) :
    SSet.mapπ₀ (hoPullback.snd _ _ ≫ positiveMaps.toMap _ _) (spanClassesEquiv D A x) =
      componentOfClass (PositivitySpan.toPositive x) := by
  have h := apply_pull_of_natural (Φ := hoSpanComponents A)
    (Ψ := PositivitySpan.positiveLift ⋙ (yoneda.obj (toHomotopyCategory.obj A)).rightOp)
    (fun D c => positiveClass A D (componentsEquiv A D c)) (fun D D' f c =>
      (congrArg (positiveClass A D) (componentsEquiv_pull A f c)).trans
        ((positiveClass_restrict A f _).trans
          (congrArg (· ≫ positiveClass A D' (componentsEquiv A D' c)) (PositivitySpan.toPositive_map
            (WC := GSpectrum.borelWeakEquivalences ℤˣ) f).symm))) x (constantClass A)
  refine (Equiv.symm_apply_eq _).1 (h.trans ?_)
  exact (congrArg (PositivitySpan.toPositive x ≫ ·) (positiveClass_constantClass A)).trans
    (Category.comp_id _)

end FurtherNotions.TheorySpaces
