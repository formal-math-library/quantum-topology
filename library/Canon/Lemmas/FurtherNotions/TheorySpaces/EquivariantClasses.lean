import Canon.Lemmas.HigherCat.RepresentedComponents
import Canon.Lemmas.Supplements.TheorySpaces.EquivariantInvariance
import Canon.Lemmas.FurtherNotions.TheorySpaces.IdentityVertex

/-!
# Equivariant classes of maps are the components of the equivariant spaces of maps

For naive `ℤ/2`-spectra `X` and `Y` the maps in the Borel homotopy category are the components of
the space `Map_{ℤ/2}(X, Y)`, naturally in both: a class is the pullback of the identity of `Y`.

## Main definitions

* `FurtherNotions.TheorySpaces.equivariantClassesEquiv X Y`: the bijection.

## Main statements

* `FurtherNotions.TheorySpaces.equivariantClassesEquiv_map`: it is natural.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram Localization.Construction
open HigherCat.homotopyFixedPoints (universalSpace)

noncomputable section

namespace FurtherNotions.TheorySpaces

section Simplicial

variable {G : Type} [Group G]

/-- The homotopy fixed points of the spaces of coherent maps into a fixed spectrum. -/
def equivariantFunctor (F : Action SSet.Spectrum.{0} G) :
    Action SSet.Spectrum.{0} G ⥤ SSet.{0}ᵒᵖ where
  obj E := op (equivariantSpace E F)
  map f := (equivariantSpace.map f (𝟙 F)).op
  map_id _ := congrArg Quiver.Hom.op equivariantSpace.map_id
  map_comp f f' := congrArg Quiver.Hom.op
    ((congrArg (equivariantSpace.map (f ≫ f')) (Category.comp_id (𝟙 F)).symm).trans
      (equivariantSpace.map_comp f' (𝟙 F) f (𝟙 F)))

/-- The point is contractible. -/
theorem isWeakEquivalence_toUnit_point : IsWeakEquivalence (toUnit (Δ[0] : SSet.{0})) := by
  rw [toUnit_unique (toUnit (Δ[0] : SSet.{0}))
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).hom]
  exact isWeakEquivalence_of_isIso _

/-- The interval is contractible. -/
theorem isWeakEquivalence_toUnit_interval : IsWeakEquivalence (toUnit (Δ[1] : SSet.{0})) := by
  rw [toUnit_unique (toUnit (Δ[1] : SSet.{0}))
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) ≫ toUnit _)]
  exact isWeakEquivalence_stdSimplex_one_from.comp isWeakEquivalence_toUnit_point

/-- The product of a contractible simplicial set with the universal space is contractible. -/
theorem isWeakEquivalence_toUnit_universalAction {K : SSet.{0}}
    (hK : IsWeakEquivalence (toUnit K)) :
    IsWeakEquivalence (toUnit ((universalAction G).obj K).V) := by
  rw [toUnit_unique (toUnit ((universalAction G).obj K).V)
    (K ◁ toUnit (universalSpace (discreteSSet G)) ≫ (ρ_ K).hom ≫ toUnit K)]
  exact ((isWeakEquivalence_toUnit_universalSpace _).tensor_left K).comp
    ((isWeakEquivalence_of_isIso _).comp hK)

variable {F : Action SSet.Spectrum.{0} G} (hF : ∀ n, SSet.KanComplex (F.V.X n))

include hF

/-- Realisation makes the constant families with contractible parameters a weak equivalence. -/
theorem weakEquivalences_realisation_unit {M : Action SSet.{0} G}
    (hM : IsWeakEquivalence (toUnit M.V)) (p : M.V _⦋0⦌) :
    SequentialSpectrum.weakEquivalences (spectrumRealisation.map (familyAction.unit M F).hom) :=
  weakEquivalences_spectrumRealisation_map _ (familySpectrum.isWeakEquivalence_unit hM p hF)

/-- An equivariant map along which restriction of coherent maps is a weak equivalence induces one of
the homotopy fixed points. -/
theorem isWeakEquivalence_equivariantSpace_map {E E' : Action SSet.Spectrum.{0} G} (f : E' ⟶ E)
    (hf : IsWeakEquivalence (coherentMapsSpace.restriction f.hom F.V)) :
    IsWeakEquivalence (equivariantSpace.map f (𝟙 F)) := by
  have hK : ∀ A : Action SSet.Spectrum.{0} G,
      SSet.KanComplex (actionSpace (conjugationAction A F)) :=
    fun A => coherentMapsSpace.kanComplex hF A.V
  refine CobordismLow.isWeakEquivalence_equivariantPostcomp
    (injective_smulApp_universalSpace _) (actionSpace.map (conjugationAction.map f (𝟙 F))) ?_
  exact (congrArg IsWeakEquivalence (conjugationAction.map_hom f)).mpr hf

end Simplicial

/-- A functor sends a map to a bijection of components when it sends it to a weak equivalence. -/
theorem isIso_components_map {D : Type*} [Category D] (P : D ⥤ SSet.{0}ᵒᵖ) {A B : D} (f : A ⟶ B)
    (hf : IsWeakEquivalence (P.map f).unop) : IsIso ((components P).map f) :=
  @isIso_op _ _ _ _ _ ((isIso_iff_bijective _).2 hf.bijective_mapπ₀)

variable (X Y : GSpectrum.{0} ℤˣ)

/-- The components of the equivariant spaces of maps into `Y`. -/
abbrev equivariantComponents : GSpectrum.{0} ℤˣ ⥤ (Type)ᵒᵖ :=
  GSpectrum.singularAction ℤˣ ⋙ components (equivariantFunctor ((stabilisedAction ℤˣ).obj Y))

variable {X Y} in
/-- Restriction and composition of equivariant maps, for the singular complexes and Ω-spectra. -/
theorem equivariantMaps_map_eq {X' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) :
    equivariantMaps.map f (𝟙 Y) = equivariantSpace.map ((GSpectrum.singularAction ℤˣ).map f)
      (𝟙 ((stabilisedAction ℤˣ).obj Y)) :=
  congrArg (equivariantSpace.map ((GSpectrum.singularAction ℤˣ).map f))
    ((stabilisedAction ℤˣ).map_id Y)

theorem isInvertedBy_equivariantComponents :
    (GSpectrum.borelWeakEquivalences ℤˣ).IsInvertedBy (equivariantComponents Y) := fun _ _ f hf =>
  isIso_components_map _ _ ((congrArg IsWeakEquivalence (equivariantMaps_map_eq f)).mp
    (isWeakEquivalence_equivariantMaps_map f (𝟙 Y) hf (MorphismProperty.id_mem _ _)))

/-- The components of the equivariant spaces of maps, on the homotopy category. -/
abbrev hoEquivariantComponents :
    (GSpectrum.borelWeakEquivalences ℤˣ).Localization ⥤ (Type)ᵒᵖ :=
  lift (equivariantComponents Y) (isInvertedBy_equivariantComponents Y)

/-- The equivariant map from the singular complex of a naive spectrum to its Ω-spectrum. -/
def stabilisedUnit : (GSpectrum.singularAction ℤˣ).obj Y ⟶ (stabilisedAction ℤˣ).obj Y where
  hom := simplicialStabilisationUnit.app Y.toSequentialSpectrum
  comm g := simplicialStabilisationUnit.naturality (Y.actMap g)

/-- The class of the identity of a naive spectrum. -/
def identityClass : SSet.π₀ (equivariantMaps Y Y) :=
  SSet.π₀.mk ((equivariantSpace.map (stabilisedUnit Y) (𝟙 _)).app _ (identityVertex _))

/-- Every component is the pullback of the identity along exactly one class. -/
theorem bijective_pull_identityClass :
    Function.Bijective fun φ : GSpectrum.BorelHomotopyClasses X Y =>
      pull (hoEquivariantComponents Y) φ (identityClass Y) := by
  have hF := coherentMapsSpace.kanComplex_simplicialStabilisation Y.toSequentialSpectrum
  have hu : ∀ K, (equivariantSpace.homEquiv K _ _).symm
      (SSet.const (identityVertex ((stabilisedAction ℤˣ).obj Y))) = familyAction.unit _ _ :=
    fun K => (Equiv.symm_apply_eq _).2 (homEquiv_unit K).symm
  let R := GSpectrum.realisationAction ℤˣ
  let W := GSpectrum.borelWeakEquivalences ℤˣ
  have hK : ∀ K : SSet.{0}, IsWeakEquivalence (toUnit K) → K _⦋0⦌ →
      W (R.map (familyAction.unit ((universalAction ℤˣ).obj K) ((stabilisedAction ℤˣ).obj Y))) :=
    fun K h p => weakEquivalences_realisation_unit hF (isWeakEquivalence_toUnit_universalAction h)
      (p, universalSpaceUnit _)
  have hj : W (R.map (stabilisedUnit Y ≫
      familyAction.unit ((universalAction ℤˣ).obj Δ[0]) ((stabilisedAction ℤˣ).obj Y))) := by
    have h : W (R.map (stabilisedUnit Y)) := weakEquivalences_spectrumRealisation_map_unit _
      fun m => TopCat.kanComplex_toSSet_obj (TopCat.of (Y.space m))
    rw [R.map_comp]
    exact MorphismProperty.comp_mem _ _ _ h
      (hK Δ[0] isWeakEquivalence_toUnit_point (SSet.stdSimplex.obj₀Equiv.symm 0))
  exact bijective_pull_of_represents (equivariantFunctor ((stabilisedAction ℤˣ).obj Y))
    (fun K => familyAction _ ((universalAction ℤˣ).obj K))
    (fun K E => equivariantSpace.homEquiv K E _)
    (fun K E E' f g => equivariantSpace.homEquiv_comp K f g) (identityVertex _)
    (GSpectrum.realisationActionAdjunction ℤˣ) (GSpectrum.borelWeakEquivalences_counit ℤˣ) _
    (fun E => isIso_components_map _ _ (isWeakEquivalence_equivariantSpace_map hF _
      (coherentMapsSpace.isWeakEquivalence_restriction _
        (fun n => Realization.isWeakEquivalence_sSetTopAdj_unit (E.V.X n)) hF)))
    ((congrArg (fun u => W (R.map u)) (hu Δ[1])).mpr
      (hK Δ[1] isWeakEquivalence_toUnit_interval (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (stabilisedUnit Y) ((congrArg (fun u => W (R.map (stabilisedUnit Y ≫ u))) (hu Δ[0])).mpr hj) X

/-- **Equivariant classes of maps are the components of the equivariant space of maps.** -/
def equivariantClassesEquiv :
    GSpectrum.BorelHomotopyClasses X Y ≃ SSet.π₀ (equivariantMaps X Y) :=
  Equiv.ofBijective _ (bijective_pull_identityClass X Y)

variable {X Y} {X' Y' : GSpectrum.{0} ℤˣ}

/-- Pulling back along a map of spectra is restriction. -/
theorem pull_toBorelHomotopyCategory_map (f : X' ⟶ X) (c : SSet.π₀ (equivariantMaps X Y)) :
    pull (hoEquivariantComponents Y) ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) c =
      SSet.mapπ₀ (equivariantMaps.map f (𝟙 Y)) c :=
  (pull_lift_map (equivariantComponents Y) (isInvertedBy_equivariantComponents Y) f c).trans
    (congrArg (fun k => SSet.mapπ₀ k c) (equivariantMaps_map_eq f).symm)

/-- The identity is natural. -/
theorem mapπ₀_identityClass (h : Y ⟶ Y') :
    SSet.mapπ₀ (equivariantMaps.map h (𝟙 Y')) (identityClass Y') =
      SSet.mapπ₀ (equivariantMaps.map (𝟙 Y) h) (identityClass Y) := by
  let S := GSpectrum.singularAction ℤˣ
  let T := stabilisedAction ℤˣ
  have e : ∀ {E E' E'' : Action SSet.Spectrum.{0} ℤˣ} {F F' F'' : Action SSet.Spectrum.{0} ℤˣ}
      (f : E' ⟶ E) (h : F ⟶ F') (f' : E'' ⟶ E') (h' : F' ⟶ F'')
      (x : (equivariantSpace E F) _⦋0⦌), (equivariantSpace.map f' h').app _
        ((equivariantSpace.map f h).app _ x) = (equivariantSpace.map (f' ≫ f) (h ≫ h')).app _ x :=
    fun f h f' h' x => congrArg (fun k => k.app _ x) (equivariantSpace.map_comp f h f' h').symm
  refine congrArg SSet.π₀.mk ((e (stabilisedUnit Y') (𝟙 _) (S.map h) (T.map (𝟙 Y')) _).trans
    (Eq.trans ?_ (e (stabilisedUnit Y) (𝟙 _) (S.map (𝟙 Y)) (T.map h) _).symm))
  have hn : S.map h ≫ stabilisedUnit Y' = stabilisedUnit Y ≫ T.map h :=
    Action.hom_ext _ _ (simplicialStabilisationUnit.naturality h.hom)
  rw [S.map_id, T.map_id, Category.id_comp, Category.id_comp, hn]
  refine (congrArg (fun k => (equivariantSpace.map (stabilisedUnit Y ≫ T.map h) k).app _
    (identityVertex (T.obj Y'))) (Category.comp_id (𝟙 (T.obj Y'))).symm).trans
      ((e (T.map h) (𝟙 _) (stabilisedUnit Y) (𝟙 _) _).symm.trans
        ((congrArg _ (map_identityVertex (T.map h))).trans ((e _ _ _ _ _).trans ?_)))
  rw [Category.comp_id, Category.comp_id, Category.id_comp]

/-- **The bijection is natural** in the source and in the target. -/
theorem equivariantClassesEquiv_map (f : X' ⟶ X) (h : Y ⟶ Y')
    (φ : GSpectrum.BorelHomotopyClasses X Y) :
    equivariantClassesEquiv X' Y' ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f ≫ φ ≫
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map h) =
        SSet.mapπ₀ (equivariantMaps.map f h) (equivariantClassesEquiv X Y φ) := by
  let β : ∀ Z : GSpectrum.{0} ℤˣ, SSet.π₀ (equivariantMaps Z Y) → SSet.π₀ (equivariantMaps Z Y') :=
    fun Z => SSet.mapπ₀ (equivariantMaps.map (𝟙 Z) h)
  have e : ∀ {Z Z' Z'' V V' V'' : GSpectrum.{0} ℤˣ} (f : Z' ⟶ Z) (h : V ⟶ V') (f' : Z'' ⟶ Z')
      (h' : V' ⟶ V'') (c : SSet.π₀ (equivariantMaps Z V)), SSet.mapπ₀ (equivariantMaps.map f' h')
        (SSet.mapπ₀ (equivariantMaps.map f h) c) =
          SSet.mapπ₀ (equivariantMaps.map (f' ≫ f) (h ≫ h')) c := fun f h f' h' c =>
    (SSet.mapπ₀_comp_apply _ _ c).symm.trans
      (congrArg (fun k => SSet.mapπ₀ k c) (equivariantMaps.map_comp f h f' h').symm)
  have hβ : pull (hoEquivariantComponents Y') φ (β Y (identityClass Y)) =
      β X (pull (hoEquivariantComponents Y) φ (identityClass Y)) :=
    (apply_pull_of_natural (Φ := hoEquivariantComponents Y) (Ψ := hoEquivariantComponents Y') β
      (fun Z Z' k x => (congrArg (β Z) (pull_toBorelHomotopyCategory_map k x)).trans
        ((e k (𝟙 Y) (𝟙 Z) h x).trans (Eq.trans (by
          rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id])
            ((e (𝟙 Z') h k (𝟙 Y') x).symm.trans
              (pull_toBorelHomotopyCategory_map k (β Z' x)).symm)))) φ (identityClass Y)).symm
  refine Eq.symm (Eq.trans (b := SSet.mapπ₀ (equivariantMaps.map f (𝟙 Y')) (β X
    (pull (hoEquivariantComponents Y) φ (identityClass Y)))) ?_ ?_)
  · refine (congrArg (fun k => SSet.mapπ₀ k _) ?_).trans (e (𝟙 X) h f (𝟙 Y') _).symm
    rw [Category.comp_id, Category.comp_id]
  · refine (pull_toBorelHomotopyCategory_map f _).symm.trans ?_
    refine Eq.trans (congrArg (pull (hoEquivariantComponents Y') _) (hβ.symm.trans ?_))
      (pull_comp (hoEquivariantComponents Y') _ _ _).symm
    refine Eq.trans (congrArg (pull (hoEquivariantComponents Y') φ) ?_)
      (pull_comp (hoEquivariantComponents Y') _ _ _).symm
    exact (mapπ₀_identityClass h).symm.trans (pull_toBorelHomotopyCategory_map h _).symm

end FurtherNotions.TheorySpaces
