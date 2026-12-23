import Canon.AlgebraicTopology.StableHomotopy.TrivialAction
import Canon.Lemmas.FoundationalLemmas.FixedPoints.MapSpectrum

/-!
# Homotopy fixed points are right adjoint to the trivial action

For a locally compact Hausdorff topological group `G`, let `L` be a replacement functor on naive
`G`-spectra: a natural Borel weak equivalence `Y → L Y` onto spectra between which `(-)^{h'G}`
takes Borel weak equivalences to weak equivalences (as it does between Ω-spectra). Then
`Y ↦ (L Y)^{h'G}` descends to `ho Sh_G ⥤ ho S`, and it is right adjoint to
`Action.trivialHomotopyFunctor G`.

The unit is given by constant maps `EG → X`. The counit is the zigzag
`(L Y)^{h'G} → Map(EG, L Y) ← L Y ← Y`.

See more: Freed–Hopkins, §6.2.1.

## Main definitions

* `FoundationalLemmas.FixedPoints.Replacement G`: the replacement functors.
* `FoundationalLemmas.FixedPoints.Replacement.homotopyFixedPoints`: `ho Sh_G ⥤ ho S`.
* `FoundationalLemmas.FixedPoints.Replacement.trivialAdjunction`: the adjunction.
-/

universe u

open CategoryTheory SequentialSpectrum

noncomputable section

namespace FoundationalLemmas.FixedPoints

/-- A square with an inverted edge. -/
private theorem comp_inv_natural {C : Type*} [Category C] {A A' B B' D D' : C} {a : A ⟶ A'}
    {b : A' ⟶ B'} {c : A ⟶ B} {m : B ⟶ B'} (i : D ≅ B) (i' : D' ≅ B') {d : D ⟶ D'}
    (h₁ : a ≫ b = c ≫ m) (h₂ : d ≫ i'.hom = i.hom ≫ m) :
    a ≫ b ≫ i'.inv = (c ≫ i.inv) ≫ d := by
  rw [← Category.assoc, h₁, Iso.comp_inv_eq, Category.assoc, Category.assoc, h₂,
    i.inv_hom_id_assoc]

/-- A triangle with an inverted edge. -/
private theorem comp_inv_eq_id {C : Type*} [Category C] {A B : C} {a : A ⟶ B} (i : A ≅ B)
    (h : a = i.hom) : a ≫ i.inv = 𝟙 A := by
  rw [h, i.hom_inv_id]

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A replacement functor for the derived fixed points: a natural Borel weak equivalence `Y → L Y`
such that `(-)^{h'G}` takes Borel weak equivalences between values of `L` to weak equivalences. -/
structure Replacement where
  /-- The replacement `Y ↦ L Y`. -/
  L : GSpectrum.{u} G ⥤ GSpectrum.{u} G
  /-- The comparison `Y → L Y`. -/
  ι : 𝟭 (GSpectrum.{u} G) ⟶ L
  /-- The comparison is a Borel weak equivalence. -/
  ι_weq : ∀ Y, GSpectrum.borelWeakEquivalences G (ι.app Y)
  /-- On values of `L`, homotopy fixed points take weak equivalences to weak equivalences. -/
  fixedPoints_weq : ∀ {Y Z : GSpectrum.{u} G} (f : L.obj Y ⟶ L.obj Z),
    GSpectrum.borelWeakEquivalences G f → weakEquivalences ((fixedPointsFunctor G).map f)

namespace Replacement

variable {G} (R : Replacement G)

open GSpectrum (toBorelHomotopyCategory)

/-- The comparison `Y → L Y` is invertible in `ho Sh_G`. -/
theorem isIso_ι (Y : GSpectrum.{u} G) : IsIso ((toBorelHomotopyCategory G).map (R.ι.app Y)) :=
  MorphismProperty.Q_inverts _ _ (R.ι_weq Y)

/-- The replacement preserves the Borel weak equivalences. -/
theorem map_weq {X Y : GSpectrum.{u} G} (f : X ⟶ Y)
    (hf : GSpectrum.borelWeakEquivalences G f) :
    GSpectrum.borelWeakEquivalences G (R.L.map f) := by
  have h : GSpectrum.borelWeakEquivalences G (R.ι.app X ≫ R.L.map f) := by
    rw [← R.ι.naturality]
    exact (GSpectrum.borelWeakEquivalences G).comp_mem _ _ hf (R.ι_weq Y)
  exact (GSpectrum.borelWeakEquivalences G).of_precomp _ _ (R.ι_weq X) h

/-- The functor `Y ↦ (L Y)^{h'G}` into `ho S`. -/
abbrev fixedPointsToHo : GSpectrum.{u} G ⥤ HomotopyCategory.{u} :=
  R.L ⋙ fixedPointsFunctor G ⋙ toHomotopyCategory

/-- `Y ↦ (L Y)^{h'G}` inverts the Borel weak equivalences. -/
theorem isInvertedBy_fixedPointsToHo :
    (GSpectrum.borelWeakEquivalences.{u} G).IsInvertedBy R.fixedPointsToHo := fun _ _ f hf =>
  MorphismProperty.Q_inverts weakEquivalences _ (R.fixedPoints_weq _ (R.map_weq f hf))

/-- The homotopy fixed point functor `ho Sh_G ⥤ ho S`, induced by `Y ↦ (L Y)^{h'G}`. -/
def homotopyFixedPoints : GSpectrum.BorelHomotopyCategory.{u} G ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift R.fixedPointsToHo R.isInvertedBy_fixedPointsToHo

/-- On the class of a map the homotopy fixed point functor is the map of `(L -)^{h'G}`. -/
theorem homotopyFixedPoints_map {Y Z : GSpectrum.{u} G} (f : Y ⟶ Z) :
    R.homotopyFixedPoints.map ((toBorelHomotopyCategory G).map f) = R.fixedPointsToHo.map f :=
  rfl

/-- The natural map `X → (L X)^{h'G}` for the trivial action: constant maps, then the
replacement. -/
def unitHat : 𝟭 SequentialSpectrum.{u} ⟶
    GSpectrum.trivial G ⋙ R.L ⋙ fixedPointsFunctor G where
  app X := (constFixed G).app X ≫ (fixedPointsFunctor G).map (R.ι.app _)
  naturality X Y f := by
    change f ≫ (constFixed G).app Y ≫ _ = ((constFixed G).app X ≫ _) ≫ _
    rw [Category.assoc, ← Category.assoc f]
    erw [← Functor.map_comp, ← R.ι.naturality, Functor.map_comp]
    rfl

/-- The unit `X → (L X)^{h'G}` on `ho S`. -/
def unit : 𝟭 HomotopyCategory.{u} ⟶
    Action.trivialHomotopyFunctor G ⋙ R.homotopyFixedPoints :=
  Localization.Construction.natTransExtension
    { app := fun X => toHomotopyCategory.map (R.unitHat.app X)
      naturality := fun _ _ f =>
        (toHomotopyCategory.map_comp _ _).symm.trans
          ((congrArg toHomotopyCategory.map (R.unitHat.naturality f)).trans
            (toHomotopyCategory.map_comp _ _)) }

/-- The unit on the class of a spectrum is the class of the constant maps. -/
theorem unit_app (X : SequentialSpectrum.{u}) :
    R.unit.app (toHomotopyCategory.obj X) = toHomotopyCategory.map (R.unitHat.app X) :=
  (Localization.Construction.natTransExtension_app _ _).trans
    (Localization.Construction.NatTransExtension.app_eq _ _)

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The map `(L Y)^{h'G} → Map(EG, L Y)`, natural in `Y`. -/
abbrev inclusionHat (Y : GSpectrum.{u} G) :
    (GSpectrum.trivial G).obj ((fixedPointsFunctor G).obj (R.L.obj Y)) ⟶
      (mapSpectrum G).obj (R.L.obj Y) :=
  (fixedInclusion G).app (R.L.obj Y)

/-- The composite weak equivalence `Y → L Y → Map(EG, L Y)`, natural in `Y`. -/
def resolution : 𝟭 (GSpectrum.{u} G) ⟶ R.L ⋙ mapSpectrum G :=
  R.ι ≫ Functor.whiskerLeft R.L (const G)

/-- The resolution `Y → Map(EG, L Y)` is a Borel weak equivalence. -/
theorem resolution_weq (Y : GSpectrum.{u} G) :
    GSpectrum.borelWeakEquivalences G (R.resolution.app Y) :=
  (GSpectrum.borelWeakEquivalences G).comp_mem _ _ (R.ι_weq Y) (borelWeakEquivalences_const _)

/-- The resolution, inverted in `ho Sh_G`. -/
def resolutionIso (Y : GSpectrum.{u} G) :
    (toBorelHomotopyCategory G).obj Y ≅
      (toBorelHomotopyCategory G).obj ((mapSpectrum G).obj (R.L.obj Y)) :=
  have := MorphismProperty.Q_inverts _ _ (R.resolution_weq Y)
  asIso ((toBorelHomotopyCategory G).map (R.resolution.app Y))

/-- The counit `(L Y)^{h'G} → Y` on `ho Sh_G`. -/
def counit : R.homotopyFixedPoints ⋙ Action.trivialHomotopyFunctor G ⟶
    𝟭 (GSpectrum.BorelHomotopyCategory.{u} G) :=
  Localization.Construction.natTransExtension
    { app := fun Y => (toBorelHomotopyCategory G).map (R.inclusionHat Y) ≫ (R.resolutionIso Y).inv
      naturality := fun X Y f => comp_inv_natural (R.resolutionIso X) (R.resolutionIso Y)
        (((toBorelHomotopyCategory G).map_comp _ _).symm.trans ((congrArg
          (toBorelHomotopyCategory G).map
          ((fixedInclusion G).naturality (R.L.map f))).trans
            ((toBorelHomotopyCategory G).map_comp _ _)))
        (((toBorelHomotopyCategory G).map_comp _ _).symm.trans ((congrArg
          (toBorelHomotopyCategory G).map
          (R.resolution.naturality f)).trans ((toBorelHomotopyCategory G).map_comp _ _))) }

/-- The counit on the class of `Y` is the zigzag through `Map(EG, L Y)`. -/
theorem counit_app (Y : GSpectrum.{u} G) :
    R.counit.app ((toBorelHomotopyCategory G).obj Y) =
      (toBorelHomotopyCategory G).map (R.inclusionHat Y) ≫
        (R.resolutionIso Y).inv :=
  (Localization.Construction.natTransExtension_app _ _).trans
    (Localization.Construction.NatTransExtension.app_eq _ _)

/-- The first triangle identity, on the class of a spectrum. -/
theorem left_triangle (X : SequentialSpectrum.{u}) :
    (Action.trivialHomotopyFunctor G).map (R.unit.app (toHomotopyCategory.obj X)) ≫
        R.counit.app ((Action.trivialHomotopyFunctor G).obj (toHomotopyCategory.obj X)) =
      𝟙 ((Action.trivialHomotopyFunctor G).obj (toHomotopyCategory.obj X)) := by
  refine (congrArg₂ (· ≫ ·) (congrArg (Action.trivialHomotopyFunctor G).map (R.unit_app X))
    (R.counit_app ((GSpectrum.trivial G).obj X))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine comp_inv_eq_id (R.resolutionIso _)
    (((toBorelHomotopyCategory G).map_comp _ _).symm.trans ?_)
  exact congrArg (toBorelHomotopyCategory G).map (GSpectrum.hom_ext
    (SequentialSpectrum.hom_ext fun _ _ =>
    ContinuousMap.ext fun _ => rfl))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- The two maps `L Y → L (L Y)` agree on homotopy fixed points in `ho S`. -/
theorem map_ι_obj (Y : GSpectrum.{u} G) :
    toHomotopyCategory.map ((fixedPointsFunctor G).map (R.ι.app (R.L.obj Y))) =
      R.fixedPointsToHo.map (R.ι.app Y) := by
  have e : (toBorelHomotopyCategory G).map (R.ι.app (R.L.obj Y)) =
      (toBorelHomotopyCategory G).map (R.L.map (R.ι.app Y)) := by
    have := R.isIso_ι Y
    rw [← cancel_epi ((toBorelHomotopyCategory G).map (R.ι.app Y)),
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (toBorelHomotopyCategory G).map (R.ι.naturality (R.ι.app Y))
  have e' := congrArg R.homotopyFixedPoints.map e
  rw [R.homotopyFixedPoints_map, R.homotopyFixedPoints_map] at e'
  have hι : IsIso (toHomotopyCategory.map
      ((fixedPointsFunctor G).map (R.ι.app (R.L.obj (R.L.obj Y))))) :=
    MorphismProperty.Q_inverts _ _ (R.fixedPoints_weq _ (R.ι_weq _))
  rw [← cancel_mono (toHomotopyCategory.map
    ((fixedPointsFunctor G).map (R.ι.app (R.L.obj (R.L.obj Y)))))]
  change _ = toHomotopyCategory.map ((fixedPointsFunctor G).map (R.L.map (R.ι.app Y))) ≫ _
  simp only [← Functor.map_comp]
  erw [R.ι.naturality (R.ι.app (R.L.obj Y)), R.ι.naturality (R.L.map (R.ι.app Y))]
  simp only [Functor.map_comp]
  congr 1

/-- The second triangle identity before inverting the resolution. -/
theorem right_triangle_aux [T2Space G] (Y : GSpectrum.{u} G) :
    toHomotopyCategory.map ((R.unitHat).app ((fixedPointsFunctor G).obj (R.L.obj Y))) ≫
        R.fixedPointsToHo.map (R.inclusionHat Y) =
      R.fixedPointsToHo.map (R.resolution.app Y) := by
  let c := (const G).app (R.L.obj Y)
  let W := (fixedPointsFunctor G).obj (R.L.obj Y)
  let H := fixedPointsFunctor G
  let Q := toHomotopyCategory.{u}
  calc Q.map (R.unitHat.app W) ≫ R.fixedPointsToHo.map (R.inclusionHat Y)
      = Q.map ((constFixed G).app W ≫
          H.map (R.ι.app ((GSpectrum.trivial G).obj W) ≫ R.L.map (R.inclusionHat Y))) := by
        refine (Q.map_comp _ _).symm.trans (congrArg Q.map ((Category.assoc _ _ _).trans ?_))
        exact congrArg ((constFixed G).app W ≫ ·) (H.map_comp _ _).symm
    _ = Q.map (((constFixed G).app W ≫ H.map (R.inclusionHat Y)) ≫
          H.map (R.ι.app ((mapSpectrum G).obj (R.L.obj Y)))) := by
        refine congrArg Q.map ((congrArg (fun φ => (constFixed G).app W ≫ H.map φ)
          (R.ι.naturality (R.inclusionHat Y)).symm).trans ?_)
        exact (congrArg ((constFixed G).app W ≫ ·) (H.map_comp _ _)).trans
          (Category.assoc _ _ _).symm
    _ = Q.map (H.map c) ≫ Q.map (H.map (R.ι.app ((mapSpectrum G).obj (R.L.obj Y)))) :=
        (Q.map_comp _ _).trans (congrArg (· ≫ _) (map_const_eq (R.L.obj Y)))
    _ = Q.map (H.map (R.ι.app (R.L.obj Y))) ≫ R.fixedPointsToHo.map c := by
        refine ((Q.map_comp _ _).symm.trans ?_).trans (Q.map_comp _ _)
        exact congrArg Q.map (((H.map_comp _ _).symm.trans
          (congrArg H.map (R.ι.naturality c))).trans (H.map_comp _ _))
    _ = R.fixedPointsToHo.map (R.ι.app Y) ≫ R.fixedPointsToHo.map c :=
        congrArg (· ≫ _) (R.map_ι_obj Y)
    _ = R.fixedPointsToHo.map (R.resolution.app Y) := (R.fixedPointsToHo.map_comp _ _).symm

/-- The second triangle identity, on the class of a naive `G`-spectrum. -/
theorem right_triangle [T2Space G] (Y : GSpectrum.{u} G) :
    R.unit.app (R.homotopyFixedPoints.obj ((toBorelHomotopyCategory G).obj Y)) ≫
        R.homotopyFixedPoints.map (R.counit.app ((toBorelHomotopyCategory G).obj Y)) =
      𝟙 (R.homotopyFixedPoints.obj ((toBorelHomotopyCategory G).obj Y)) := by
  refine (congrArg₂ (· ≫ ·) (R.unit_app ((fixedPointsFunctor G).obj (R.L.obj Y)))
    ((congrArg R.homotopyFixedPoints.map (R.counit_app Y)).trans
      (R.homotopyFixedPoints.map_comp _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact comp_inv_eq_id (R.homotopyFixedPoints.mapIso (R.resolutionIso Y)) (R.right_triangle_aux Y)

/-- The homotopy fixed point functor is right adjoint to the trivial action on the homotopy
categories. -/
def trivialAdjunction [T2Space G] :
    Action.trivialHomotopyFunctor G ⊣ R.homotopyFixedPoints where
  unit := R.unit
  counit := R.counit
  left_triangle_components A := by
    obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv weakEquivalences.{u}).surjective A
    exact R.left_triangle X
  right_triangle_components A := by
    obtain ⟨Y, rfl⟩ :=
      (Localization.Construction.objEquiv (GSpectrum.borelWeakEquivalences.{u} G)).surjective A
    exact R.right_triangle Y

end Replacement

end FoundationalLemmas.FixedPoints
