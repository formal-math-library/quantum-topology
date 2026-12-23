import Canon.AlgebraicTopology.StableHomotopy.HomotopyOrbits

/-!
# Pre-homotopy fixed points as a functor

An equivariant map acts on pre-homotopy-fixed-point spectra by composition; for the trivial action
the constant maps give a natural map `X → X^{h'G}`.

## Main definitions

* `FoundationalLemmas.FixedPoints.fixedPointsFunctor`: `Y ↦ Y^{h'G}`.
* `FoundationalLemmas.FixedPoints.constFixed`: the constant maps.
-/

universe u

open CategoryTheory SequentialSpectrum

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The map of pre-homotopy-fixed-point spectra of an equivariant map, by composition. -/
def fixedPointsMap {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    X.preHomotopyFixedPoints ⟶ Y.preHomotopyFixedPoints where
  app n := ⟨fun a => ⟨(Hom.app f.hom n).comp a.1, fun g e =>
      (congrArg (Hom.app f.hom n) (a.2 g e)).trans (f.hom_act n g _)⟩,
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _⟩
  app_base n := Subtype.ext (ContinuousMap.ext fun _ => f.hom.app_base n)
  app_structMap n t a := Subtype.ext (ContinuousMap.ext fun e => f.hom.app_structMap n t (a.1 e))

variable (G) in
/-- The functor `Y ↦ Y^{h'G}` from naive `G`-spectra to spectra. -/
def fixedPointsFunctor : GSpectrum.{u} G ⥤ SequentialSpectrum.{u} where
  obj X := X.preHomotopyFixedPoints
  map f := fixedPointsMap f

variable (G) in
/-- The constant maps `X → (X)^{h'G}` of a spectrum with the trivial action. -/
def constFixed : 𝟭 SequentialSpectrum.{u} ⟶ GSpectrum.trivial G ⋙ fixedPointsFunctor G where
  app _ :=
    { app := fun _ => ⟨fun x => ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩,
        ContinuousMap.continuous_const'.subtype_mk _⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end FoundationalLemmas.FixedPoints
