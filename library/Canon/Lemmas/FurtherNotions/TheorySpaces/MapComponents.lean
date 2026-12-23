import Canon.CobordismProgram.SpectrumMaps
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory

/-!
# The component of a map of spectra

A map of spectra is a point of the space of maps. Two maps are in the same component exactly when
they are equal in the stable homotopy category, and maps of the sources and of the targets act on
these components by composition.

## Main definitions

* `FurtherNotions.TheorySpaces.componentOf f`: the component of the map `f`.
-/

open CategoryTheory Opposite CobordismProgram
open SequentialSpectrum (toHomotopyCategory)
open coherentMapsSpace (homotopyMap homotopyMap_ofHom homotopyMap_map homotopyMap_restriction
  bijective_homotopyMap realisationHo fromStabilised)

noncomputable section

namespace FurtherNotions.TheorySpaces

variable {X X' Y Y' : SequentialSpectrum.{0}}

/-- The component of a map of spectra in the space of maps. -/
def componentOf (f : X ⟶ Y) : SSet.π₀ (spectrumMaps X Y) :=
  SSet.π₀.mk (coherentMapsSpace.ofHom (singularSpectrum.map f ≫ simplicialStabilisationUnit.app Y))

attribute [local instance] coherentMapsSpace.isIso_realisationHo_unit

/-- The map in the stable homotopy category of the component of a map. -/
theorem homotopyMap_componentOf (f : X ⟶ Y) :
    homotopyMap (componentOf f) = toHomotopyCategory.map (realisationCounit.app X ≫ f) := by
  have e : realisationHo.map (simplicialStabilisationUnit.app Y) ≫ fromStabilised Y =
      toHomotopyCategory.map (realisationCounit.app Y) :=
    IsIso.hom_inv_id_assoc _ _
  refine (homotopyMap_ofHom _).trans ((congrArg (· ≫ fromStabilised Y)
    (realisationHo.map_comp (singularSpectrum.map f) (simplicialStabilisationUnit.app Y))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ?_)))
  exact (toHomotopyCategory.map_comp _ _).symm.trans
    (congrArg toHomotopyCategory.map (realisationCounit.naturality f))

/-- **Two maps are in the same component exactly when they are equal in the stable homotopy
category.** -/
theorem componentOf_eq_iff (f g : X ⟶ Y) :
    componentOf f = componentOf g ↔ toHomotopyCategory.map f = toHomotopyCategory.map g := by
  have : IsIso (toHomotopyCategory.map (realisationCounit.app X)) :=
    Localization.inverts toHomotopyCategory SequentialSpectrum.weakEquivalences _
      (weakEquivalences_realisationCounit X)
  refine (bijective_homotopyMap (singularSpectrum.obj X) Y).1.eq_iff.symm.trans
    ((Eq.congr (homotopyMap_componentOf f) (homotopyMap_componentOf g)).trans ?_)
  rw [Functor.map_comp, Functor.map_comp, cancel_epi]

/-- A map of the sources acts on components by composition. -/
theorem mapπ₀_source_componentOf (g : X' ⟶ X) (f : X ⟶ Y) :
    SSet.mapπ₀ ((spectrumMapsFunctor.map g.op).app Y) (componentOf f) = componentOf (g ≫ f) := by
  refine (bijective_homotopyMap (singularSpectrum.obj X') Y).1 ?_
  refine (homotopyMap_restriction (singularSpectrum.map g) (componentOf f)).trans ?_
  refine (congrArg (_ ≫ ·) (homotopyMap_componentOf f)).trans
    (Eq.trans ?_ (homotopyMap_componentOf _).symm)
  refine (toHomotopyCategory.map_comp _ _).symm.trans (congrArg toHomotopyCategory.map ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (realisationCounit.naturality g)).trans
    (Category.assoc _ _ _))

/-- A map of the targets acts on components by composition. -/
theorem mapπ₀_target_componentOf (f : X ⟶ Y) (k : Y ⟶ Y') :
    SSet.mapπ₀ ((spectrumMapsFunctor.obj (op X)).map k) (componentOf f) = componentOf (f ≫ k) := by
  refine (bijective_homotopyMap (singularSpectrum.obj X) Y').1 ?_
  refine (homotopyMap_map (E := singularSpectrum.obj X) k (componentOf f)).trans ?_
  refine (congrArg (· ≫ _) (homotopyMap_componentOf f)).trans
    (Eq.trans ?_ (homotopyMap_componentOf _).symm)
  exact (toHomotopyCategory.map_comp _ _).symm.trans
    (congrArg toHomotopyCategory.map (Category.assoc _ _ _))

end FurtherNotions.TheorySpaces
