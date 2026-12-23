import Canon.Lemmas.FurtherNotions.TheorySpaces.MapComponents

/-!
# The component of a class of maps of spectra

The components of the space of maps from `X` to `Y` are the maps from `X` to `Y` in the stable
homotopy category.

## Main definitions

* `FurtherNotions.TheorySpaces.componentOfClass u`: the component of the class `u`.

## Main results

* `FurtherNotions.TheorySpaces.bijective_componentOfClass`: every component is that of one class.
-/

open CategoryTheory Opposite CobordismProgram
open SequentialSpectrum (toHomotopyCategory HomotopyClasses)
open coherentMapsSpace (homotopyMap homotopyMap_map homotopyMap_restriction bijective_homotopyMap
  act act_comp act_homotopyMap act_map isInvertedBy_componentsFrom universalComponent)

noncomputable section

namespace FurtherNotions.TheorySpaces

variable {X X' Y Y' : SequentialSpectrum.{0}}

/-- Composition with a weak equivalence of spectra is bijective on the components of the spaces of
maps. -/
theorem isInvertedBy_spectrumMaps (X : SequentialSpectrum.{0}) :
    SequentialSpectrum.weakEquivalences.IsInvertedBy
      (spectrumMapsFunctor.obj (op X) ⋙ SSet.π₀Functor) :=
  isInvertedBy_componentsFrom (singularSpectrum.obj X)

/-- The component of a class of maps of spectra: the class acts on the components of the maps out of
`X`, and takes that of the identity to it. -/
def componentOfClass (u : HomotopyClasses X Y) : SSet.π₀ (spectrumMaps X Y) :=
  (Localization.Construction.lift _ (isInvertedBy_spectrumMaps X)).map u (componentOf (𝟙 X))

/-- The map in the stable homotopy category of the image of a component under a class of maps. -/
theorem homotopyMap_act {E : SSet.Spectrum.{0}} (φ : HomotopyClasses Y Y')
    (c : coherentMapsSpace.Components E Y) : homotopyMap (act φ c) = homotopyMap c ≫ φ := by
  obtain ⟨d, hd⟩ := (bijective_homotopyMap E Y').2 (homotopyMap c ≫ φ)
  rw [← hd, ← act_homotopyMap d, hd, act_comp, act_homotopyMap]

/-- The map in the stable homotopy category of the component of a class is the class. -/
theorem homotopyMap_componentOfClass (u : HomotopyClasses X Y) :
    homotopyMap (componentOfClass u) = toHomotopyCategory.map (realisationCounit.app X) ≫ u :=
  (homotopyMap_act u (componentOf (𝟙 X))).trans (congrArg (· ≫ u)
    ((homotopyMap_componentOf (𝟙 X)).trans
      (congrArg toHomotopyCategory.map (Category.comp_id (realisationCounit.app X)))))

/-- A component is that of a class exactly when it gives the class. -/
theorem componentOfClass_eq_iff (u : HomotopyClasses X Y) (θ : SSet.π₀ (spectrumMaps X Y)) :
    componentOfClass u = θ ↔
      toHomotopyCategory.map (realisationCounit.app X) ≫ u = homotopyMap θ :=
  (bijective_homotopyMap (singularSpectrum.obj X) Y).1.eq_iff.symm.trans
    (Eq.congr_left (homotopyMap_componentOfClass u))

/-- **The components of the space of maps are the classes of maps.** -/
theorem bijective_componentOfClass : Function.Bijective (componentOfClass (X := X) (Y := Y)) := by
  have : IsIso (toHomotopyCategory.map (realisationCounit.app X)) :=
    Localization.inverts toHomotopyCategory SequentialSpectrum.weakEquivalences _
      (weakEquivalences_realisationCounit X)
  refine ⟨fun u v h => ?_, fun θ => ⟨inv (toHomotopyCategory.map (realisationCounit.app X)) ≫
    homotopyMap θ, (componentOfClass_eq_iff _ θ).2 (IsIso.hom_inv_id_assoc _ _)⟩⟩
  exact (cancel_epi (toHomotopyCategory.map (realisationCounit.app X))).1
    (((componentOfClass_eq_iff u _).1 h).trans (homotopyMap_componentOfClass v))

/-- The component of the class of a map of spectra is that of the map. -/
theorem componentOfClass_map (f : X ⟶ Y) :
    componentOfClass (toHomotopyCategory.map f) = componentOf f :=
  (componentOfClass_eq_iff _ _).2
    ((toHomotopyCategory.map_comp _ _).symm.trans (homotopyMap_componentOf f).symm)

/-- Maps of the targets act on the components of classes by composition. -/
theorem componentOfClass_comp_map (u : HomotopyClasses X Y) (k : Y ⟶ Y') :
    componentOfClass (u ≫ toHomotopyCategory.map k) =
      SSet.mapπ₀ ((spectrumMapsFunctor.obj (op X)).map k) (componentOfClass u) :=
  (act_comp u (toHomotopyCategory.map k) (componentOf (𝟙 X))).trans
    (act_map k (componentOfClass u))

/-- Maps of the sources act on the components of classes by composition. -/
theorem componentOfClass_map_comp (g : X' ⟶ X) (u : HomotopyClasses X Y) :
    componentOfClass (toHomotopyCategory.map g ≫ u) =
      SSet.mapπ₀ ((spectrumMapsFunctor.map g.op).app Y) (componentOfClass u) := by
  refine (componentOfClass_eq_iff _ _).2
    (Eq.trans ?_ (homotopyMap_restriction (singularSpectrum.map g) (componentOfClass u)).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (homotopyMap_componentOfClass u).symm)
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ u) ?_
  exact (toHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toHomotopyCategory.map (realisationCounit.naturality g)).symm.trans
      (toHomotopyCategory.map_comp _ _))

end FurtherNotions.TheorySpaces
