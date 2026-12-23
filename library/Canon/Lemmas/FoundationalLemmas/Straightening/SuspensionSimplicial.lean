import Canon.Lemmas.FoundationalLemmas.Straightening.SuspensionSphere
import Canon.Lemmas.CobordismProgram.Realization.Homotopy

/-!
# Suspension spectra of simplicial sets, on homotopy categories

The suspension prespectrum of the realization carries weak equivalences of simplicial sets to
isomorphisms of `ho S`. So it gives a functor from the homotopy category of spaces to the homotopy
category of spectra, with the sphere spectrum as its value at the point.

## Main results

* `spacesSuspensionFunctor`: the functor `ho sSet ⥤ ho S`.
* `spacesSuspensionPointIso`: its value at `Δ[0]` is the sphere spectrum.
-/

universe u

open CategoryTheory Simplicial
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.Straightening

/-- The weak equivalences of simplicial sets, as a morphism property. -/
def spaceWeakEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ f => HigherCat.IsWeakEquivalence f

/-- `K ↦ Σ^∞ |K|`, followed by `S ⥤ ho S`. -/
def simplicialSuspension : SSet.{u} ⥤ SequentialSpectrum.HomotopyCategory.{u} :=
  SSet.toTop ⋙ Prespectrum.suspensionSpectrumFunctor ⋙ toSequentialSpectrum ⋙
    SequentialSpectrum.toHomotopyCategory

/-- Weak equivalences of simplicial sets go to isomorphisms of `ho S`. -/
theorem spaceWeakEquivalences_isInvertedBy :
    spaceWeakEquivalences.{u}.IsInvertedBy simplicialSuspension.{u} := by
  intro X Y f hf
  obtain ⟨g, hg, hg'⟩ := CobordismProgram.Realization.isHomotopyEquiv_toTop_map hf
  exact isIso_toHomotopyCategory_suspensionSpectrumFunctor_map
    ⟨(SSet.toTop.map f).hom, g, hg, hg'⟩

/-- The suspension spectrum functor from the homotopy category of spaces to `ho S`. -/
def spacesSuspensionFunctor :
    spaceWeakEquivalences.{u}.Localization ⥤ SequentialSpectrum.HomotopyCategory.{u} :=
  Localization.Construction.lift simplicialSuspension spaceWeakEquivalences_isInvertedBy

/-- On a simplicial set it is `Σ^∞` of the realization. -/
theorem spacesSuspensionFunctor_fac :
    spaceWeakEquivalences.{u}.Q ⋙ spacesSuspensionFunctor = simplicialSuspension :=
  Localization.Construction.fac _ _

/-- The realization of `Δ[0]` is the one-point space. -/
def toTopPointIso : SSet.toTop.obj (Δ[0] : SSet.{u}) ≅ TopCat.of PUnit.{u + 1} :=
  (SSet.toTopSimplex.app ⦋0⦌) ≪≫ TopCat.isoOfHomeo
    (Homeomorph.homeomorphOfUnique _ _)

/-- Its value at the point is the sphere spectrum. -/
def spacesSuspensionPointIso :
    spacesSuspensionFunctor.obj (spaceWeakEquivalences.{u}.Q.obj Δ[0]) ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{u} :=
  (eqToIso (Functor.congr_obj spacesSuspensionFunctor_fac Δ[0])) ≪≫
    (Prespectrum.suspensionSpectrumFunctor ⋙ toSequentialSpectrum ⋙
      SequentialSpectrum.toHomotopyCategory).mapIso toTopPointIso ≪≫
    SequentialSpectrum.toHomotopyCategory.mapIso suspensionSpectrumPointIso

end FoundationalLemmas.Straightening
