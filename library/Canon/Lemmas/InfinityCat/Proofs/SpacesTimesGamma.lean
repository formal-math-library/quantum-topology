/-
Spaces with their products as a symmetric monoidal complete Segal space.
-/
import Canon.Lemmas.HigherCat.ClassifyingGammaComplete
import Canon.Lemmas.HigherCat.Proofs.RowColimits
import Canon.Lemmas.InfinityCat.Proofs.SpacesTimesColimits
import Canon.Lemmas.SSet.NerveSmall

/-!
# Spaces with their products as a symmetric monoidal complete Segal space

The symmetric monoidal infinity-category of spaces with their products gives a symmetric monoidal
complete Segal space, which it presents by rows and which is compatible with small colimits.

## Main definitions and results

* `InfinityCat.SpacesTimes.gamma`
* `InfinityCat.SpacesTimes.isSymmetricMonoidalComplete_gamma`
* `InfinityCat.SpacesTimes.isRowPresentation_gamma`
* `InfinityCat.SpacesTimes.isCompatibleWithColimitsGamma_gamma`
-/

universe u

open CategoryTheory HigherCat

noncomputable section

namespace InfinityCat.SpacesTimes

/-- Spaces with their products, as a functor from Segal's category to complete Segal spaces. -/
abbrev gamma : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + 0) :=
  gammaClassifyingDiagram proj.{u}

/-- **Spaces with their products are a symmetric monoidal complete Segal space.** -/
theorem isSymmetricMonoidalComplete_gamma : IsSymmetricMonoidalComplete gamma.{u} :=
  isSymmetricMonoidalComplete_gammaClassifyingDiagram isSymmetricMonoidal_proj

theorem isRowPresentation_gamma : IsRowPresentation (constRows 0 proj.{u}) gamma :=
  isRowPresentation_gammaClassifyingDiagram isSymmetricMonoidal_proj

/-- Spaces with their products are compatible with small colimits. -/
theorem isCompatibleWithColimitsGamma_gamma {K : SSet.{u + 1}} (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsGamma K gamma.{u} :=
  (isCompatibleWithColimitsGamma_iff_of_constRows isRowPresentation_gamma.{u} K).2
    (isCompatibleWithColimitsOfShape_proj.{u} hK)

/-- They are compatible with geometric realizations. -/
theorem isCompatibleWithColimitsGamma_nerve_deltaCat :
    IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u + 1} 1)ᵒᵖ) gamma.{u} :=
  have : Small.{u} (DeltaN.{u + 1} 1) := small_ulift _
  isCompatibleWithColimitsGamma_gamma.{u}
    (SSet.small_nerve_obj_of_locallySmall.{u} (DeltaN.{u + 1} 1)ᵒᵖ)

end InfinityCat.SpacesTimes
