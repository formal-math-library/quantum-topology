import Canon.InfinityFoundations.Spectra
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# Sphere spectra are unique up to isomorphism

A sphere spectrum carries a universal arrow from the point to `Ω^∞`. Two universal arrows out of
one vertex differ by an isomorphism, so two sphere spectra are isomorphic in the homotopy category
of spectra.

## Main results

* `FoundationalLemmas.SigmaInfinity.vertexIso_of_isUniversalArrow`
* `FoundationalLemmas.SigmaInfinity.vertexIso_spectra_of_isUniversalArrow`
-/

universe w u

open CategoryTheory Simplicial SSet Opposite

namespace FoundationalLemmas.SigmaInfinity

/-- The targets of two universal arrows out of one vertex are isomorphic. -/
theorem vertexIso_of_isUniversalArrow {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {c : C _⦋0⦌} {d d' : D _⦋0⦌} {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')}
    (he : InfinityCat.IsUniversalArrow G e) (he' : InfinityCat.IsUniversalArrow G e') :
    VertexIso D d d' := by
  obtain ⟨γ, hγ, -⟩ := he.exists_iso he'
  exact ⟨@asIso _ _ _ _ _ hγ⟩

/-- Two spectra with universal arrows from one space to their `Ω^∞` are isomorphic. -/
theorem vertexIso_spectra_of_isUniversalArrow {c : infinityCategoryOfSpaces.{w} _⦋0⦌}
    {E E' : InfinityFoundations.spectra.{w} _⦋0⦌}
    {e : Edge c (InfinityFoundations.omegaInfinity.app _ E)}
    {e' : Edge c (InfinityFoundations.omegaInfinity.app _ E')}
    (he : InfinityCat.IsUniversalArrow InfinityFoundations.omegaInfinity.{w} e)
    (he' : InfinityCat.IsUniversalArrow InfinityFoundations.omegaInfinity.{w} e') :
    VertexIso InfinityFoundations.spectra.{w} E E' := by
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have : Quasicategory InfinityFoundations.spectra.{w} := InfinityFoundations.quasicategory_spectra
  exact vertexIso_of_isUniversalArrow he he'

end FoundationalLemmas.SigmaInfinity
