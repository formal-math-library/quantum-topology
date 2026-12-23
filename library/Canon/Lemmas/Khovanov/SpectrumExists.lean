/-
Existence of the Khovanov functors to the Burnside category and of the Khovanov spectra.
-/
import Canon.Khovanov.Spectrum
import Canon.Khovanov.SpectrumLeft
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.SpectrumTurnOver

/-!
# Existence of Khovanov spectra

Every oriented diagram has a Khovanov functor to the Burnside category for every set of quantum
gradings, and this functor has spatial refinements, so the diagram has Khovanov spectra.  The
spectra made with the ladybug matching of the left pair are the spectra of the diagram turned
over, so they exist as well.

## Main results

* `KhovanovB.exists_isBurnsideFunctor`: Khovanov functors exist.
* `KhovanovB.exists_isSpectrum`, `KhovanovB.exists_isSpectrumLeft`: Khovanov spectra exist, for
  both ladybug matchings.
-/

open CategoryTheory Diagram

namespace KhovanovB

/-- **Khovanov functors exist.**  Every oriented diagram has a Khovanov functor to the Burnside
category for every set of quantum gradings. -/
theorem exists_isBurnsideFunctor (D : PD) (o : D.Orientation) (J : Set ℤ) :
    ∃ F, IsBurnsideFunctor D o J F := by
  obtain ⟨F, e, he, hf⟩ := exists_cubeFunctor_of_isPlanar D.isPlanar
    (fun s l => (EnhancedState.mk s l).qDegree +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J)
    (fun s c l l' _ hl h0 => by
      have hq := (incidence_ne_zero D.isPlanar h0).2
      rw [hq]
      exact hl)
  exact ⟨F, e, he, hf⟩

/-- **Khovanov spectra exist.**  Every oriented diagram has a Khovanov spectrum for every set of
quantum gradings: the realisation of a spatial refinement of a Khovanov functor, desuspended by
the number of negative crossings. -/
theorem exists_isSpectrum (D : PD) (o : D.Orientation) (J : Set ℤ) :
    ∃ X, IsSpectrum D o J X := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctor D o J
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F
    D.numCrossings le_rfl
  exact ⟨_, F, hF, D.numCrossings, R, rfl⟩

/-- **Khovanov spectra made with the left pair exist**: they are the Khovanov spectra of the
diagram turned over. -/
theorem exists_isSpectrumLeft (D : PD) (o : D.Orientation) (J : Set ℤ) :
    ∃ X, IsSpectrumLeft D o J X :=
  (exists_isSpectrum D.turnOver o.turnOver J).imp fun X h =>
    (isSpectrumLeft_iff_turnOver D o J X).2 h

end KhovanovB
