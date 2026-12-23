/-
Any two Khovanov spectra of a diagram in a quantum grading are stably homotopy equivalent.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Burnside.RealizationIndependent
import Canon.Lemmas.Khovanov.BurnsideUnique

/-!
# Independence of the Khovanov spectrum from the choices

The Khovanov spectrum of an oriented link diagram for a set of quantum gradings is built from a
Khovanov functor to the Burnside category, a dimension and a spatial refinement. Two Khovanov
functors are isomorphic, and the realisation of a functor on the cube does not depend, up to
stable homotopy equivalence, on the functor in its isomorphism class, on the dimension or on
the little boxes. So any two Khovanov spectra of the diagram are stably homotopy equivalent.

## Main results

* `KhovanovB.IsSpectrum.stablyEquivalent`: two Khovanov spectra of an oriented diagram for the
  same set of quantum gradings are stably homotopy equivalent.
-/

open CategoryTheory

namespace KhovanovB

/-- **The Khovanov spectrum does not depend on the choices.** Two Khovanov spectra of an
oriented link diagram for the same set of quantum gradings are stably homotopy equivalent,
whatever Khovanov functors, dimensions and little boxes they are made with. -/
theorem IsSpectrum.stablyEquivalent {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ}
    {X X' : Topology.FormalSuspension.{0}} (h : IsSpectrum D o J X) (h' : IsSpectrum D o J X') :
    X.StablyEquivalent X' := by
  obtain ⟨F, hF, k, R, rfl⟩ := h
  obtain ⟨F', hF', k', R', rfl⟩ := h'
  obtain ⟨Ψ⟩ := nonempty_laxIso_of_isBurnsideFunctor hF hF'
  exact (Burnside.SpatialRefinement.realization_stablyEquivalent_of_laxIso Ψ R R').suspend _

end KhovanovB
