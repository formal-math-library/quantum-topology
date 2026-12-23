import Canon.Lemmas.Khovanov.SpectrumIndependent
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum

/-!
# The two models of the Khovanov spectrum made with the left pair

A Khovanov spectrum of an oriented link diagram is made from a ladybug matching. With the matching
of the left pair there are two constructions: `StatementNotions.IsFlowSpectrumLeft` realises a framed
flow category, and `KhovanovB.IsSpectrumLeft` realises a spatial refinement of the Khovanov functor
to the Burnside category. Both depend on choices, so both are predicates on formal suspensions of
spaces. This file shows that both describe one stable homotopy type, and that it is the same.

## Main results

* `Published.Links.KhovanovSpectrum.stablyEquivalent_left`: every spectrum of the one kind is stably
  homotopy equivalent to every spectrum of the other kind.
* `Published.Links.KhovanovSpectrum.isSpectrumLeft`: up to stable homotopy equivalence, the spectra
  of the two kinds are the same.
-/

open KhovanovB StatementNotions Topology

namespace Published.Links.KhovanovSpectrum

variable {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {X X' : FormalSuspension.{0}}

/-- Every spectrum `KhovanovB.IsSpectrumLeft` of an oriented diagram is stably homotopy equivalent
to every spectrum `StatementNotions.IsFlowSpectrumLeft` of it for the same quantum gradings. -/
theorem stablyEquivalent_left (h : IsSpectrumLeft D o J X) (h' : IsFlowSpectrumLeft D o J X') :
    X.StablyEquivalent X' := by
  obtain ⟨Z, hZ, e⟩ := h'.exists_isSpectrumLeft
  rw [isSpectrumLeft_iff_turnOver] at h hZ
  exact (h.stablyEquivalent hZ).trans e.symm

/-- **The spectra made with the left pair agree.** Every oriented diagram has spectra of both kinds,
`KhovanovB.IsSpectrumLeft` and `StatementNotions.IsFlowSpectrumLeft`, and a formal suspension is
stably homotopy equivalent to one of the first kind exactly when it is to one of the second kind. -/
theorem isSpectrumLeft (D : Diagram.PD) (o : D.Orientation) (J : Set ℤ) :
    (∃ X, IsSpectrumLeft D o J X) ∧ (∃ X, IsFlowSpectrumLeft D o J X) ∧
      ∀ Y : FormalSuspension.{0}, (∃ X, IsSpectrumLeft D o J X ∧ Y.StablyEquivalent X) ↔
        ∃ X, IsFlowSpectrumLeft D o J X ∧ Y.StablyEquivalent X := by
  obtain ⟨X, hX⟩ := exists_isSpectrumLeft D o J
  obtain ⟨X', hX'⟩ := exists_isFlowSpectrumLeft D o J
  refine ⟨⟨X, hX⟩, ⟨X', hX'⟩, fun Y => ⟨?_, ?_⟩⟩
  · rintro ⟨Z, hZ, e⟩
    exact ⟨X', hX', e.trans (stablyEquivalent_left hZ hX')⟩
  · rintro ⟨Z, hZ, e⟩
    exact ⟨X, hX, e.trans (stablyEquivalent_left hX hZ).symm⟩

end Published.Links.KhovanovSpectrum
