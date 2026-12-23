/-
Khovanov spectra made by little boxes and those made from the framed Khovanov flow category.
-/
import Canon.Lemmas.Khovanov.SpectrumIndependent
import Canon.Lemmas.Khovanov.SpectrumSteenrod
import Canon.Lemmas.StatementNotions.KhovanovFlow.Spectrum

/-!
# The two models of the Khovanov spectrum are stably equivalent

Lipshitz and Sarkar make the Khovanov spectrum of an oriented link diagram by realising the framed
Khovanov flow category; Lawson, Lipshitz and Sarkar make it by little boxes from the Khovanov
functor to the Burnside category. Whatever the choices in the two constructions are, the results are
stably homotopy equivalent, and so they have the same Steenrod squares.

## Main results

* `KhovanovB.IsSpectrum.stablyEquivalent_of_isFlowSpectrum`: every Khovanov spectrum made by little
  boxes is stably equivalent to every one made from the framed flow category.
* `KhovanovB.IsSpectrum.exists_linearEquiv_sq_of_isFlowSpectrum`: their reduced cohomologies modulo
  2 are isomorphic in every degree by maps that commute with the Steenrod squares.
-/

open Topology

namespace KhovanovB

variable {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ} {X X' : FormalSuspension.{0}}

/-- **Comparison with the spectrum of the flow category.** Every Khovanov spectrum of an oriented
diagram made by little boxes is stably homotopy equivalent to every Khovanov spectrum of the diagram
in the same quantum gradings that realises the framed Khovanov flow category. -/
theorem IsSpectrum.stablyEquivalent_of_isFlowSpectrum (hX : IsSpectrum D o J X)
    (hX' : StatementNotions.IsFlowSpectrum D o J X') : X.StablyEquivalent X' := by
  obtain ⟨Z, hZ, h⟩ := hX'.exists_isSpectrum
  exact (hX.stablyEquivalent hZ).trans h.symm

/-- The Steenrod squares of the two models agree: there are isomorphisms of the reduced cohomologies
modulo 2 in all degrees that commute with the squares. -/
theorem IsSpectrum.exists_linearEquiv_sq_of_isFlowSpectrum (hX : IsSpectrum D o J X)
    (hX' : StatementNotions.IsFlowSpectrum D o J X') :
    ∃ e : ∀ i : ℤ, X.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        X'.reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (k : ℕ) (i : ℤ) (x : X.reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + k) (FormalSuspension.sq k X i x) = FormalSuspension.sq k X' i (e i x) :=
  FormalSuspension.StablyEquivalent.exists_linearEquiv_sq_of_cofibred hX.cofibred_pt
    hX'.cofibred_pt (hX.stablyEquivalent_of_isFlowSpectrum hX')

end KhovanovB
