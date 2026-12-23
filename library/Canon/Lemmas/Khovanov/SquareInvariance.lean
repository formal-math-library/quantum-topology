/-
The Steenrod squares on the Khovanov homology of a link.
-/
import Canon.Lemmas.Khovanov.SpectrumSteenrod

/-!
# Steenrod squares on Khovanov homology are invariants of the link

The Khovanov spectra in one quantum grading of all diagrams of a link of the 3-sphere have the same
reduced cohomology modulo 2 with the same Steenrod squares, up to isomorphism.

## Main results

* `KhovanovB.IsSpectrum.exists_linearEquiv_sq_of_isDiagramOfSphere`
-/

open Topology
open scoped Manifold

namespace KhovanovB

variable {k : ℕ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {j : ℤ}
  {X X' : FormalSuspension.{0}}

/-- **The Steenrod squares are invariants of the link.**  For Khovanov spectra in one quantum
grading of two diagrams of a link of the 3-sphere there are isomorphisms of the reduced cohomologies
modulo 2 in all degrees that commute with the squares. -/
theorem IsSpectrum.exists_linearEquiv_sq_of_isDiagramOfSphere (hX : IsSpectrum D o {j} X)
    (hX' : IsSpectrum D' o' {j} X') (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) :
    ∃ e : ∀ i : ℤ, X.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
        X'.reducedCohomology (ZMod 2) (ZMod 2) i,
      ∀ (m : ℕ) (i : ℤ) (x : X.reducedCohomology (ZMod 2) (ZMod 2) i),
        e (i + m) (FormalSuspension.sq m X i x) = FormalSuspension.sq m X' i (e i x) :=
  FormalSuspension.StablyEquivalent.exists_linearEquiv_sq_of_cofibred hX.cofibred_pt hX'.cofibred_pt
    (hX.stablyEquivalent_of_isDiagramOfSphere hX' hD hD')

end KhovanovB
