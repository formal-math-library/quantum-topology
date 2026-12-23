/-
The trisection invariant of a quasitriangular Hopf algebra on unbalanced diagrams.
-/
import Canon.Trisection.Proofs.CraneYetter

/-!
# Unbalanced diagrams and quasitriangular Hopf algebras

For the triplet of a quasitriangular Hopf algebra the formula of the trisection invariant gives the
invariant of a 4-manifold on all of its diagrams, also on those with different numbers of summands
for the three pairs of systems.

* `FurtherTheorems.TrisectionInvariant.isInvariantValue_quasitriangularTriplet_iff`
-/

open scoped Manifold ContDiff TensorProduct

open Trisection

namespace FurtherTheorems.TrisectionInvariant

/-- **Unbalanced diagrams have the value of balanced ones** for the triplet of a universal R-matrix:
any two diagrams of a closed connected oriented 4-manifold have the same trisection invariant. -/
theorem isInvariantValue_quasitriangularTriplet_iff {H : Type} [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] {R : H ⊗[ℂ] H} (hR : Hopf.IsUniversalRMatrix ℂ R)
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} [CompactSpace X.carrier] [ConnectedSpace X.carrier]
    {T T' : Diagram} (hT : IsDiagramOf T X) (hT' : IsDiagramOf T' X) (z : ℂ) :
    IsInvariantValue (Hopf.quasitriangularTriplet hR).pairAB
        (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA T z ↔
      IsInvariantValue (Hopf.quasitriangularTriplet hR).pairAB
        (Hopf.quasitriangularTriplet hR).pairBC (Hopf.quasitriangularTriplet hR).pairCA T' z := by
  obtain ⟨-, -, -, -, -, -, _, -, -, h⟩ :=
    invariantValue_quasitriangularTriplet_eq_craneYetter_proved R hR
  obtain ⟨-, ⟨K, hK⟩, h⟩ := h X inferInstance inferInstance
  obtain ⟨c, hc⟩ := ((h T hT).2 K hK).1
  exact ((((h T hT).2 K hK).2 c hc).2 z).trans ((((h T' hT').2 K hK).2 c hc).2 z).symm

end FurtherTheorems.TrisectionInvariant
