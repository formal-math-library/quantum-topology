import Canon.Lemmas.Bordism.Lagrangian

/-!
# Products with the circle

Lemmas and model examples for the products `M × S¹` of a closed 1-manifold and `Y × S¹` of a
surface with the circle, and for the reduction of a field theory along the circle.

## Main results

* `BordismB.Colouring.extendedTQFT κ`: the colouring theory in dimension three, as a theory on
  extended surfaces.
-/

universe u v w

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X Y S : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

/-- The first cohomology of a space without points vanishes. -/
theorem subsingleton_singularCohomology_of_isEmpty [IsEmpty X] (n : ℕ) :
    Subsingleton (singularCohomologyB R X A n) := by
  have := isEmpty_singularSimplex (X := X) n
  unfold singularCohomologyB
  infer_instance

end FurtherProofs.DInvariant.AlgebraicTopology
