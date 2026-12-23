/-
Complex lines which are dual to a submanifold of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line

/-!
# Dual lines

A field of complex lines in `ℂ²` has a section: the projection of the first unit vector.  If its
zeros are transverse, they are a submanifold of codimension two, which is dual to the lines.

## Main definitions

* `FurtherProofs.InstantonKnot.IsLineOf I w P`: the lines `P` are dual to `w`.
-/

open scoped Manifold ContDiff
open Set Manifold Function

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The lines are orthogonal to the first unit vector exactly over `w`, and transversely there. -/
structure IsLineOf (w : Set M) (P : M → Matrix (Fin 2) (Fin 2) ℂ) : Prop
    extends IsLineField I P where
  eq_zero_iff (x : M) : P x 0 0 = 0 ↔ x ∈ w
  surjective_mfderiv (x : M) : x ∈ w → Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => P y 0 1) x)

end FurtherProofs.InstantonKnot
