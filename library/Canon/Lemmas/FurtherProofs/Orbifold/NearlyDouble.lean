/-
Orbifolds with finitely many points whose local groups are large.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Order
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.DoublePoint

/-!
# Orbifolds with vertices

The singular set of a three-orbifold may be a graph.  Off its vertices the local groups have order
at most two, and at the vertices they have order four.

## Main definition

* `FurtherProofs.Orbifold.IsNearlyDouble I X`: such orbifolds.

Quotients by involutions are such orbifolds, without vertices.
-/

open scoped Manifold
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Off finitely many points the local groups have order at most two, at these points their orders
divide four, and all points near which the projection is injective are regular. -/
class IsNearlyDouble : Prop where
  isSharp : IsSharp I X
  hasOrder : HasOrder 4 I X
  exists_finite : ∃ P : Set X, P.Finite ∧ ∀ y : Cover I X, proj y ∉ P → IsDoubleAt I y

instance [I.Boundaryless] [IsInvolutive I X] : IsNearlyDouble I X where
  isSharp := IsInvolutive.isSharp
  hasOrder y := (hasOrder_two_iff.2 IsInvolutive.isLocallyDouble y).of_dvd (by norm_num)
  exists_finite := ⟨∅, finite_empty, fun y _ => IsInvolutive.isLocallyDouble y⟩

end FurtherProofs.Orbifold
