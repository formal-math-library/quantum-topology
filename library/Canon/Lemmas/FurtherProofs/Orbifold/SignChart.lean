/-
Orbifolds whose local groups change the signs of coordinates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Sign changes as local groups

Near many points an orbifold is the quotient of Euclidean space by a group of sign changes of the
coordinates.  In dimension four this is so at the points of a singular surface, where two signs
change, and where three sheets of such a surface meet, where any two of three signs change.

## Main definition

* `FurtherProofs.Orbifold.HasSignChart n I x`: such points.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Near a point over `x` there are `n` coordinates such that the points over the same point of the
orbifold differ by even sign changes of the coordinates in a set `T`. -/
def HasSignChart (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] (x : X) : Prop :=
  ∃ (φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) (Cover I X)
      ∞) (T : Finset (Fin n)), (∃ v ∈ φ.source, proj (φ v) = x) ∧
    ∀ v ∈ φ.source, ∀ w ∈ φ.source, proj (φ v) = (proj (φ w) : X) ↔ ∃ s : Fin n → ℤˣ,
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 ∧ ∀ k, w k = ((s k : ℤ) : ℝ) * v k

end FurtherProofs.Orbifold
