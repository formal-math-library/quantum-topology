/-
The product of a manifold with a complex vector space.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# The product with `ℂ^n`

A manifold with two submanifolds is multiplied with `ℂ^n` and its imaginary and real vectors.

## Main definitions

* `SeidelSmith.imaginaryVectors`: the vectors with imaginary components.
* `SeidelSmith.flatProduct`: the product of a path of structures with `i` on `ℂ^n`.
-/

open HeegaardFloer FloerAnalysis.Orientation FloerAnalysis
open scoped Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined

/-- The vectors of `ℂ^n` with imaginary components. -/
def imaginaryVectors (n : ℕ) : Set (Fin n → ℂ) := {z | Complex.I • z ∈ realVectors n}

/-- The product of a path of structures with `i` on `ℂ^n`. -/
def flatProduct {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] (n : ℕ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (X × (Fin n → ℂ)) :=
  prodPath J (complexStructurePath (d := n) (Fin n → ℂ))

end SeidelSmith
