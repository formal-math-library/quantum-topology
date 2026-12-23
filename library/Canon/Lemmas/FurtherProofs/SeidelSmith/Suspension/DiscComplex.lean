/-
The Floer complex of two subsets of a manifold with a path of almost complex structures.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCounts

/-!
# The complex of two subsets

## Main definitions

* `SeidelSmith.DiscCohomology J Tα Tβ deg k`: the cohomology of the differential that counts rigid
  strips, for given degrees of the common points.
-/

open EmbeddedKahler HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The cohomology of the differential of two subsets in the degree `k`, for given degrees of the
points. -/
abbrev DiscCohomology (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) (deg : X → ℤ)
    (k : ℤ) : Type _ :=
  gradedCohomology (discDifferential J Tα Tβ)
    (fun i => Finsupp.supported _ _ {x | deg x.1 = i}) k

end SeidelSmith
