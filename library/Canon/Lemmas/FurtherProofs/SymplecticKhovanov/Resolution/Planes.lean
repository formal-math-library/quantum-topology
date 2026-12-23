/-
Complex structures and embeddings of the product with planes.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic

/-!
# The product of a manifold with planes

## Main definitions

* `SymplecticKhovanov.planesEmbedding s N ι`: the product of an embedding with `N` planes, which are
  scaled by `s`.
* `SymplecticKhovanov.withPlanes N J`: the structure `J` on the manifold and `i` on the planes.
* `SymplecticKhovanov.antidiagonal N`: the product of the lines `x + y = 0`.
-/

open HeegaardFloer EmbeddedKahler SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- The product of an embedding with the planes, scaled by `s`. -/
def planesEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : ℝ) (N : ℕ)
    (ι : M → E) (p : M × (Fin N → ℂ)) : PlaneSpace E N :=
  planePoint (ι p.1) (s • p.2)

attribute [local instance] SeidelSmith.instChartedSpaceJoined SeidelSmith.instIsManifoldJoined

/-- The structure `J` on the manifold and `i` on the planes. -/
abbrev withPlanes (N : ℕ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) :
    EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)) :=
  prodPath J (complexStructurePath (d := N) (Fin N → ℂ))

/-- The product of `N` lines `x + y = 0`. -/
def antidiagonal (N : ℕ) : Set (Fin N → ℂ) := {ζ | ∀ k, (ζ k).re + (ζ k).im = 0}

end SymplecticKhovanov
