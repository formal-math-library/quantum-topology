/-
Paths of real multiples of the complex structure of a symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath

/-!
# Multiples of the complex structure

The path `r ↦ c(r) · i` on a symmetric product, an example of a path that varies with time.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.ScaledPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The path `r ↦ c(r) · i` of multiples of the complex structure. -/
def scaledPath (c : ℝ → ℝ) : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  fun r x => c r • complexStructure (SymmetricProductSpace S d) x

end HeegaardFloer.ScaledPath
