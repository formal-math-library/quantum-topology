/-
Lemmas of `WeightedSums`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map

/-!
# Weighted sums of discs and triangles

The lemmas of `FloerAnalysis.SURG.Plus.WeightedSums` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.Weighted.Triangle'`
-/

open scoped Manifold ContDiff

open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

variable {Λ : Type*} [CommRing Λ]

variable {l : ℕ} (u : Fin l → Λ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

section Triangles

variable (α β γ : Fin d → Circle → S) (w : Fin l → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The rigid triangles between three generators. -/
abbrev Triangle' (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ) (v : Degeneration.Gen α γ) :
    Type _ :=
  MinusTriangle.RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
    (x : SymmetricProductSpace S d) y v

end Triangles

end FloerAnalysis.Weighted
