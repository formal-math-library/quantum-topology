/-
Normal frames of the core of two subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CoreRegion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatProduct

/-!
# Normal frames of a core

The normal bundle of a core is trivial after two dimensions are added.  Its frames carry the
imaginary vectors onto the normal tangent vectors of one subset, the real ones onto those of the
other, and the product of the normal coordinates becomes a sum of squares.

## Main definitions

* `SeidelSmith.IsCoreFrame`: these frames.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable (m d) in
/-- The maps `ν` are frames of the normal spaces of the core `j` with `ℂ^2` added: they are smooth,
the product of two normal coordinates with two squares added is a sum of four squares, and imaginary
vectors go to the normal tangent vectors of `Tα`, real ones to those of `Tβ`. -/
structure IsCoreFrame [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (j : C(Z, X)) (π : X → Z) (a : X → ℂ)
    (V Tα Tβ : Set X) (ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)) : Prop where
  contMDiffOn_fst : ContMDiffOn (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, Fin 4 → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun p : Z × (Fin 4 → ℂ) => (⟨j p.1, (ν p.1 p.2).1⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    ((j ⁻¹' V) ×ˢ univ)
  contMDiffOn_snd : ContMDiffOn (𝓘(ℝ, Fin m → ℂ).prod 𝓘(ℝ, Fin 4 → ℂ)) 𝓘(ℝ, Fin 2 → ℂ) ∞
    (fun p : Z × (Fin 4 → ℂ) => (ν p.1 p.2).2) ((j ⁻¹' V) ×ˢ univ)
  mfderiv_eq_zero : ∀ ζ, j ζ ∈ V → ∀ w,
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ) (ν ζ w).1 : Fin m → ℂ) = 0
  apply_normal : ∀ ζ, j ζ ∈ V → ∀ (z : X → ℂ × ℂ) (N : Set X), j ζ ∈ N →
    IsNormalRegion m d j π a Tα z N → ∀ w, (derivAt z (j ζ) (ν ζ w).1 : ℂ × ℂ).1 *
      (derivAt z (j ζ) (ν ζ w).1 : ℂ × ℂ).2 + ∑ k, (ν ζ w).2 k ^ 2 = ∑ k, w k ^ 2
  image_imaginaryVectors : ∀ ζ, j ζ ∈ Tα → ν ζ '' imaginaryVectors 4 =
    {v : Fin d → ℂ | v ∈ tangentVectors Tα (j ζ) ∧ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ)
      v : Fin m → ℂ) = 0} ×ˢ imaginaryVectors 2
  image_realVectors : ∀ ζ, j ζ ∈ Tβ → ν ζ '' realVectors 4 =
    {v : Fin d → ℂ | v ∈ tangentVectors Tβ (j ζ) ∧ (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π (j ζ)
      v : Fin m → ℂ) = 0} ×ˢ realVectors 2

end SeidelSmith
