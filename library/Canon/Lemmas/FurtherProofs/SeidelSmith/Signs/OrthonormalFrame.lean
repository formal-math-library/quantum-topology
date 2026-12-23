/-
Normal frames of a submanifold that are orthonormal for a quadratic function of a holomorphic map.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicStrips

/-!
# Orthonormal normal frames

A submanifold on which a holomorphic map to a vector space is zero has normal frames in which a
quadratic form of the derivative of the map is a sum of squares.

## Main definitions

* `SeidelSmith.IsOrthonormalFor`: the frame is orthonormal over an open set.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The normal frame `N` of the submanifold `j` is orthonormal over the open set `O`: there the map
`f` is holomorphic for the path `J` and zero on the submanifold, and the quadratic form `B` of its
derivative is the sum of squares in the frame. -/
structure IsOrthonormalFor {m n : ℕ} {Z X V : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X) (j : Z → X)
    (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (B : V →L[ℂ] V →L[ℂ] ℂ) (f : X → V) (O : Set X) :
    Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, V) ∞ f O
  isHolomorphicForOn : IsHolomorphicForOn J f O
  apply_section : ∀ z, j z ∈ O → f (j z) = 0
  apply_normal : ∀ z, j z ∈ O → ∀ w : Fin n → ℂ,
    B (derivAt f (j z) (N z w)) (derivAt f (j z) (N z w)) = ∑ i, w i ^ 2

end SeidelSmith
