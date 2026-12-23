/-
The count of rigid strips between two subsets of a manifold with a path of almost complex
structures.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The differential of two subsets

For a path of almost complex structures and two subsets of a manifold the common points span a
vector space over the field with two elements, with the endomorphism that counts rigid strips.
The differential of Floer data is the case of two Lagrangian submanifolds and compatible
structures.

## Main definitions

* `SeidelSmith.discDifferential J Tα Tβ`: the endomorphism.
* `SeidelSmith.IsRegularFor`, `SeidelSmith.HasIndices`: discs are cut out, with given indices.
-/

open Set HeegaardFloer EmbeddedKahler
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The Floer differential modulo two of two subsets and a path of structures: a common point `y`
goes to the sum of the common points `x` weighted by the number of rigid strips from `x` to `y`. -/
def discDifferential (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) :
    (↥(Tα ∩ Tβ) →₀ ZMod 2) →ₗ[ZMod 2] (↥(Tα ∩ Tβ) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y => ∑ᶠ x : ↥(Tα ∩ Tβ),
    Finsupp.single x ((rigidStrips J Tα Tβ x.1 y.1).ncard : ZMod 2)

/-- Every holomorphic disc between common points is cut out transversally. -/
def IsRegularFor (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) : Prop :=
  ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ φ : WhitneyClass Tα Tβ x y,
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ, ∃ n : ℕ, IsCutOutWithIndex J φ u n

/-- Every holomorphic disc between common points is cut out transversally, and its index is the
difference of the degrees of its ends. -/
def HasIndices (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) (deg : X → ℤ) : Prop :=
  ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ φ : WhitneyClass Tα Tβ x y,
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ,
      (∃ n : ℕ, IsCutOutWithIndex J φ u n) ∧
        ∀ n : ℕ, IsCutOutWithIndex J φ u n → (n : ℤ) = deg x - deg y

end SeidelSmith
