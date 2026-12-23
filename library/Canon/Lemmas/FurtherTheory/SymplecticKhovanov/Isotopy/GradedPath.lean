import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath

/-!
# Paths of graded Lagrangian submanifolds

A compact Lagrangian submanifold moves through the members of a family of submanifolds of a
Hermitian space, staying exact, and carries a grading along.  Transport, Hamiltonian isotopies and
families of vanishing cycles are all of this kind, and Floer cohomology of two such submanifolds
does not change when both move over the same family.

## Main definitions

* `FurtherTheory.SymplecticKhovanov.IsGradedPath`
* `FurtherTheory.SymplecticKhovanov.AreJoined`
-/

open Set Function EmbeddedKahler
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The maps `f r`, for `r` in `[0, 1]`, move the compact submanifold `L` through exact Lagrangian
submanifolds of the members `F r` of a family, starting with `L` itself, and `θ` is a grading
continued along this motion. -/
structure IsGradedPath (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (F : ℝ → Set E) (L : Set E)
    (f : ℝ → E → E) (θ : E → ℝ → ℝ) : Prop extends IsExactPath d F L f where
  continuousOn : ContinuousOn (uncurry θ) (L ×ˢ Icc 0 1)
  hasSquaredPhase : ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1,
    HasSquaredPhase (η (f r y)) (tangent (f r '' L) (f r y))
      (Circle.exp (2 * Real.pi * θ y r))

/-- The graded submanifolds `(L, a)` and `(L', a')` are joined over the family `F`: a path of graded
Lagrangian submanifolds of its members leads from the one to the other. -/
def AreJoined (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (F : ℝ → Set E) (L : Set E) (a : E → ℝ) (L' : Set E)
    (a' : E → ℝ) : Prop :=
  ∃ (f : ℝ → E → E) (θ : E → ℝ → ℝ), IsGradedPath η F L f θ ∧ (∀ y ∈ L, θ y 0 = a y) ∧
    f 1 '' L = L' ∧ ∀ y ∈ L, a' (f 1 y) = θ y 1

end FurtherTheory.SymplecticKhovanov
