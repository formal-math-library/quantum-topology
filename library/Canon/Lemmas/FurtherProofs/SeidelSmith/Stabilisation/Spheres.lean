import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Configurations
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Sphere bundles near a double locus

A subset `A` of a fibre of the smaller slice gives subsets of the fibres of the larger one that are
bundles of spheres over `A`, small where two or three points of the configuration are close.

## Main definitions

* `SeidelSmith.productSphere c η A`: for the pair `-η`, `η`.
* `SeidelSmith.IsSumGrading`: its gradings.
* `SeidelSmith.clusterSphere i ε η A`: for the points `-η`, `0`, `η`, over one of the two segments.
* `SeidelSmith.clusterCore i η`: where the two sphere bundles over these segments meet.
-/

open EmbeddedKahler Matrix SymplecticKhovanov FurtherProofs.SeidelSmith

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- The products of the points of `A` with `x - η N`, for the Hermitian matrices `N` of trace zero
and square one.  The pair lies at `-η` and `η`, the other points at `c`. -/
def productSphere (c : Fin (2 * n) → ℂ) (η : ℂ) (A : Set (Slice n)) : Set (Slice (n + 1)) :=
  {y | ∃ Q ∈ A, ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N.IsHermitian ∧ N.trace = 0 ∧ N * N = 1 ∧
    y = linearChart (place c) 0 0 0 (Q, η • N)}

/-- The grading `b` of such a bundle of spheres is the sum of `a` and the constant `α`. -/
def IsSumGrading (c : Fin (2 * n) → ℂ) (η : ℂ) (A : Set (Slice n)) (a : Slice n → ℝ) (α : ℝ)
    (b : Slice (n + 1) → ℝ) : Prop :=
  IsGrading (fibreVolume (n + 1)) (productSphere c η A) b ∧
    ∀ Q ∈ A, ∀ N : Matrix (Fin 2) (Fin 2) ℂ, N.IsHermitian → N.trace = 0 → N * N = 1 →
      b (linearChart (place c) 0 0 0 (Q, η • N)) = a Q + α

/-- The projection to the kernel of the value at the point of index `i`, when this point is zero. -/
def coreProjection (i : Fin n) (Q : Slice n) : Matrix (Fin 2) (Fin 2) ℂ :=
  kernelProjection (rootWeight (withPoint i 0) ⟨i.val, by omega⟩) (place (withPoint i 0))
    (shifted (place (withPoint i 0)) Q)

/-- The coordinates near the double locus when three points are close to zero. -/
def coreChart (i : Fin n) (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Slice (n + 1) :=
  cubicChart (place (withPoint i 0)) 0 (rootWeight (withPoint i 0) ⟨i.val, by omega⟩) z

/-- The adjoint of a matrix for the metric in which the image and the kernel of `P` are orthogonal. -/
def blockAdjoint (P b : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Pᴴ * P + (1 - P)ᴴ * (1 - P))⁻¹ * bᴴ * (Pᴴ * P + (1 - P)ᴴ * (1 - P))

/-- The bundle of spheres over `A` for the points `-η`, `0`, `η`: over the segment from `0` to `η`
if `ε` is `1`, and over that from `-η` to `0` if `ε` is `-1`. -/
def clusterSphere (i : Fin n) (ε η : ℝ) (A : Set (Slice n)) : Set (Slice (n + 1)) :=
  {y | ∃ Q ∈ A, ∃ (a : ℝ) (b : Matrix (Fin 2) (Fin 2) ℂ), ε * a ∈ Set.Icc (-η) 0 ∧
    coreProjection i Q * b * (1 - coreProjection i Q) = b ∧
    ε • (blockAdjoint (coreProjection i Q) b * b) = (a * (a ^ 2 - η ^ 2)) • (1 - coreProjection i Q) ∧
    y = coreChart i (Q, a • (1 - coreProjection i Q) + (a ^ 2 - η ^ 2) • coreProjection i Q + b +
      ε • blockAdjoint (coreProjection i Q) b)}

/-- The point over `Q` where the two bundles of spheres meet. -/
def clusterCore (i : Fin n) (η : ℝ) (Q : Slice n) : Slice (n + 1) :=
  coreChart i (Q, -η ^ 2 • coreProjection i Q)

end SeidelSmith
