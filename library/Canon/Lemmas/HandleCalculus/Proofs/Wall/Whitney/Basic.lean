/-
The model of a Whitney circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Mathlib.Analysis.Complex.Basic

/-!
# The model of a Whitney circle

In `ℂ × ℂ` two planes cross at `(±1, 0)`: their traces on the first plane are the real axis and
the parabola `x.im = 1 - x.re ^ 2`, which bound a disc.  A model of two spheres near two of their
crossings puts a neighbourhood of the frontier of this disc into the manifold.

## Main definitions

* `HandleCalculus.Wall.sheet`, `HandleCalculus.Wall.sheet'`, `HandleCalculus.Wall.whitneyDisc`,
  `HandleCalculus.Wall.whitneyEdge`: the model.
* `HandleCalculus.Wall.IsWhitneyModel`: two spheres seen in the model.
* `HandleCalculus.Wall.pushedTube`, `HandleCalculus.Wall.IsPushed`: a tube about a circle inside
  the disc, close to its frontier.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The first sheet. -/
def sheet : Set (ℂ × ℂ) := {z | z.1.im = 0 ∧ z.2.im = 0}

/-- The second sheet. -/
def sheet' : Set (ℂ × ℂ) := {z | z.1.im = 1 - z.1.re ^ 2 ∧ z.2.re = 0}

/-- The disc between the axis and the parabola. -/
def whitneyDisc : Set ℂ := {x | 0 ≤ x.im ∧ x.im ≤ 1 - x.re ^ 2}

/-- The two arcs bounding the disc. -/
def whitneyEdge : Set ℂ := {x | x ∈ whitneyDisc ∧ (x.im = 0 ∨ x.im = 1 - x.re ^ 2)}

/-- The cores of two sphere tubes are seen by `Θ` on `N` as the two sheets, their crossings over
`p` and `q` as `(-1, 0)` and `(1, 0)`. -/
structure IsWhitneyModel {M : ClosedFour} (F F' : SphereModel → M.carrier)
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Θ : ℂ × ℂ → M.carrier)
    (N : Set (ℂ × ℂ)) : Prop where
  isOpen : IsOpen N
  edge_subset : whitneyEdge ×ˢ {0} ⊆ N
  isLocalDiffeomorphAt : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z
  injOn : InjOn Θ N
  mem_core_iff : ∀ z ∈ N, (Θ z ∈ sphereCore F ↔ z ∈ sheet)
  mem_core_iff' : ∀ z ∈ N, (Θ z ∈ sphereCore F' ↔ z ∈ sheet')
  apply_left : Θ (-1, 0) = F (p, 0)
  apply_right : Θ (1, 0) = F (q, 0)

/-- The centre of the disc. -/
def whitneyCentre : ℂ := Complex.I / 2

/-- The point of the first plane in the direction `θ` at distance `t` from the centre. -/
def radialPoint (θ : Circle) (t : ℝ) : ℂ := whitneyCentre + (t : ℂ) * (θ : ℂ)

/-- The tube of radius `r` about the star-shaped circle with radial function `ρ`: the first
coordinate is radial, the other two are turned by `τ` into the second plane. -/
def pushedTube (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (p : CircleModel) : ℂ × ℂ :=
  (radialPoint p.2 (ρ p.2 + squash r p.1 0), τ ⟨squash r p.1 1, squash r p.1 2⟩)

/-- The tube lies inside the disc close to its frontier: within `N`, off the sheets, and with
`N` holding what is between it and the frontier. -/
structure IsPushed (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (N : Set (ℂ × ℂ)) : Prop where
  contMDiff : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ρ
  pos : 0 < r
  radius_lt : ∀ θ, r < ρ θ
  mem_interior : ∀ θ t, 0 ≤ t → t ≤ ρ θ →
    0 < (radialPoint θ t).im ∧ (radialPoint θ t).im < 1 - (radialPoint θ t).re ^ 2
  range_subset : range (pushedTube ρ r τ) ⊆ N \ (sheet ∪ sheet')
  between_subset : ∀ θ t, ρ θ ≤ t → radialPoint θ t ∈ whitneyDisc → (radialPoint θ t, 0) ∈ N

end HandleCalculus.Wall
