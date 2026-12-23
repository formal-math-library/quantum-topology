/-
Loops of links of space that move one arc over a disc of the plane.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface

/-!
# Loops over a disc

A loop of a link with a regular projection is a loop over a disc when the projection meets the
closed disc in one arc without double points, transverse to the rim, and only points over a
smaller disc move.

## Main definitions

* `FloerLinks.SphereLoops.IsDiscLoop`: loops over a disc about the origin.
* `FloerLinks.SphereLoops.HasDiscLoops`: values that forget them.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E₃ n}

/-- The projection meets the disc of radius `R` about the origin in the one arc `a ≤ θ ≤ b` of the
component `i`, crossing the rim transversally at its ends. -/
structure IsDiscArc (L : Link (𝓡 3) E₃ n) (R : ℝ) (i : Fin n) (a b : ℝ) : Prop where
  radius_pos : 0 < R
  lt : a < b
  lt_period : b < a + 2 * Real.pi
  inside : ∀ θ ∈ Ioo a b, ‖Diagram.vertProj (L i θ)‖ < R
  rim_start : ‖Diagram.vertProj (L i a)‖ = R
  rim_finish : ‖Diagram.vertProj (L i b)‖ = R
  outside : ∀ j θ, j ≠ i ∨ θ ∈ Ioo b (a + 2 * Real.pi) → R < ‖Diagram.vertProj (L j θ)‖
  injOn : InjOn (fun θ => Diagram.vertProj (L i θ)) (Icc a b)
  transverse_start : ⟪Diagram.vertProj (deriv (L i) a), Diagram.vertProj (L i a)⟫ ≠ 0
  transverse_finish : ⟪Diagram.vertProj (deriv (L i) b), Diagram.vertProj (L i b)⟫ ≠ 0

/-- The link has a regular projection with one arc over the disc, and the loop moves only points
over a smaller disc, keeping them there. -/
structure IsDiscLoop (f : Link.Isotopy L L) (R : ℝ) : Prop where
  regular : ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L
  exists_arc : ∃ i a b, IsDiscArc L R i a b
  exists_rest : ∃ r < R, ∀ t j θ, f.toFun t j θ ≠ L j θ →
    ‖Diagram.vertProj (L j θ)‖ ≤ r ∧ ‖Diagram.vertProj (f.toFun t j θ)‖ ≤ r

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The values forget the loops over a disc. -/
def HasDiscLoops : Prop :=
  ∀ (L : Link (𝓡 3) E₃ n) (f : Link.Isotopy L L) (R : ℝ), IsDiscLoop f R → Ψ.map f = 𝟙 _

end FloerLinks.SphereLoops

end
