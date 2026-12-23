/-
Models of turned arcs on every component of every link.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface

/-!
# Models of turned arcs

The value of a full turn of an arc depends only on the isotopy class of the link with the component
that carries the arc, so that one model of each class suffices.

## Main definitions

* `FloerLinks.SphereLoops.HasTurnedModels`: every component of every link carries, after an
  isotopy, a turned arc that turns fully and whose turns the values forget.

This file contains helper definitions only.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- Every component of every link is carried by an isotopy to a component with a turned arc whose
full turns about the axis the values forget. -/
def HasTurnedModels : Prop :=
  ∀ (K : Link (𝓡 3) E₃ n) (i : Fin n),
    ∃ (L : Link (𝓡 3) E₃ n) (g : Link.Isotopy K L) (a b : ℝ),
      IsTurnedArc L (g.endPerm i) a b ∧
        ∃ f : Link.Isotopy L L, FixesOffArc f (g.endPerm i) a b ∧
          (∀ t, ∀ θ ∈ Icc a b, f.toFun t (g.endPerm i) θ =
            Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L (g.endPerm i) θ)) ∧
          Ψ.map f = 𝟙 _

end FloerLinks.SphereLoops

end
