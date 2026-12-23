/-
Cables with a finger round one component.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.PlacedCable

/-!
# Cables with a finger

In the ribbons of a tube lie the parallels of a cable, at real places, and round the core of one
component the curve `arctan² x = v θ` for a function `v` of the angle `θ`: two further parallels
where `v` is positive, and nothing where it is negative.

## Main definitions

* `FoamCat.KirbyColour.fingerSet T i y v`: the points of the cable at the places `y` with the finger
  of the squared half width `v` round the component `i`.
-/

open scoped Manifold

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {m : Fin n → ℕ}

/-- The points of the cable at the places `y` with the finger `arctan² x = v θ` in the ribbon of the
component `i`. -/
def fingerSet (T : Knot.Tube L) (i : Fin n) (y : Parallel m → ℝ) (v : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (y a : ℂ)) = p) ∨
    ∃ θ x : ℝ, Real.arctan x ^ 2 = v θ ∧ T i (θ, (x : ℂ)) = p}

end FoamCat.KirbyColour

end
