/-
Closed curves crossing spheres of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Regions

/-!
# Crossings with the walls

A closed curve crosses a sphere once when it meets it at one time in each period and a coordinate
that is constant on the sphere changes there at a nonzero speed.  Closed curves cross a numbered
system of spheres in two stages when each has its sphere, which those of the first stage share
with no other and those of the second with none of the second.

## Main definitions

* `HandleCalculus.Calculus.planeHeight`, `HandleCalculus.Calculus.planeAbscissa`
* `HandleCalculus.Calculus.CrossesOnceAt`, `HandleCalculus.Calculus.CrossesInStages`
-/

noncomputable section

open Set
open Canon (ClosedOrientedManifold)
open Kirby (secondCoord)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {Y : ClosedOrientedManifold 3}

/-- The height over the plane of the centres. -/
def planeHeight (j : Y.carrier → E4) (y : Y.carrier) : ℝ := (secondCoord (j y)).im

/-- The abscissa in the plane of the centres. -/
def planeAbscissa (j : Y.carrier → E4) (y : Y.carrier) : ℝ := (secondCoord (j y)).re

/-- The curve of period `2π` meets `X` at one time in a period and `f` changes there at a nonzero
speed. -/
def CrossesOnceAt (f : Y.carrier → ℝ) (X : Set Y.carrier) (γ : ℝ → Y.carrier) : Prop :=
  ∃ s, γ s ∈ X ∧ (∀ t, γ t ∈ X → ∃ z : ℤ, t = s + z * (2 * Real.pi)) ∧ deriv (f ∘ γ) s ≠ 0

/-- The core of the tube `l` crosses the sphere `π l` once; those of two different tubes share
none if the sphere belongs to the first stage `P` or the tube to the second. -/
def CrossesInStages (f : Y.carrier → ℝ) (X : Fin k → Set Y.carrier) (π : Equiv.Perm (Fin k))
    (P : Set (Fin k)) (b : Fin k → ℝ × ℂ → Y.carrier) : Prop :=
  (∀ l, CrossesOnceAt f (X (π l)) fun t => b l (t, 0)) ∧
    ∀ l l', l ≠ l' → (l ∈ P ∨ l' ∉ P) → ∀ t, b l' (t, 0) ∉ X (π l)

end HandleCalculus.Calculus

end
