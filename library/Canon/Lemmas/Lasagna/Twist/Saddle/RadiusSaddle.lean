/-
Surfaces in the shell with one saddle of the radius.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.Twist.Field

/-!
# Saddles of the radius

A surface in the shell between the radii `1/2` and `1` has one saddle of the radius at a point if
at every other inner point one of the vectors of a positive basis changes the radius, and near the
point it lies in the zeros of `F (‖y‖, w y)` and `h y`, for coordinates `(w, h)` of the sphere and
a function `F` whose differential at the point is along the radius and whose second derivative in
the plane takes both signs there.

## Main definition

* `Lasagna.Surface.IsRadiusSaddle S y₀`: the condition.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace Lasagna.Surface

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The only critical point of the radius on the surface strictly between the radii `1/2` and `1`
is `y₀`, and it is a saddle. -/
structure IsRadiusSaddle (S : Surface (𝓡 4) E4) (y₀ : E4) : Prop where
  /-- The point is on the surface. -/
  mem_carrier : y₀ ∈ S.carrier
  /-- It is inside the shell. -/
  norm_mem : ‖y₀‖ ∈ Ioo (1 / 2 : ℝ) 1
  /-- At every other inner point a tangent vector changes the radius. -/
  regular : ∀ y ∈ S.carrier, ‖y‖ ∈ Ioo (1 / 2 : ℝ) 1 → y ≠ y₀ →
    ∃ f ∈ S.frames, f.1.proj = y ∧ (⟪fibreVec f.1, y⟫ ≠ 0 ∨ ⟪fibreVec f.2, y⟫ ≠ 0)
  /-- Near the point the surface lies in a level which has a saddle at it. -/
  level : ∃ (U : Set E4) (w : E4 → ℂ) (h : E4 → ℝ) (F : ℝ × ℂ → ℝ), IsOpen U ∧ y₀ ∈ U ∧
    ContDiffOn ℝ ∞ w U ∧ ContDiffOn ℝ ∞ h U ∧ ContDiff ℝ ∞ F ∧
    (∀ y ∈ S.carrier ∩ U, F (‖y‖, w y) = 0 ∧ h y = 0) ∧
    (∀ v : E4, fderiv ℝ w y₀ v = 0 → fderiv ℝ h y₀ v = 0 → ⟪v, y₀⟫ = 0 → v = 0) ∧
    fderiv ℝ F (‖y₀‖, w y₀) (1, 0) ≠ 0 ∧ fderiv ℝ (fun z => F (‖y₀‖, z)) (w y₀) = 0 ∧
    ∃ u v : ℂ, fderiv ℝ (fderiv ℝ fun z => F (‖y₀‖, z)) (w y₀) u u < 0 ∧
      0 < fderiv ℝ (fderiv ℝ fun z => F (‖y₀‖, z)) (w y₀) v v

end Lasagna.Surface

end
