/-
The image of stereographic projection.
-/
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# The image of stereographic projection

Every point of the unit sphere of `ℝ⁴` other than the pole is the image of a point of space.
-/

open Metric

namespace FloerLinks.Ball

/-- A point of the sphere other than the pole is in the image of the projection. -/
theorem exists_stereoInv_eq {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1)
    (hne : y ≠ EuclideanSpace.single 3 1) :
    ∃ x : EuclideanSpace ℝ (Fin 3), (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) = y := by
  have hp : (⟨y, mem_sphere_zero_iff_norm.2 hy⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠
      Knot.spherePole := by
    intro e
    refine hne ((congrArg Subtype.val e).trans ?_)
    ext i
    fin_cases i <;> simp [Knot.spherePole]
  exact ⟨Knot.stereoProj y, congrArg Subtype.val (Knot.stereoInv_stereoProj_of_ne_spherePole hp)⟩

end FloerLinks.Ball
