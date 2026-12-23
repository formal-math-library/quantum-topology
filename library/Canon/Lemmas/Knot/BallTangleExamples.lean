/-
The empty tangle and the diameters of a closed ball, as tangles in the ball.
-/
import Canon.Knot.BallTangle
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Two simple tangles in a ball

## Main definitions

* `Knot.BallTangle.empty c r`: the tangle without components.
* `Knot.BallTangle.diameter c hr hv`: the diameter in the direction of the unit vector `v`, as a
  tangle with one arc.
-/

namespace Knot.BallTangle

open Set Metric BallCurve
open scoped ContDiff

/-- The empty tangle. -/
def empty (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : BallTangle c r where
  arcs := 0
  circles := 0
  arc := fun i => i.elim0
  circle := fun j => j.elim0
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i => i.elim0
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => i.elim0
  arc_one_mem_sphere := fun i => i.elim0
  arc_zero_transverse := fun i => i.elim0
  arc_one_transverse := fun i => i.elim0

/-- The empty tangle has no oriented points. -/
theorem empty_tangents (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : (empty c r).tangents = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  rintro (⟨i, -⟩ | ⟨j, -⟩)
  · exact Fin.elim0 i
  · exact Fin.elim0 j

/-- The diameter from `c - r v` to `c + r v`, for a unit vector `v`, as a tangle. -/
noncomputable def diameter (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) : BallTangle c r where
  arcs := 1
  circles := 0
  arc := fun _ => chord c r v
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_chord
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_chord]
    exact smul_ne_zero (by positivity) (fun h => by simp [h] at hv)
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' _ _ _ _ h => ⟨Subsingleton.elim i i', chord_injective hr hv h⟩
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun _ _ ht => chord_mem_ball hr hv ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun _ => chord_zero_mem_sphere hr hv
  arc_one_mem_sphere := fun _ => chord_one_mem_sphere hr hv
  arc_zero_transverse := fun _ => by
    rw [inner_deriv_chord_zero hv]
    exact neg_ne_zero.2 (by positivity)
  arc_one_transverse := fun _ => by
    rw [inner_deriv_chord_one hv]
    positivity

/-- A diameter run backwards has the same points. -/
theorem diameter_carrier_neg (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hv' : ‖-v‖ = 1) :
    (diameter c hr hv').carrier = (diameter c hr hv).carrier := by
  have h : ∀ t, chord c r (-v) (1 - t) = chord c r v t := fun t => by
    simp only [chord]
    module
  ext p
  simp only [carrier, diameter, iUnion_const, iUnion_of_empty, union_empty, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [← h, sub_sub_cancel]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, h t⟩

end Knot.BallTangle
