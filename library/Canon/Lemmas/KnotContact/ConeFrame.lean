/-
The frame of the cone over the unit conormal lift at the points of the cone.
-/
import Canon.KnotContact.CauchyRiemann

/-!
# The frame of the cone at its points

At a point of the cone over the unit conormal lift of a knot the frame of the cone is given by the
velocity and the acceleration of the knot, and it only depends on them.

## Main results

* `FurtherNotions.ConormalCone.start_mem`, `FurtherNotions.ConormalCone.finish_mem`: the ends of a chord are
  on the cone.
* `FurtherNotions.ConormalCone.coneFrame_eq`: the frame at a point of the cone.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.ConormalCone

open KnotContact

variable {K : SpaceKnot} {x : Phase}

/-- The unit conormal lift is on the cone over it. -/
theorem mem_of_mem_unitConormal (hx : x ∈ unitConormal K) : x ∈ conormalCone K := by
  obtain ⟨s, hs, hn, h⟩ := hx
  exact ⟨norm_ne_zero_iff.1 (hn ▸ one_ne_zero), s, hs, h⟩

/-- A chord begins on the cone. -/
theorem start_mem (c : ReebChord K) : c.start ∈ conormalCone K :=
  mem_of_mem_unitConormal c.start_mem

/-- A chord ends on the cone. -/
theorem finish_mem (c : ReebChord K) : c.finish ∈ conormalCone K :=
  mem_of_mem_unitConormal c.finish_mem

/-- The frame at a point of the cone: the lift of the velocity, the rotation of the covector about
the knot and the radial vector. -/
theorem coneFrame_eq (hx : x ∈ conormalCone K) :
    coneFrame K x = ∑ i, (ContinuousLinearMap.proj i).smulRight
      ((![(deriv (K 0) (parameter K x.1), (-⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫ /
            ⟪deriv (K 0) (parameter K x.1), deriv (K 0) (parameter K x.1)⟫) •
              deriv (K 0) (parameter K x.1)),
          (0, cross (‖deriv (K 0) (parameter K x.1)‖⁻¹ • deriv (K 0) (parameter K x.1)) x.2),
          (0, x.2)] : Fin 3 → Phase) i) :=
  if_pos hx

end FurtherNotions.ConormalCone

end
