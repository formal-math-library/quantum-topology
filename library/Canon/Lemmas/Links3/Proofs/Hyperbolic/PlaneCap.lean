import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Lemmas.Links3.Proofs.Hyperbolic.SphereAtInfinity

/-!
# The cap of an oriented plane

The proof's `Hyperbolic.Wall.cap` is the open disc of the sphere at infinity that an oriented plane
cuts off on its negative side. The official set of points at infinity of the open half-space on this
side is the closed disc. So the cap is its interior, and it is the closure of the cap.

## Main results

* `cap_eq_interior`, `closure_cap`: the cap and the points at infinity of the half-space.
-/

open Set

namespace Published3.Links.PlaneCap

open Published3.HyperboloidModel (pointsAtInfinity)
open OrientedPlane (planeEquiv value_eq)
open _root_.Hyperbolic (Wall innerShadow isClosed_outerShadow innerShadow_subset)

variable (u : Wall)

/-- The half-space on the negative side of a plane. -/
theorem setOf_side_neg : {p | (planeEquiv u).side p < 0} = {p | u.value p < 0} :=
  Set.ext fun p => by simp [value_eq, mul_neg_iff]

/-- At the points at infinity of the negative side the ideal value is not positive. -/
theorem idealValue_nonpos {w : OnePoint ℂ}
    (hw : w ∈ pointsAtInfinity {p | (planeEquiv u).side p < 0}) : u.idealValue w ≤ 0 := by
  by_contra h
  have h : w ∈ innerShadow {p | u.neg.value p < 0} := by
    rw [Wall.innerShadow_value_neg]
    simpa [Wall.idealValue_neg] using h
  rw [setOf_side_neg] at hw
  obtain ⟨p, hp, hp'⟩ := (hw.and_eventually h).exists
  rw [mem_ofPred_eq, Wall.value_neg] at hp'
  exact lt_asymm (neg_lt_zero.1 hp') hp

/-- The cap is a part of the points at infinity of the negative side. -/
theorem cap_subset : u.cap ⊆ pointsAtInfinity {p | (planeEquiv u).side p < 0} := by
  rw [Wall.cap, ← Wall.innerShadow_value_neg, setOf_side_neg]
  exact innerShadow_subset _

/-- The closure of the cap of an oriented plane is the set of points at infinity of the half-space
on its negative side. -/
theorem closure_cap : closure u.cap = pointsAtInfinity {p | (planeEquiv u).side p < 0} := by
  refine (closure_minimal (cap_subset u) (isClosed_outerShadow _)).antisymm
    fun w hw => ?_
  rcases (idealValue_nonpos u hw).lt_or_eq with h | h
  · exact subset_closure h
  · exact u.mem_closure_cap h

/-- **The cap of an oriented plane** is the interior of the set of points at infinity of the
half-space on its negative side. -/
theorem cap_eq_interior :
    u.cap = interior (pointsAtInfinity {p | (planeEquiv u).side p < 0}) := by
  refine (interior_maximal (cap_subset u) u.isOpen_cap).antisymm fun w hw => ?_
  refine (idealValue_nonpos u (interior_subset hw)).lt_of_ne fun h => ?_
  have h : u.neg.idealValue w = 0 := by rw [Wall.idealValue_neg, h, neg_zero]
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (u.neg.mem_closure_cap h) _ isOpen_interior hw
  have hv' : u.neg.idealValue v < 0 := hv'
  rw [Wall.idealValue_neg] at hv'
  exact (neg_lt_zero.1 hv').not_ge (idealValue_nonpos u (interior_subset hv))

end Published3.Links.PlaneCap
