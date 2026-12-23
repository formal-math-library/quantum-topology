/-
The writhe of the plane diagram of the left trefoil.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil

/-!
# The writhe of the plane diagram of the left trefoil

The self-linking number of the blackboard framing of a knot diagram is the writhe of the
diagram.  For the plane diagram of the left trefoil all three crossings are negative, so the
writhe, and with it the self-linking number of the blackboard framing, is `-3`; for the mirror
image, the right trefoil, it is `3`.

## Main results

* `Diagram.Example.localWrithe_trefoilPlane_eq`: every crossing of the plane diagram of the left
  trefoil is negative.
* `Diagram.Example.writhe_trefoilPlane_eq`: the plane diagram of the left trefoil has writhe
  `-3`.
-/

namespace Diagram

namespace Example

/-- Every crossing of the plane diagram of the left trefoil is negative. -/
theorem localWrithe_trefoilPlane_eq {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ trefoilPlane.crossings) : trefoilPlane.localWrithe p = -1 := by
  obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := trefoilPlane.exists_over_of_mem_crossings hp
  have hne' : ¬ ∃ k : ℤ, t - s = k * (2 * Real.pi) := fun ⟨k, hk⟩ =>
    hne ⟨Subsingleton.elim i j, -k, by push_cast; linarith⟩
  obtain ⟨h0, ⟨k, hk⟩, -, -⟩ := trefoilPlaneCurve_double_point h2 hne'
  refine trefoilPlane.localWrithe_eq_neg_one h2.symm ho hu ?_
  show planeDet (deriv trefoilPlaneCurve s) (deriv trefoilPlaneCurve t) < 0
  rw [planeDet_deriv_trefoilPlaneCurve, TrefoilProjection.det_over_under h0 ho hk]
  norm_num

/-- The plane diagram of the left trefoil has writhe `-3`: three crossings, all negative. -/
theorem writhe_trefoilPlane_eq : trefoilPlane.writhe = -3 := by
  rw [PlaneDiagram.writhe_eq_sum, Finset.sum_congr rfl fun p hp =>
    localWrithe_trefoilPlane_eq ((Set.Finite.mem_toFinset _).1 hp), Finset.sum_const,
    ← PlaneDiagram.crossingNumber_eq_card, trefoilPlane_crossingNumber]
  rfl

end Example

end Diagram
