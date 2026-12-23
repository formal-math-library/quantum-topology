import Canon.Lemmas.Jacobi.CompletedDiffOpStrut
import Canon.Lemmas.Jacobi.FullSymmetrization
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.FullOpenExamples

/-!
# The symmetrization of the operator of a series of wheels on the strut

A strutless series of wheels whose first terms are `1`, `0` and `c` times the wheel with two
spokes sends the strut to the strut plus `2 c` times the theta graph; the symmetrization map then
gives the chord plus `2 c` times the theta graph beside the skeleton. The theta graph beside the
skeleton does not vanish, so the coefficient `2 c` can be read off. The wheel with two spokes
does not vanish either.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open GradedCompletion OpenGraph

variable {k : Type*} [Field k] [CharZero k] {closed : Unit → Bool}

/-- The wheel with two spokes is not zero: its operator sends the strut to twice the theta
graph. -/
theorem of_wheelGraph_two_ne_zero : of k 2 2 (wheelGraph 2) ≠ 0 := fun h => by
  have h1 := diffOp_wheel_two_strut (R := k)
  rw [h, map_zero, LinearMap.zero_apply] at h1
  have h2 := congrArg (closedPart k) h1
  rw [map_zero, map_nsmul, closedPart_of_theta, ← Nat.cast_smul_eq_nsmul k] at h2
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · norm_num at h3
  · exact cls_theta_ne_zero k h3

/-- The theta graph beside the skeleton does not vanish. -/
theorem of_ofClosed_theta_ne_zero :
    SupportSpace.of k closed (ListedDiagram.ofClosed Unit Diagram.theta) ≠ 0 := fun h =>
  cls_theta_ne_zero k (by
    rw [← SupportSpace.toClosed_of_ofClosed (closed := closed) Diagram.theta, h, map_zero])

/-- The coefficient of the theta graph in a sum of the chord and of a multiple of the theta graph
beside the skeleton is determined. -/
theorem chord_add_smul_theta_inj {a b : k}
    (h : SupportSpace.of k closed (ListedDiagram.manyChords 1) +
        a • SupportSpace.of k closed (ListedDiagram.ofClosed Unit Diagram.theta) =
      SupportSpace.of k closed (ListedDiagram.manyChords 1) +
        b • SupportSpace.of k closed (ListedDiagram.ofClosed Unit Diagram.theta)) :
    a = b := by
  have h1 := add_left_cancel h
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  exact sub_eq_zero.mp (h1.resolve_right of_ofClosed_theta_ne_zero)

/-- The term of degree `d` of a strutless series of wheels, whose first terms are `1`, `0` and
`c` times the wheel with two spokes, applied to the strut and symmetrized: the chord plus `2 c`
times the theta graph in degree one, and zero in the other degrees. -/
theorem symmetrization_component_completedDiffOp_strut (C : strutlessSeries k) (c : k)
    (h0 : component (degreePart k) 0 C.1 = 1) (h1 : component (degreePart k) 1 C.1 = 0)
    (h2 : component (degreePart k) 2 C.1 = c • of k 2 2 (wheelGraph 2))
    (hC : ∀ m, component (degreePart k) m C.1 ∈ wheelsPart k m) (d : ℕ) :
    symmetrization k closed (component (degreePart k) d
        (completedDiffOp k C (Completed.diagram k strut 1 (by simp)))) =
      if d = 1 then SupportSpace.of k closed (ListedDiagram.manyChords 1) +
        (2 * c) • SupportSpace.of k closed (ListedDiagram.ofClosed Unit Diagram.theta)
      else 0 := by
  rw [completedDiffOp_strut C c h0 h1 h2 hC, map_add, map_smul, component_diagram,
    component_diagram]
  split_ifs with hd
  · rw [cls_fin, cls_fin, map_add, map_smul, symmetrization_strut, symmetrization_of_zero,
      of_placed_strut, of_placed_theta]
  · rw [smul_zero, add_zero, map_zero]

end FullOpenSpace

end Jacobi

end
