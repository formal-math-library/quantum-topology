import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# The tripod on the circle

A closed Jacobi diagram with one internal vertex: a trivalent vertex whose three edges end at
three points of the Wilson loop. It has three external vertices (legs) and one internal vertex.
-/

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

/-- The skeleton of closed diagrams: one circle, the Wilson loop, and no arcs. -/
abbrev WilsonLoop : TangleSkeleton := (TangleSkeleton.twist 0).withCircles 1

/-- The one component of the skeleton `WilsonLoop`. -/
abbrev WilsonLoop.circle : Fin WilsonLoop.circles ⊕ Fin WilsonLoop.arcs :=
  .inl ⟨0, Nat.one_pos⟩

/-- The skeleton `WilsonLoop` has no component besides its circle. -/
theorem WilsonLoop.eq_circle (j : Fin WilsonLoop.circles ⊕ Fin WilsonLoop.arcs) :
    j = WilsonLoop.circle := by
  rcases j with ⟨i, hi⟩ | i
  · obtain rfl : i = 0 := by change i < 1 at hi; omega
    rfl
  · exact i.elim0

/-- The pairing of the tripod on the circle: slot `k` of the vertex `0` is joined to the foot at
position `k` of the Wilson loop. -/
def circleTripodPair : HalfEdge WilsonLoop Empty → HalfEdge WilsonLoop Empty
  | .inner 0 k => .foot WilsonLoop.circle k.1
  | .foot _ 0 => .inner 0 0
  | .foot _ 1 => .inner 0 1
  | .foot _ 2 => .inner 0 2
  | e => e

/-- The tripod on the circle: one trivalent vertex joined to three points of the Wilson loop. -/
def circleTripod : JacobiDiagram WilsonLoop Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .foot WilsonLoop.circle 0,
    .foot WilsonLoop.circle 1, .foot WilsonLoop.circle 2}
  pair := circleTripodPair
  pair_pair e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | t⟩
    · fin_cases k <;> rfl
    · rfl
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; rfl
  pair_eq_self e := by
    rcases e with ⟨_ | v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | t⟩
    · fin_cases k <;> simp [circleTripodPair]
    · simp [circleTripodPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; simp [circleTripodPair]
  inner_mem := by rintro (_ | v) k k' h <;> fin_cases k' <;> simp_all

end JacobiDiagram
