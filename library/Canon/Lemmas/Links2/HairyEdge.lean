import Canon.Jacobi.Diagram
import Mathlib.Data.Fin.Tuple.Basic

/-!
# An edge with hairs

A path of `n` trivalent vertices joins two legs, and every vertex carries one more leg, a hair. So
the edge between the two legs is cut into `n + 1` pieces.

## Main definitions

* `Jacobi.HairyEdge.graph n`: the edge with `n` hairs, a uni-trivalent graph.
-/

namespace Jacobi.HairyEdge

variable {n : ℕ}

/-- The half-edges of the edge with `n` hairs. Its legs are the two ends `false` and `true` and the
hairs. -/
abbrev Half (n : ℕ) : Type := HalfEdge (Fin n) (Bool ⊕ Fin n)

/-- The first half of each piece of the edge, from the end `false` to the end `true`. -/
def start : Fin (n + 1) → Half n :=
  Fin.cases (Sum.inr (Sum.inl false)) fun v => Sum.inl (v, 1)

/-- The second half of each piece. -/
def stop : Fin (n + 1) → Half n :=
  Fin.lastCases (Sum.inr (Sum.inl true)) fun v => Sum.inl (v, 2)

/-- The last piece stops at the end `true`. -/
@[simp]
theorem stop_last : stop (Fin.last n) = Sum.inr (Sum.inl true) :=
  Fin.lastCases_last

/-- The piece before the vertex `v` stops there. -/
@[simp]
theorem stop_castSucc (v : Fin n) : stop v.castSucc = Sum.inl (v, 2) :=
  Fin.lastCases_castSucc v

/-- No first half is a second half. -/
theorem start_ne_stop (p q : Fin (n + 1)) : start p ≠ stop q := by
  cases p using Fin.cases <;> cases q using Fin.lastCases <;> simp [start]

/-- The other half of each edge: the hair `v` is joined to the vertex `v`, and the two halves of a
piece to each other. -/
def other : Half n → Half n
  | Sum.inl (v, 0) => Sum.inr (Sum.inr v)
  | Sum.inl (v, 1) => stop v.succ
  | Sum.inl (v, 2) => start v.castSucc
  | Sum.inr (Sum.inr v) => Sum.inl (v, 0)
  | Sum.inr (Sum.inl false) => stop 0
  | Sum.inr (Sum.inl true) => start (Fin.last n)

/-- The first half of a piece is joined to the second. -/
theorem other_start (p : Fin (n + 1)) : other (start p) = stop p := by
  cases p using Fin.cases <;> rfl

/-- The second half of a piece is joined to the first. -/
theorem other_stop (p : Fin (n + 1)) : other (stop p) = start p := by
  cases p using Fin.lastCases <;> simp [other]

/-- Joining the halves of the edges is an involution. -/
theorem other_other : ∀ x : Half n, other (other x) = x
  | Sum.inl (_, 0) => rfl
  | Sum.inl (v, 1) => other_stop v.succ
  | Sum.inl (v, 2) => (other_start v.castSucc).trans (stop_castSucc v)
  | Sum.inr (Sum.inr _) => rfl
  | Sum.inr (Sum.inl false) => other_stop 0
  | Sum.inr (Sum.inl true) => (other_start (Fin.last n)).trans stop_last

/-- No half of an edge is joined to itself. -/
theorem other_ne : ∀ x : Half n, other x ≠ x
  | Sum.inl (_, 0) => Sum.inr_ne_inl
  | Sum.inl (v, 1) => (start_ne_stop v.succ v.succ).symm
  | Sum.inl (v, 2) => fun h => start_ne_stop v.castSucc v.castSucc (h.trans (stop_castSucc v).symm)
  | Sum.inr (Sum.inr _) => Sum.inl_ne_inr
  | Sum.inr (Sum.inl false) => (start_ne_stop 0 0).symm
  | Sum.inr (Sum.inl true) => fun h =>
    start_ne_stop (Fin.last n) (Fin.last n) (h.trans stop_last.symm)

/-- **The edge with `n` hairs**: the vertices `0, …, n - 1` stand in this order on the edge from the
end `false` to the end `true`, and the vertex `v` is joined to the hair `v`. The cyclic order at a
vertex is: the hair, the way to the end `true`, the way to the end `false`. -/
def graph (n : ℕ) : Diagram (Fin n) (Bool ⊕ Fin n) where
  pair := Function.Involutive.toPerm other other_other
  pair_pair := other_other
  pair_ne := other_ne

end Jacobi.HairyEdge
