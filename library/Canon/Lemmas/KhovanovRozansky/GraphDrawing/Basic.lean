import Canon.KhovanovRozansky.ClosedGraph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Marked graphs drawn in the disc

The marks and the ends of the wide edges cut a closed marked graph into segments. In a drawing of
the graph in the disc these segments are curves without crossings, and the thin edges at the two
ends of a wide edge have the sides left and right that the graph gives them.

## Main definitions

* `KhovanovRozansky.Segment`: the segments of a marked graph.
* `KhovanovRozansky.IsDrawing`: the drawings of a marked graph in the disc.

This file contains auxiliary definitions only.
-/

open Set Filter Topology

namespace KhovanovRozansky

variable {M : Type} (wide : List (Fin 4 → M)) (arcs : List (M × M))

/-- The segments of a marked graph between its marks and the ends of its wide edges: the arcs, the
wide edges `(k, none)`, and the four segments `(k, some i)` of thin edges between the wide edge `k`
and the marks around it, the mark `x₁` for `i = 0` up to the mark `x₄` for `i = 3`. -/
abbrev Segment : Type :=
  Fin arcs.length ⊕ Fin wide.length × Option (Fin 4)

variable {wide arcs}

/-- The point at which a segment starts. It is a mark, the start `(k, false)` of a wide edge or the
end `(k, true)` of one, where the segments to the marks `x₁` and `x₂` start. -/
def Segment.start : Segment wide arcs → M ⊕ Fin wide.length × Bool
  | .inl k => .inl arcs[k].2
  | .inr (k, none) => .inr (k, false)
  | .inr (k, some i) => if i < 2 then .inr (k, true) else .inl (wide[k] i)

/-- The point at which a segment stops. It is a mark, the end `(k, true)` of a wide edge or the
start `(k, false)` of one, where the segments from the marks `x₃` and `x₄` stop. -/
def Segment.stop : Segment wide arcs → M ⊕ Fin wide.length × Bool
  | .inl k => .inl arcs[k].1
  | .inr (k, none) => .inr (k, true)
  | .inr (k, some i) => if i < 2 then .inl (wide[k] i) else .inr (k, false)

/-- Three curves leave their starting point in certain directions, which follow one another
anticlockwise. -/
def LeaveAnticlockwise (c : Fin 3 → ℝ → ℂ) : Prop :=
  ∃ θ : Fin 3 → ℝ, StrictMono θ ∧ θ 2 < θ 0 + 2 * Real.pi ∧ ∀ i,
    Tendsto (fun t => (c i t - c i 0) / ‖c i t - c i 0‖) (𝓝[>] 0)
      (𝓝 (Complex.exp (θ i * Complex.I)))

variable (wide arcs)

/-- A drawing of a marked graph in the open unit disc: the marks and the ends of the wide edges are
the points `p`, and the segments between them are the curves `γ`, each run through from its start to
its stop. -/
structure IsDrawing (p : M ⊕ Fin wide.length × Bool → ℂ) (γ : Segment wide arcs → ℝ → ℂ) :
    Prop where
  /-- The marks and the ends of the wide edges are different points. -/
  injective : Function.Injective p
  /-- The segments are curves. -/
  continuousOn : ∀ s, ContinuousOn (γ s) (Icc 0 1)
  /-- They lie in the disc. -/
  norm_lt : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ s t‖ < 1
  /-- They start at their starts. -/
  start : ∀ s, γ s 0 = p s.start
  /-- They stop at their stops. -/
  stop : ∀ s, γ s 1 = p s.stop
  /-- They have no crossings and run through no ends of segments. -/
  eq_of_eq : ∀ s s', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ s t = γ s' t' → s' = s ∧ t' = t
  /-- At the end of a wide edge the thin edge to `x₂`, the thin edge to `x₁` and the wide edge
  follow one another anticlockwise, so that `x₁` is on the left. -/
  leaving : ∀ k, LeaveAnticlockwise
    ![γ (.inr (k, some 1)), γ (.inr (k, some 0)), fun t => γ (.inr (k, none)) (1 - t)]
  /-- At the start of a wide edge the wide edge, the thin edge from `x₄` and the thin edge from `x₃`
  follow one another anticlockwise, so that `x₄` is on the left. -/
  entering : ∀ k, LeaveAnticlockwise
    ![γ (.inr (k, none)), fun t => γ (.inr (k, some 3)) (1 - t),
      fun t => γ (.inr (k, some 2)) (1 - t)]

end KhovanovRozansky
