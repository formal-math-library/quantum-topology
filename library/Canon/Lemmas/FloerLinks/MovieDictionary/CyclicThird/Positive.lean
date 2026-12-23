/-
Triangles of third moves with three positive crossings.
-/
import Canon.Knot.Movie

/-!
# Positive triangles

The triangle of a third move with a top, a middle and a bottom arc is positive when each of its
three crossings is: the determinant of the velocities of the upper and the lower arc is positive.
The three branches of a positive triangle run into one half plane, so it is not cyclic.  Every
other third move is, up to isotopy of its track, a composite
of positive ones and of moves of the other kinds.

## Main definitions

* `FloerLinks.CyclicThird.IsPositiveSigns`, `FloerLinks.CyclicThird.IsPositiveTriangle`: the
  triangle is positive, by the signs of its crossings.
* `FloerLinks.CyclicThird.IsPositiveStep`: an elementary cobordism of a first or second move, or
  of a third move with a positive triangle.

## Main results

* `FloerLinks.CyclicThird.IsPositiveStep.isReidemeisterStep`.
-/

open scoped Manifold ContDiff
open Diagram (PlaneDiagram planeDet)
open Knot (Frame LinkCobordism MovieStep Link IsTrace vertCylinder TracksFamily)

namespace FloerLinks.CyclicThird

/-- The crossings of top and middle, top and bottom, middle and bottom branch are positive. -/
def IsPositiveSigns (tm tb mb : ℝ) : Prop :=
  0 < tm ∧ 0 < tb ∧ 0 < mb

/-- The triangle of the arcs `i` over `j` over `k` with crossing parameters `x` (top and middle),
`y` (top and bottom) and `z` (middle and bottom) is positive. -/
def IsPositiveTriangle {n : ℕ} (D : PlaneDiagram n) (i j k : Fin n) (x y z : ℝ × ℝ) : Prop :=
  IsPositiveSigns (planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (planeDet (deriv (D j) z.1) (deriv (D k) z.2))

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- `Knot.IsReidemeisterStep` with the triangle of a third move positive in the first diagram. -/
def IsPositiveStep (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
    (s : MovieStep X Y) : Prop :=
  ∃ (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
    (e : Fin F.n ≃ Fin G.n) (D : PlaneDiagram F.n) (c : EuclideanSpace ℝ (Fin 2)) (r t₀ : ℝ),
    IsTrace F G E Φ e ∧ D.IsProjectionOf (Φ 1) ∧ 0 < t₀ ∧ t₀ < 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∃ D' : PlaneDiagram F.n, D'.IsProjectionOf (Φ t)) ↔ t ≠ t₀) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ vertCylinder (Metric.closedBall c r) → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ vertCylinder (Metric.closedBall c r) →
          Φ t i θ ∈ vertCylinder (Metric.closedBall c r))) ∧
    ((∃ i a b u v, F.diagram.AddsKink D c r i a b u v ∨ D.AddsKink F.diagram c r i a b u v) ∨
      (∃ i j a b a' b' p q, F.diagram.AddsBigon D c r i j a b a' b' p q ∨
        D.AddsBigon F.diagram c r i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        F.diagram.SlidesTriangle D c r i j k a b a' b' a'' b'' x y z x' y' z' ∧
          IsPositiveTriangle F.diagram i j k x y z) ∧
    TracksFamily F G Φ e s

/-- A positive step is a Reidemeister step. -/
theorem IsPositiveStep.isReidemeisterStep {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} {s : MovieStep X Y} (h : IsPositiveStep F G E s) :
    Knot.IsReidemeisterStep F G E s := by
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, h0, h1, hgen, hdisc, hkind, ht⟩ := h
  exact ⟨Φ, e, D, c, r, t₀, htr, hD, h0, h1, hgen, hdisc,
    hkind.imp_right (Or.imp_right
      fun ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hs, _⟩ =>
        ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hs⟩), ht⟩

end FloerLinks.CyclicThird
