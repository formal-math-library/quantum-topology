/-
Knots near a round circle, given by strands in its normal planes.
-/
import Canon.Braid.Closure
import Canon.KnotContact.Conormal
import Canon.Lemmas.Braid.ConfLoop

/-!
# Thin knots

Strands that wind around the unit circle, shrunk to the circle by a small factor, form a thin knot.
The strands are *wavy* when at finitely many angles, equally spaced, all of them are parallel to the
circle, and between these angles all distances of two strands, and all widths of the knot across the
axis, alternately shrink and grow.  Then the chords of the thin knot lie at these angles: a short
one from each strand to each other one, and a long one from each strand to each strand on the other
side.  They are *sliced* when moreover they are in general position there.

## Main definitions

* `KnotContact.Thin.IsKnot r z ε K`: the knot `K` follows the strands, shrunk by `ε`.
* `KnotContact.Thin.IsWavy m ρ r z`, `KnotContact.Thin.IsSliced m ρ r z`: wavy and sliced strands.
* `KnotContact.Thin.ripple`: makes strands sliced by small waves.
* `KnotContact.Thin.ChordName n m`: names for the chords.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

open Braid Braid.ClosedBraid

variable {n : ℕ}

/-- The point of the strand `i` at the angle `θ`, when the strands are shrunk by `ε` to the unit
circle. -/
def point (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (θ : ℝ) : Space :=
  cyl (1 + ε * r i θ, ε * z i θ) θ

/-- The knot `K` follows the strands, shrunk by `ε`, at constant angular speed. -/
def IsKnot (r z : Fin n → ℝ → ℝ) (ε : ℝ) (K : SpaceKnot) : Prop :=
  ∃ i, ∀ t, K 0 t = point r z ε i (n * t)

/-- The function `f` of the angle has nondegenerate maxima at the even multiples of `π / (2 m)` and
nondegenerate minima at the odd ones, and its derivative vanishes nowhere else. -/
structure IsWave (m : ℕ) (f : ℝ → ℝ) : Prop where
  deriv_mul_neg : ∀ θ, Real.sin (2 * m * θ) ≠ 0 → deriv f θ * Real.sin (2 * m * θ) < 0
  deriv_deriv_mul_neg : ∀ θ, Real.sin (2 * m * θ) = 0 →
    deriv (deriv f) θ * Real.cos (2 * m * θ) < 0

/-- No two strands have the same height at the angle `θ`, and no three lie on a line. -/
structure IsGeneralAt (r z : Fin n → ℝ → ℝ) (θ : ℝ) : Prop where
  injective : Function.Injective fun i => z i θ
  line : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
    (r j θ - r i θ) * (z k θ - z i θ) ≠ (r k θ - r i θ) * (z j θ - z i θ)

/-- At the multiples of `π / (2 m)` the strands are parallel to the circle, and between them all
distances and widths alternately shrink and grow. -/
structure IsWavy (m : ℕ) (ρ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) : Prop
    extends IsConfLoop ρ r z where
  deriv_r : ∀ i θ, Real.sin (2 * m * θ) = 0 → deriv (r i) θ = 0
  deriv_z : ∀ i θ, Real.sin (2 * m * θ) = 0 → deriv (z i) θ = 0
  distance : ∀ i j, i ≠ j → IsWave m fun θ => (r i θ - r j θ) ^ 2 + (z i θ - z j θ) ^ 2
  width : ∀ i j, IsWave m fun θ => r i θ + r j (θ + Real.pi)

/-- Wavy strands that are in general position at the multiples of `π / (2 m)`. -/
structure IsSliced (m : ℕ) (ρ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) : Prop
    extends IsWavy m ρ r z where
  general : ∀ θ, Real.sin (2 * m * θ) = 0 → IsGeneralAt r z θ

/-- The functions `f` of the angle with small waves: the angle is slowed down at the multiples of
`π / (2 m)`, then the functions are multiplied by `1 + (a / m) cos (2 m θ)`, and
`(b / m) cos (2 m θ)` is added. -/
def ripple (m : ℕ) (a b : ℝ) (f : Fin n → ℝ → ℝ) (i : Fin n) (θ : ℝ) : ℝ :=
  b / m * Real.cos (2 * m * θ) +
    (1 + a / m * Real.cos (2 * m * θ)) * f i (θ - Real.sin (4 * m * θ) / (4 * m))

/-- The names of the chords of a thin knot: at the angle `k π / (2 m)`, short ones from the strand
`i` to the strand `j`, and long ones to the strand `j` on the other side of the axis. -/
inductive ChordName (n m : ℕ) where
  /-- A short chord. -/
  | short (k : Fin (4 * m)) (p : {p : Fin n × Fin n // p.1 ≠ p.2})
  /-- A long chord. -/
  | long (k : Fin (4 * m)) (i j : Fin n)

namespace ChordName

variable {m : ℕ}

/-- The point where the chord begins. -/
def start (r z : Fin n → ℝ → ℝ) (ε : ℝ) : ChordName n m → Space
  | short k p => point r z ε p.1.1 (k * (Real.pi / (2 * m)))
  | long k i _ => point r z ε i (k * (Real.pi / (2 * m)))

/-- The point where the chord ends. -/
def finish (r z : Fin n → ℝ → ℝ) (ε : ℝ) : ChordName n m → Space
  | short k p => point r z ε p.1.2 (k * (Real.pi / (2 * m)))
  | long k _ j => point r z ε j (k * (Real.pi / (2 * m)) + Real.pi)

/-- The degree of the chord: the chords at the even angles are maxima. -/
def degree : ChordName n m → ℕ
  | short k _ => if Even (k : ℕ) then 1 else 0
  | long k _ _ => if Even (k : ℕ) then 2 else 1

end ChordName

end KnotContact.Thin
