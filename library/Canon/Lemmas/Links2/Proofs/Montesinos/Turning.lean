import Canon.Bridge.Proofs.Montesinos.Classification.Values
import Canon.Published2.Hyperbolic.CrossingAngle
import Canon.Published2.Orbifold.EulerNumber

/-!
# Turning numbers of chains of chords

The proof of the classification of Montesinos links follows a chain of chords of a line, and
measures how far each chord turns.  The turning of two crossing chords is the angle of the two
hyperbolic geodesics with the same end points, in units of `π`.  A closed chain turns at most by a
number `excess`, which is minus the Euler number of the sphere with cone points.  For the list of
fractions that describes the link this number is `hyperbolicExcess`.

## Main results

* `Published2.Links.Montesinos.crossingAngle_eq`: the angle.
* `Published2.Links.Montesinos.excess_eq`, `Published2.Links.Montesinos.hyperbolicExcess_eq`: the
  Euler number.
-/

open Real

namespace Published2.Links.Montesinos

/-- **The angles of crossing chords agree.**  For crossing chords `x < x' < y < y'` the official
angle of the geodesics is `π` times the number `Montesinos.Turning.angle`. -/
theorem crossingAngle_eq {x y x' y' : ℝ} (h₁ : x < x') (h₂ : x' < y) (h₃ : y < y') :
    Hyperbolic.crossingAngle x y x' y' = π * _root_.Montesinos.Turning.angle x y x' y' := by
  have hA : 0 < (x' - x) * (y' - y) := mul_pos (sub_pos.2 h₁) (sub_pos.2 h₃)
  have hC : 0 < (y - x') * (y' - x) := mul_pos (sub_pos.2 h₂) (by linarith)
  have hr : 0 ≤ _root_.Montesinos.Turning.ratio x y x' y' := (div_pos hA hC).le
  rw [Hyperbolic.crossingAngle, _root_.Montesinos.Turning.angle, arctan_eq_arcsin, sq_sqrt hr,
    ← sqrt_div hr, _root_.Montesinos.Turning.ratio]
  have h : (x' - x) * (y' - y) / ((y - x') * (y' - x)) /
      (1 + (x' - x) * (y' - y) / ((y - x') * (y' - x))) =
        (x' - x) * (y' - y) / ((y - x) * (y' - x')) := by
    rw [one_add_div hC.ne', div_div_div_cancel_right₀ hC.ne']
    congr 1
    ring
  rw [h]
  field_simp

/-- **The excess is minus the Euler number** of the 2-sphere with cone points of the orders
`α 0, …, α (n - 1)`, for all numbers `n` and `α j`. -/
theorem excess_eq (n : ℕ) (α : ℕ → ℕ) : _root_.Montesinos.Turning.excess n α =
    -(Orbifold.eulerNumber 2 0 ((Multiset.range n).map α) : ℚ) := by
  have h : (((Multiset.range n).map α).map fun m : ℕ => 1 - 1 / (m : ℚ)).sum =
      ∑ j ∈ Finset.range n, (1 - 1 / (α j : ℚ)) :=
    congrArg Multiset.sum (Multiset.map_map _ _ _)
  rw [_root_.Montesinos.Turning.excess, Orbifold.eulerNumber, h]
  push_cast
  simp

/-- **The excess of a list of fractions is minus the Euler number** of the 2-sphere whose cone
points have the denominators as orders, for all lists. -/
theorem hyperbolicExcess_eq (r : List ℚ) : _root_.Montesinos.hyperbolicExcess r =
    -(Orbifold.eulerNumber 2 0 (r.map Rat.den) : ℚ) := by
  have h : (((r.map Rat.den : List ℕ) : Multiset ℕ).map fun m : ℕ => 1 - 1 / (m : ℚ)).sum =
      (r.map fun x => 1 - 1 / (x.den : ℚ)).sum := by
    simp [Function.comp_def]
  rw [_root_.Montesinos.hyperbolicExcess, Orbifold.eulerNumber, h]
  push_cast
  simp [Function.comp_def]

end Published2.Links.Montesinos
