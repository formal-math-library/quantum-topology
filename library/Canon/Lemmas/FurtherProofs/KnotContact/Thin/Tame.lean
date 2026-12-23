/-
Bounds for wavy strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Strands

/-!
# Bounds for wavy strands

How much wavy strands have to be shrunk depends on a few bounds only.  So what holds for small thin
knots holds for all strands with given bounds at once, and along paths of strands.

## Main definitions

* `KnotContact.Thin.IsSteep m C ρ r z`: wavy strands with the bound `C`.
* `KnotContact.Thin.IsTame m C ρ r z`: sliced strands with the bound `C`.
-/

noncomputable section

namespace KnotContact.Thin

/-- Wavy strands with the bound `C`: for their sizes, slopes and curvatures, and for how steep the
waves are between the slices. -/
structure IsSteep {n : ℕ} (m : ℕ) (C : ℝ) (ρ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) : Prop
    extends IsWavy m ρ r z where
  protected abs_le : ∀ i θ, |r i θ| ≤ C ∧ |z i θ| ≤ C
  abs_deriv_le : ∀ i θ, |deriv (r i) θ| ≤ C * |Real.sin (2 * m * θ)| ∧
    |deriv (z i) θ| ≤ C * |Real.sin (2 * m * θ)|
  abs_deriv_deriv_le : ∀ i θ, |deriv (deriv (r i)) θ| ≤ C ∧ |deriv (deriv (z i)) θ| ≤ C
  le_deriv_distance : ∀ i j θ, i ≠ j → |Real.sin (2 * m * θ)| ≤
    C * |deriv (fun θ => (r i θ - r j θ) ^ 2 + (z i θ - z j θ) ^ 2) θ|
  le_deriv_width : ∀ i j θ, |Real.sin (2 * m * θ)| ≤
    C * |deriv (fun θ => r i θ + r j (θ + Real.pi)) θ|

/-- Sliced strands with the bound `C`, also for how far the heights are apart at the slices. -/
structure IsTame {n : ℕ} (m : ℕ) (C : ℝ) (ρ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) : Prop
    extends IsSteep m C ρ r z, IsSliced m ρ r z where
  le_height : ∀ i j θ, i ≠ j → Real.sin (2 * m * θ) = 0 → 1 ≤ C * |z i θ - z j θ|

end KnotContact.Thin
