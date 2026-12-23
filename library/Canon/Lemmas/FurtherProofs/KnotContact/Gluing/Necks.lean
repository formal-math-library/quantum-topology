/-
Cylinders between pieces that are glued.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Nest

/-!
# Necks

Two pieces can be glued when the outer one tends at a puncture to a translate of a cylinder and the
inner one tends at infinity to a translate of the same cylinder.

## Main definitions

* `KnotContact.Gluing.IsConicMap L V κ`: maps like the cylinders over chords.
* `KnotContact.Gluing.HasNecks P₀ P x V a a' r C ε`: the pieces `P i` fit to `P₀` at the points `x i`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

/-- The map `V` of the half plane without the origin multiplies the covectors by `t ^ κ` when the point
is multiplied by `t`. -/
structure IsConicMap (L : Set Phase) (V : ℂ → Phase) (κ : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ V (upperHalf \ {0})
  fibre_ne_zero : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0
  boundary : ∀ s : ℝ, s ≠ 0 → V s ∈ L
  map_mul : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ κ) (V z)

variable {ι U Q : Type*} {U' Q' : ι → Type*}

/-- The piece `P₀` tends at the point `x i` to `a i` times the map `V i`, and the piece `P i` tends at
infinity to `a' i` times the same map, both with the exponent `ε`. -/
structure HasNecks (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i)) (x : ι → ℝ) (V : ι → ℂ → Phase)
    (a a' : ι → ℝ) (r C ε : ℝ) : Prop where
  pos : ∀ i, 0 < a i ∧ 0 < a' i
  outer : ∀ i, ∀ z ∈ upperHalf, z ≠ x i → ‖z - x i‖ < r →
    jetDist ‖z - x i‖ (fun y => scaleFibre (a i) (V i (y - x i))) P₀.map z ≤ C * ‖z - x i‖ ^ ε
  inner : ∀ i, ∀ z ∈ upperHalf, C < ‖z‖ →
    jetDist ‖z‖ (fun y => scaleFibre (a' i) (V i y)) (P i).map z ≤ C * ‖z‖ ^ (-ε)

end KnotContact.Gluing

end
