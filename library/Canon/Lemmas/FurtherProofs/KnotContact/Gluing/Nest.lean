/-
Pieces put into another one at small scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece

/-!
# Nests

Pieces are put into half discs about some of the punctures of a first piece, at small scales.  The map
that arises is the first one outside these half discs, a scaled copy of the others near their own
punctures, and near both in between.

## Main definitions

* `KnotContact.Gluing.IsNest P₀ P x r C`: the pieces `P i` fit into the half discs of radius `r` about
  the punctures `x i` of `P₀`.
* `KnotContact.Gluing.IsGluedMap L P₀ P x lam c r C Λ η δ T u`: the map `u` is glued from them.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target relDist)
open ScaledHalfPlane (scale)

variable {ι U Q : Type*} [Fintype ι] [DecidableEq U] {U' Q' : ι → Type*} [∀ i, DecidableEq (U' i)]

/-- In the half discs of radius `r` about the points `x i` the piece `P₀` has no other marked point, no
equation reads values, and the motions are real affine; the pieces `P i` live within the distance
`C` from the origin. -/
structure IsNest (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i)) (x : ι → ℝ) (r C : ℝ) : Prop where
  mem : ∀ i, (x i : ℂ) ∈ P₀.marks
  injective : Function.Injective x
  abs_le : ∀ i, |x i| ≤ C
  apart : ∀ i, ∀ a ∈ P₀.marks, a ≠ x i → 3 * r ≤ ‖a - x i‖
  part_eq_zero : ∀ i, ∀ z : ℂ, ‖z - x i‖ ≤ r → P₀.motion.part z = 0
  affine : ∀ i q, P₀.motion.IsSmall q → ∃ b c : ℝ, 0 < c ∧
    ∀ z ∈ upperHalf, ‖z - x i‖ ≤ r → P₀.motion.map q z = b + c * (z - x i)
  le_form : ∀ i j, ∀ z ∈ (P₀.form j).support, r ≤ ‖z - x i‖
  norm_le_marks : ∀ i, ∀ a ∈ (P i).marks, ‖a‖ ≤ C
  part_eq_zero_top : ∀ i z, C ≤ ‖z‖ → (P i).motion.part z = 0
  map_eq : ∀ i q, (P i).motion.IsSmall q → ∀ z, C ≤ ‖z‖ → (P i).motion.map q z = z
  form_le : ∀ i j, ∀ z ∈ ((P i).form j).support, ‖z‖ ≤ C

/-- The map `u` for the target `T` is `P₀` away from the points `x i` and `P i`, with its covectors
multiplied by `c i`, at the scale `lam i` about `x i`; up to the factor `exp Λ` beyond the half circle
of radius `√(lam i)` it is within `η` of each of them. -/
structure IsGluedMap (L : Set Phase) (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
    (x lam c : ι → ℝ) (r C Λ η δ : ℝ) (T : Target) (u : ℂ → Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u (upperHalf \ (P₀.glue P x lam δ T u).marks)
  boundary : ∀ s : ℝ, (s : ℂ) ∉ (P₀.glue P x lam δ T u).marks → u s ∈ L
  eq_outer : ∀ z : ℂ, (∀ i, r ≤ ‖z - x i‖) → u z = P₀.map z
  eq_inner : ∀ i z, ‖z‖ ≤ C → u (x i + lam i * z) = scaleFibre (c i) ((P i).map z)
  outer : ∀ z ∈ upperHalf \ P₀.marks, (∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) →
    jetDist (scale P₀.marks z) P₀.map u z ≤ η
  agree_outer : AgreeAlong P₀.target T P₀.map
    {z ∈ upperHalf \ P₀.marks | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖}
  inner : ∀ i, ∀ z ∈ upperHalf \ (P i).marks, √(lam i) * ‖z‖ < Real.exp Λ →
    jetDist (scale (P i).marks z) (P i).map (fun z => scaleFibre (c i)⁻¹ (u (x i + lam i * z))) z ≤ η
  agree_inner : ∀ i, AgreeAlong (P i).target (T.scale (c i)) (P i).map
    {z ∈ upperHalf \ (P i).marks | √(lam i) * ‖z‖ < Real.exp Λ}

end KnotContact.Gluing

end
