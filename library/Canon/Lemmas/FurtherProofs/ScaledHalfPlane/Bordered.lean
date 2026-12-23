/-
Cauchy-Riemann operators on marked half planes with added unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Multiplier
import Mathlib.Data.Finsupp.SMul

/-!
# Bordered operators

An operator on a marked half plane is made square by finitely many added unknowns, each with a
right-hand side, and finitely many added equations, each a sum of linear functions of values.  Such
operators are compared on parts of the half plane, and moved by real affine maps, so that one can be
put into another at a small scale.

## Main definitions

* `ScaledHalfPlane.BorderedOperator`, `ScaledHalfPlane.BorderedOperator.IsInvertible`.
* `ScaledHalfPlane.BorderedOperator.IsAdmissible N C`: the operators that occur, with their bounds.
* `ScaledHalfPlane.BorderedOperator.placed P x r m`: the operator `P` at the scale `r` about `x`.
* `ScaledHalfPlane.BorderedOperator.IsNear P R O κ η`: on `O` the operators agree up to `η`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- A Cauchy-Riemann operator on a marked half plane with unknowns indexed by `U` and equations indexed
by `Q` added. -/
structure BorderedOperator (d : ℕ) (U Q : Type*) where
  /-- The marked points. -/
  marks : Finset ℂ
  /-- The weight. -/
  weight : ℂ → ℝ
  /-- The boundary condition. -/
  boundary : ℝ → Submodule ℝ (Fin d → ℂ)
  /-- The term of order zero. -/
  term : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ
  /-- The right-hand sides of the added unknowns. -/
  vector : U → ℂ → Fin d → ℂ
  /-- The added equations. -/
  form : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)

namespace BorderedOperator

variable {d : ℕ} {U Q U' Q' : Type*}

/-- The operator with its border is bijective and its inverse is bounded by `M`. -/
def IsInvertible [Fintype U] [Fintype Q] (P : BorderedOperator d U Q) (M : ℝ) : Prop :=
  ∃ e : (sections P.marks P.weight P.boundary × (U → ℝ)) ≃L[ℝ]
      Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ),
    ‖(e.symm : Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) →L[ℝ]
      sections P.marks P.weight P.boundary × (U → ℝ))‖ ≤ M ∧
    (∀ x, (e x).1 =ᵐ[area P.marks P.weight] fun z =>
      operator P.marks P.weight P.boundary P.term x.1 z +
        scale P.marks z • ∑ j, x.2 j • P.vector j z) ∧
    ∀ v, IsTest P.marks P.boundary v → ∀ ξ : sections P.marks P.weight P.boundary,
      ξ =ᵐ[area P.marks P.weight] jet P.marks v →
        ∀ y i, (e (ξ, y)).2 i = (P.form i).sum fun z ℓ => ℓ (v z)

/-- There are at most `N` marked points, the term of order zero is continuous and bounded by `C` at the
scale, and so are the weight, the added right-hand sides and the added equations, which read values off
the marked points. -/
structure IsAdmissible (P : BorderedOperator d U Q) (N : ℕ) (C : ℝ) : Prop where
  isMarking : IsMarking P.marks
  card_le : P.marks.card ≤ N
  isWeight : IsWeight P.marks C P.weight
  continuousOn_term : ContinuousOn P.term (upperHalf \ P.marks)
  norm_term_le : ∀ z ∈ upperHalf \ P.marks, scale P.marks z * ‖P.term z‖ ≤ C
  continuousOn_vector : ∀ j, ContinuousOn (P.vector j) (upperHalf \ P.marks)
  eLpNorm_vector_le : ∀ j, eLpNorm (fun z => scale P.marks z • P.vector j z) 4
    (area P.marks P.weight) ≤ ENNReal.ofReal C
  form_mem : ∀ i, ∀ z ∈ (P.form i).support, z ∈ upperHalf \ P.marks
  sum_form_le : ∀ i, ((P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ C

/-- The operator in the coordinate `(z - x) / r`, with the weight divided by `m`. -/
def placed (P : BorderedOperator d U Q) (x r m : ℝ) : BorderedOperator d U Q where
  marks := P.marks.image fun a => r * a + x
  weight z := m⁻¹ * P.weight ((z - x) / r)
  boundary s := P.boundary ((s - x) / r)
  term z := (r : ℂ)⁻¹ • P.term ((z - x) / r)
  vector j z := (m * r⁻¹) • P.vector j ((z - x) / r)
  form i := m⁻¹ • (P.form i).mapDomain fun a : ℂ => r * a + x

/-- On the part `O` of the half plane the scales and weights of the two operators are comparable, and a
field of linear maps within `η` of the identity carries the first boundary condition to the second one
and the first operator to the second one up to `η`. -/
def IsNear (P : BorderedOperator d U Q) (R : BorderedOperator d U' Q') (O : Set ℂ) (κ η : ℝ) : Prop :=
  (∀ z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ), scale P.marks z ≤ κ * scale R.marks z ∧
      scale R.marks z ≤ κ * scale P.marks z ∧ R.weight z ≤ κ * P.weight z ∧
      P.weight z ≤ κ * R.weight z) ∧
    ∃ G : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ,
      ContDiffOn ℝ ∞ G ((O ∩ upperHalf) \ P.marks) ∧
      (∀ s : ℝ, (s : ℂ) ∈ O \ P.marks → (P.boundary s).map (G s).toLinearMap = R.boundary s) ∧
      ∀ z ∈ (O ∩ upperHalf) \ P.marks, ‖G z - .id ℝ _‖ ≤ η ∧
        scale P.marks z * ‖fderivWithin ℝ G upperHalf z‖ ≤ η ∧
        scale P.marks z * ‖R.term z - P.term z‖ ≤ η

end BorderedOperator

end ScaledHalfPlane

end
