import Canon.Lemmas.ClassicalLanglands.TopForm.TransposeCoordinates
import Canon.Lemmas.ClassicalLanglands.TopForm.FrameEquiv

/-!
# Transposes on the multiples of an invariant form

Let `θ` be a vector field and `ω` a top form with `L_θ ω = 0`, such as `d/dx` and `dx` on the
affine line. On the multiples of `ω` the transpose is the formal adjoint: the operator `a θⁿ` sends
`f ω` to `(-θ)ⁿ(a f) ω`.

## Main results

* `FurtherNotions.FormalAdjoint.transpose_mul_pow_apply`
* `FurtherNotions.FormalAdjoint.transpose_chart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry MulOpposite
  ClassicalLanglands

namespace FurtherNotions.FormalAdjoint

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- The transpose of a function multiplies a form. -/
theorem transpose_mulOn_apply (a : Γ(X.left, U)) (η : TopForm X U) :
    (transpose X U (mulOn X U a)).unop.1 ⟨U, le_rfl⟩ η = a • η := by
  rw [transpose_mulOn]
  change restrictSections X le_rfl a • η = _
  rw [restrictSections_self]

/-- The transpose of a product acts by the transpose of the first factor, then of the second. -/
theorem transpose_mul_apply (P Q : differentialOperatorsOn X U) (η : TopForm X U) :
    (transpose X U (P * Q)).unop.1 ⟨U, le_rfl⟩ η =
      (transpose X U Q).unop.1 ⟨U, le_rfl⟩ ((transpose X U P).unop.1 ⟨U, le_rfl⟩ η) := by
  have e : transpose X U (P * Q) = transpose X U P * transpose X U Q := map_mul _ P Q
  rw [e, formOperators_unop_mul_apply]

/-- In coordinates the transpose of `a ∂ᵢ` sends `f` to `-∂ᵢ(a f)`. -/
theorem transpose_chart {W : X.left.Opens} (hW : IsAffineOpen W) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n) (i : Fin n)
    (a : Γ(X.left, W)) (η : TopForm X W) :
    formCoordEquiv hW c hn le_rfl
        ((transpose X W (mulOn X W a * (coordinateField hW c le_rfl i).1)).unop.1 ⟨W, le_rfl⟩ η) =
      -c.deriv i (a * formCoordEquiv hW c hn le_rfl η) := by
  rw [transpose_mul_apply, transpose_mulOn_apply, transpose_vectorField]
  refine (formCoord_neg_lieDerivative hW c hn ⟨W, le_rfl⟩ i (a • η)).trans (congrArg Neg.neg ?_)
  exact (differentialFrameOn_op_apply X hW c i _).trans
    (congrArg (c.deriv i) (formCoord_smul hW c hn le_rfl a η))

variable {θ : vectorFields X U} {ω : TopForm X U} (hω : TopForm.lieDerivative θ ω = 0)

include hω

omit [CharZero k] [Smooth X.hom] in
/-- The Lie derivative of a multiple of an invariant form. -/
theorem formLieOn_smul (f : Γ(X.left, U)) :
    (formLieOn X θ).1 ⟨U, le_rfl⟩ (f • ω) = vectorFieldApply θ f • ω := by
  refine (TopForm.lieDerivative_smul θ f ω).trans ?_
  rw [hω, smul_zero]
  simp

/-- The transpose of `θ` sends `f ω` to `-θ(f) ω`. -/
theorem transpose_field_smul (f : Γ(X.left, U)) :
    (transpose X U θ.1).unop.1 ⟨U, le_rfl⟩ (f • ω) = -vectorFieldApply θ f • ω := by
  rw [transpose_vectorField, formOperators_unop_op_neg_apply, neg_smul, formLieOn_smul hω]

/-- The transpose of `a θⁿ` sends `f ω` to `(-θ)ⁿ(a f) ω`. -/
theorem transpose_mul_pow_apply (n : ℕ) (a f : Γ(X.left, U)) :
    (transpose X U (mulOn X U a * θ.1 ^ n)).unop.1 ⟨U, le_rfl⟩ (f • ω) =
      ((-vectorFieldApply θ) ^ n) (a * f) • ω := by
  rw [transpose_mul_apply, transpose_mulOn_apply, ← mul_smul]
  generalize a * f = g
  induction n generalizing g with
  | zero =>
    have e : transpose X U (θ.1 ^ 0) = 1 := by rw [pow_zero, map_one]
    rw [e, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', transpose_mul_apply, transpose_field_smul hω, ih, pow_succ]
    rfl

variable {x : Γ(X.left, U)} (hx : vectorFieldApply θ x = 1)

include hx

/-- If `θ x = 1` then the transpose of `x θ` changes the sign of `ω`. -/
theorem transpose_mul_field : (transpose X U (mulOn X U x * θ.1)).unop.1 ⟨U, le_rfl⟩ ω = -ω := by
  rw [transpose_mul_apply, transpose_mulOn_apply, transpose_field_smul hω, hx, neg_smul, one_smul]

omit hx in
/-- The transpose of `θ x` kills `ω`. -/
theorem transpose_field_mul (x : Γ(X.left, U)) :
    (transpose X U (θ.1 * mulOn X U x)).unop.1 ⟨U, le_rfl⟩ ω = 0 := by
  have h := transpose_field_smul hω 1
  have h1 := vectorFieldApply_mul θ 1 1
  simp only [mul_one, one_mul] at h1
  rw [one_smul, left_eq_add.1 h1, neg_zero, zero_smul] at h
  rw [transpose_mul_apply, h, map_zero]

/-- The transpose is no homomorphism for the product in the given order. -/
theorem not_exists_hom (h : ω ≠ 0) :
    ¬ ∃ F : differentialOperatorsOn X U →* formOperatorsOn X U,
      ∀ P, F P = (transpose X U P).unop := by
  rintro ⟨F, hF⟩
  have e : (transpose X U (mulOn X U x * θ.1)).unop =
      (transpose X U (θ.1 * mulOn X U x)).unop := by
    rw [← hF, map_mul, hF, hF, map_mul, unop_mul]
  have h₁ := transpose_mul_field hω hx
  rw [e, transpose_field_mul hω x] at h₁
  exact h (neg_eq_zero.1 h₁.symm)

/-- The transpose of `θ` is not its Lie derivative. -/
theorem transpose_ne_formLieOn (h : ω ≠ 0) : (transpose X U θ.1).unop ≠ formLieOn X θ := by
  intro e
  have h₁ := transpose_field_smul hω x
  rw [e, formLieOn_smul hω, hx, neg_smul, one_smul] at h₁
  have h₂ : (2 : k) • ω = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h₁
  exact h ((smul_eq_zero.1 h₂).resolve_left two_ne_zero)

end FurtherNotions.FormalAdjoint
