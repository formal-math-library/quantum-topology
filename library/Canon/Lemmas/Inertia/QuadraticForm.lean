/-
Sylvester's law of inertia for real quadratic forms: the eigenvalue counts of the matrix of a form
in any basis are the largest dimensions of subspaces on which the form is definite.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Lemmas.Inertia.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Inertia of the matrix of a real quadratic form

For a quadratic form `Q` on a real vector space with a finite basis `b`, Mathlib's
`QuadraticForm.toMatrix b Q` is the symmetric matrix of `Q` in that basis.

* `QuadraticForm.posInertia_toMatrix`, `QuadraticForm.negInertia_toMatrix`: the numbers of positive
  and of negative eigenvalues of that matrix are Mathlib's `sigPos Q` and `sigNeg Q`, the largest
  dimensions of subspaces on which `Q` is positive, respectively negative, definite.  In
  particular they do not depend on the basis.
* `QuadraticForm.sigPos_zero`, `QuadraticForm.sigNeg_zero`: the zero form has no positive and no
  negative square.
* `QuadraticForm.exists_basis_inertia_iff`: an integer is the difference of the two eigenvalue
  counts in some finite basis, or is zero when there is no finite basis, exactly when it is
  `sigPos Q - sigNeg Q`.
-/

open Module QuadraticMap Matrix

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In coordinates for a basis `b`, a quadratic form is `x ↦ xᵀ A x` for its matrix `A`. -/
theorem apply_eq_dotProduct_toMatrix_mulVec (Q : QuadraticForm ℝ V) (b : Basis ι ℝ V) (v : V) :
    Q v = (b.repr v : ι → ℝ) ⬝ᵥ (Q.toMatrix b) *ᵥ (b.repr v : ι → ℝ) := by
  have h := apply_eq_dotProduct_toMatrix₂_mulVec b b (QuadraticMap.associated Q) v v
  rw [QuadraticMap.associated_eq_self_apply] at h
  simpa [QuadraticForm.toMatrix] using h

/-- The matrix of a real quadratic form in a basis is symmetric. -/
theorem isHermitian_toMatrix (Q : QuadraticForm ℝ V) (b : Basis ι ℝ V) :
    (Q.toMatrix b).IsHermitian := by
  have h := Q.isSymm_toMatrix b
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- **Sylvester's law of inertia**, positive part: in every basis, the number of positive
eigenvalues of the matrix of a real quadratic form is the largest dimension of a subspace on which
the form is positive definite. -/
theorem posInertia_toMatrix (Q : QuadraticForm ℝ V) (b : Basis ι ℝ V) :
    (Q.toMatrix b).posInertia = sigPos Q := by
  have : Module.Finite ℝ V := Module.Finite.of_basis b
  have hB := Q.isHermitian_toMatrix b
  apply le_antisymm
  · obtain ⟨W, hdim, hW⟩ := hB.exists_finrank_eq_posInertia
    rw [← hdim, ← LinearEquiv.finrank_map_eq b.equivFun.symm W]
    apply le_sigPos_of_posDef
    rintro ⟨x, hx⟩ hx0
    obtain ⟨w, hw, rfl⟩ := hx
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hx0 (Subtype.ext (map_zero _))
    have h := hW w hw hw0
    simp only [QuadraticMap.restrict_apply]
    rw [Q.apply_eq_dotProduct_toMatrix_mulVec b]
    have hr : (b.repr ((b.equivFun.symm : (ι → ℝ) →ₗ[ℝ] V) w) : ι → ℝ) = w := by
      rw [LinearEquiv.coe_coe, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [hr]
    exact h
  · obtain ⟨U, hdim, hU⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hdim, ← LinearEquiv.finrank_map_eq b.equivFun U]
    apply hB.finrank_le_posInertia
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : (⟨u, hu⟩ : U) ≠ 0 := by
      intro h0
      apply hne
      have : u = 0 := congrArg Subtype.val h0
      rw [this]
      exact map_zero _
    have h := hU ⟨u, hu⟩ hu0
    simp only [QuadraticMap.restrict_apply] at h
    rw [Q.apply_eq_dotProduct_toMatrix_mulVec b] at h
    simpa using h

/-- **Sylvester's law of inertia**, negative part: in every basis, the number of negative
eigenvalues of the matrix of a real quadratic form is the largest dimension of a subspace on which
the form is negative definite. -/
theorem negInertia_toMatrix (Q : QuadraticForm ℝ V) (b : Basis ι ℝ V) :
    (Q.toMatrix b).negInertia = sigNeg Q := by
  rw [Matrix.negInertia_eq_posInertia_neg, ← sigPos_neg, ← posInertia_toMatrix (-Q) b]
  congr 1
  have h := QuadraticForm.toMatrix_smul b (-1 : ℝ) Q
  have hQ : (-1 : ℝ) • Q = -Q := by
    ext x
    simp
  rw [hQ, neg_one_smul] at h
  exact h.symm

/-- The zero quadratic form has no positive squares. -/
theorem sigPos_zero (V : Type*) [AddCommGroup V] [Module ℝ V] :
    sigPos (0 : QuadraticForm ℝ V) = 0 := by
  by_cases hV : Module.Finite ℝ V
  · obtain ⟨U, hU, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (0 : QuadraticForm ℝ V)
    rw [← hU]
    have hsub : Subsingleton U := by
      refine ⟨fun x y => ?_⟩
      by_contra hxy
      have := hpos (x - y) (sub_ne_zero.2 hxy)
      simp at this
    exact Module.finrank_zero_of_subsingleton
  · exact Nat.le_zero.1 ((sigPos_le_finrank _).trans (Module.finrank_of_not_finite hV).le)

/-- The zero quadratic form has no negative squares. -/
theorem sigNeg_zero (V : Type*) [AddCommGroup V] [Module ℝ V] :
    sigNeg (0 : QuadraticForm ℝ V) = 0 := by
  rw [← sigPos_neg, neg_zero, sigPos_zero]

/-- Without a finite basis, Mathlib's `sigPos` and `sigNeg` are both zero. -/
theorem sigPos_eq_zero_and_sigNeg_eq_zero_of_not_finite (Q : QuadraticForm ℝ V)
    (hV : ¬ Module.Finite ℝ V) : sigPos Q = 0 ∧ sigNeg Q = 0 := by
  have h0 := (Module.finrank_of_not_finite hV).le
  refine ⟨Nat.le_zero.1 ((sigPos_le_finrank Q).trans h0), ?_⟩
  rw [← sigPos_neg]
  exact Nat.le_zero.1 ((sigPos_le_finrank (-Q)).trans h0)

/-- An integer is the number of positive eigenvalues minus the number of negative eigenvalues of
the matrix of a real quadratic form `Q` in some finite basis, or is zero when the space has no
finite basis, exactly when it is `sigPos Q - sigNeg Q`. -/
theorem exists_basis_inertia_iff (Q : QuadraticForm ℝ V) (s : ℤ) :
    ((∃ (n : ℕ) (b : Basis (Fin n) ℝ V),
        s = ((Q.toMatrix b).posInertia : ℤ) - ((Q.toMatrix b).negInertia : ℤ)) ∨
      (¬ Module.Finite ℝ V ∧ s = 0)) ↔ s = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  constructor
  · rintro (⟨n, b, rfl⟩ | ⟨hV, rfl⟩)
    · rw [posInertia_toMatrix, negInertia_toMatrix]
    · obtain ⟨hp, hn⟩ := Q.sigPos_eq_zero_and_sigNeg_eq_zero_of_not_finite hV
      rw [hp, hn]
      simp
  · rintro rfl
    by_cases hV : Module.Finite ℝ V
    · exact Or.inl ⟨_, Module.finBasis ℝ V, by rw [posInertia_toMatrix, negInertia_toMatrix]⟩
    · obtain ⟨hp, hn⟩ := Q.sigPos_eq_zero_and_sigNeg_eq_zero_of_not_finite hV
      refine Or.inr ⟨hV, ?_⟩
      rw [hp, hn]
      simp

end QuadraticForm
