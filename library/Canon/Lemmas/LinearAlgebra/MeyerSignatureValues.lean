/-
Values of Meyer's signature at shears.
-/
import Canon.LinearAlgebra.MeyerSignature
import Canon.Lemmas.LinearAlgebra.MeyerExamples

/-!
# Meyer's signature at shears

## Main results

* `Matrix.meyerSignature_symplecticShear_self`: the value at two equal shears.
* `Matrix.meyerSignature_symplecticShear_neg`: the value at a shear and its inverse is zero.
-/

noncomputable section

namespace Matrix

open QuadraticMap

variable (l : Type*) [Fintype l] [DecidableEq l]

/-- The coordinates of the second half of the second vector of a pair. -/
def meyerLastHalf (A B : GL (l ⊕ l) ℝ) : meyerDomain A B →ₗ[ℝ] l → ℝ :=
  LinearMap.funLeft ℝ ℝ Sum.inr ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (meyerDomain A B).subtype

/-- A shear of the symplectic group is the shear as an invertible matrix. -/
theorem symplecticToGL_symplecticShearElem (t : ℝ) :
    symplecticToGL l (symplecticShearElem l t) = symplecticShear l t :=
  Units.ext rfl

/-- **The value at two equal shears** of parameter `t` is `g` times the sign of `t`. -/
theorem meyerSignature_symplecticShear_self {t : ℝ} (ht : t ≠ 0) :
    meyerSignature (symplecticShearElem l t) (symplecticShearElem l t) =
      (SignType.sign t : ℤ) * Fintype.card l := by
  set T := symplecticShear l t
  have hdom : ∀ p : meyerDomain T T, ∀ i, p.1.1 (.inr i) = p.1.2 (.inr i) := fun p i => by
    have h := congrFun (LinearMap.mem_ker.1 p.2) (.inl i)
    simp [T, symplecticShear_inv, symplecticShear_mulVec] at h
    exact mul_left_cancel₀ ht (by linarith)
  rw [meyerSignature, symplecticToGL_symplecticShearElem,
      QuadraticForm.sigPos_sub_sigNeg_eq_of_dotProduct _ (meyerLastHalf l T T) (2 * t)
    (fun v => ⟨⟨(Sum.elim 0 v, Sum.elim 0 v), LinearMap.mem_ker.2 (by
      ext (i | i) <;> simp [T, symplecticShear_inv, symplecticShear_mulVec])⟩, rfl⟩)
    fun p => ?_, sign_mul, sign_pos two_pos, one_mul]
  change meyerSymplecticForm l (p.1.1 + p.1.2)
    (((1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) - (T : Matrix (l ⊕ l) (l ⊕ l) ℝ)) *ᵥ p.1.2) = _
  rw [meyerSymplecticForm, toBilin'_neg_J_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [T, sub_mulVec, symplecticShear_mulVec, meyerLastHalf, hdom p i]
  ring

/-- The value at a shear and its inverse is zero. -/
theorem meyerSignature_symplecticShear_neg {t : ℝ} (ht : t ≠ 0) :
    meyerSignature (symplecticShearElem l t) (symplecticShearElem l (-t)) = 0 := by
  set T := symplecticShear l t
  set U := symplecticShear l (-t)
  have hdom : ∀ p : meyerDomain T U, ∀ i, p.1.1 (.inr i) = -p.1.2 (.inr i) := fun p i => by
    have h := congrFun (LinearMap.mem_ker.1 p.2) (.inl i)
    simp [T, U, symplecticShear_inv, symplecticShear_mulVec] at h
    exact mul_left_cancel₀ ht (by linarith)
  have h0 : (meyerPairing T U).toQuadraticMap = 0 := QuadraticMap.ext fun p => by
    change meyerSymplecticForm l (p.1.1 + p.1.2) _ = (0 : ℝ)
    rw [meyerSymplecticForm, toBilin'_neg_J_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [U, sub_mulVec, symplecticShear_mulVec, hdom p i]
  have hn : -(0 : QuadraticForm ℝ (meyerDomain T U)) = 0 := QuadraticMap.ext fun _ => neg_zero
  rw [meyerSignature, symplecticToGL_symplecticShearElem, symplecticToGL_symplecticShearElem, h0,
      sigNeg, hn, sub_self]

end Matrix
