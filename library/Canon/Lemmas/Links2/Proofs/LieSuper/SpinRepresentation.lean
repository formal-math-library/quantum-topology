import Canon.Lemmas.LieSuper.FFour
import Canon.Published2.SpinRepresentation

/-!
# The spinors of `so(7)`

The proofs realise the spin representation of `so(7)` by seven explicit `8 × 8` matrices, the left
multiplications by the imaginary units of the octonions.  They are gamma matrices, and the spin
representation and the pairing of two spinors in the proofs are the official ones for these gamma
matrices and the dot product.

## Main results

* `Published2.Links.LieSuper.spinAct_eq`: the spin representation.
* `Published2.Links.LieSuper.toLin'_spinMatrix`: the matrix attached to any `7 × 7` matrix, also if
  it is not skew-symmetric.
* `Published2.Links.LieSuper.spinPair_eq`: the pairing of two spinors.
-/

open Matrix LieSuperalgebraB

namespace Published2.Links.LieSuper

variable (F : Type*) [Field F]

/-- The gamma matrices given by the octonions, as operators. -/
def gamma (i : Fin 7) : Module.End F (Fin 8 → F) := toLin' (octGamma F i)

/-- They satisfy the Clifford relations. -/
theorem gamma_mul_add (i j : Fin 7) :
    gamma F i * gamma F j + gamma F j * gamma F i = if i = j then -2 else 0 := by
  have h := congrArg toLin' (octGamma_mul_add F i j)
  rw [map_add, toLin'_mul, toLin'_mul] at h
  refine h.trans ?_
  split_ifs <;> ext <;> simp

/-- The operator of a matrix of the proofs is a sum of products of gamma matrices. -/
private theorem toLin'_cliffordSum (X : Matrix (Fin 7) (Fin 7) F) :
    toLin' (cliffordSum F X) = ∑ i, ∑ j, X i j • (gamma F i * gamma F j) := by
  simp only [cliffordSum_apply, map_sum, map_smul, toLin'_mul]
  rfl

/-- **The spin representation** of `so(7)` on octonions is the official one. -/
theorem spinAct_eq [NeZero (2 : F)] (X : LieAlgebra.Orthogonal.so (Fin 7) F) :
    spinAct F X = SpinRepresentation.representation (gamma F) (gamma_mul_add F) X := by
  refine Eq.trans ?_ (congrArg ((-4⁻¹ : F) • ·) (toLin'_cliffordSum F X.1))
  exact map_smul toLin' (-4⁻¹ : F) (cliffordSum F X.1)

/-- **The matrix attached to a `7 × 7` matrix** is that of the official spin representation at the
skew-symmetric part, plus a quarter of the trace.  So for a skew-symmetric matrix it is the official
spin representation. -/
theorem toLin'_spinMatrix [NeZero (2 : F)] (X : Matrix (Fin 7) (Fin 7) F) :
    toLin' (spinMatrix F X) = SpinRepresentation.representation (gamma F) (gamma_mul_add F)
      ⟨(2⁻¹ : F) • (X - Xᵀ), (LieAlgebra.Orthogonal.mem_so _ _ _).2 (by
        rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub])⟩ +
      (4⁻¹ * X.trace) • 1 := by
  have h : cliffordSum F X + cliffordSum F Xᵀ = (-2 * X.trace) • 1 := by
    have e : cliffordSum F Xᵀ = ∑ i, ∑ j, X i j • (octGamma F j * octGamma F i) := by
      rw [cliffordSum_apply, Finset.sum_comm]
      rfl
    rw [e, cliffordSum_apply]
    simp only [← Finset.sum_add_distrib, ← smul_add, octGamma_mul_add, smul_smul, mul_ite, mul_zero,
      ← Finset.sum_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul]
    rw [mul_comm]
    rfl
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have h4 : (4 : F) = 2 * 2 := by norm_num
  have key : spinMatrix F X = spinMatrix F ((2⁻¹ : F) • (X - Xᵀ)) + (4⁻¹ * X.trace) • 1 := by
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [map_smul, map_sub, spinMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, h4] at hab ⊢
    field_simp
    linear_combination -hab
  rw [← spinAct_eq, key, map_add]
  exact congrArg (_ + ·) ((map_smul toLin' (4⁻¹ * X.trace) _).trans (congrArg _ toLin'_one))

/-- **The pairing of two spinors** is the official one for the dot product. -/
theorem spinPair_eq (s t : Fin 8 → F) :
    spinPair F s t = SpinRepresentation.pairing (gamma F) (dotProductBilin F F) s t := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rw [spinPair_apply, dotProduct_comm]
  refine congrArg (· ⬝ᵥ t) ?_
  rw [octComm, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

end Published2.Links.LieSuper
