import Canon.Algebra.Star.TracialState
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The tower of tensor powers of a matrix algebra

The matrices with rows and columns indexed by the words of length `n` in an alphabet `ι` are the
`n`-th tensor power of the matrices indexed by `ι`.  They include in those of length `n + 1` by
`a ↦ a ⊗ 1`, and the normalised traces are compatible with these inclusions.
-/

open scoped Kronecker ComplexConjugate ComplexOrder Matrix

namespace Published2.MatrixTower

variable (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- The matrices indexed by the words of length `n`. -/
abbrev Level := Matrix (Fin n → ι) (Fin n → ι) ℂ

/-- The inclusion `a ↦ a ⊗ 1`. -/
def incl : Level ι n →⋆ₐ[ℂ] Level ι (n + 1) where
  toFun a := (a ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix (Fin.succFunEquiv ι n) (Fin.succFunEquiv ι n)
  map_one' := by simp
  map_mul' a b := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' a b := by rw [Matrix.add_kronecker, Matrix.submatrix_add]; rfl
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_smul]
    simp
  map_star' a := by
    simp only [Matrix.star_eq_conjTranspose]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The normalised trace. -/
noncomputable def tr : Level ι n →ₗ[ℂ] ℂ :=
  ((Fintype.card ι : ℂ) ^ n)⁻¹ • Matrix.traceLinearMap (Fin n → ι) ℂ ℂ

omit [DecidableEq ι] in
theorem tr_apply (a : Level ι n) : tr ι n a = ((Fintype.card ι : ℂ) ^ n)⁻¹ * a.trace := rfl

theorem isFaithfulTracialState [Nonempty ι] : (tr ι n).IsFaithfulTracialState := by
  have hι : (0 : ℂ) < ((Fintype.card ι : ℂ) ^ n)⁻¹ :=
    inv_pos.2 (pow_pos (Nat.cast_pos.2 Fintype.card_pos) n)
  refine ⟨?_, fun a b => ?_, fun a => ?_, fun a ha => ?_⟩
  · simp [tr_apply]
  · rw [tr_apply, tr_apply, Matrix.trace_mul_comm]
  · rw [tr_apply, tr_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    simp
  · rw [tr_apply, Matrix.star_eq_conjTranspose]
    refine mul_pos hι (lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg ?_)
    exact fun h => ha (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h.symm)

theorem tr_incl [Nonempty ι] (a : Level ι n) : tr ι (n + 1) (incl ι n a) = tr ι n a := by
  have h : (incl ι n a).trace = (a ⊗ₖ (1 : Matrix ι ι ℂ)).trace :=
    (Fin.succFunEquiv ι n).sum_comp fun i => (a ⊗ₖ (1 : Matrix ι ι ℂ)) i i
  rw [tr_apply, tr_apply, h, Matrix.trace_kronecker, Matrix.trace_one, pow_succ]
  field_simp

open Matrix in
/-- A trace on a matrix algebra is a multiple of the normalised one. -/
theorem eq_trace {m : Type*} [Fintype m] [DecidableEq m] {f : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (hf : ∀ a b, f (a * b) = f (b * a)) (a : Matrix m m ℂ) :
    f a = f 1 * ((Fintype.card m : ℂ)⁻¹ * a.trace) := by
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty m
  · simp [Subsingleton.elim a 0]
  obtain ⟨c, h⟩ : ∃ c, ∀ i j, f (single i j 1) = if i = j then c else 0 := by
    refine ⟨f (single k k 1), fun i j => ?_⟩
    have := hf (single i k 1) (single k j 1)
    by_cases hij : i = j
    · subst hij
      simpa using this
    · simpa [hij, Ne.symm hij] using this
  have ha (a : Matrix m m ℂ) : f a = a.trace * c := by
    have h' (i j : m) (x : ℂ) : f (single i j x) = if i = j then x * c else 0 := by
      rw [← mul_ite_zero, ← h, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [matrix_eq_sum_single a]
    simp [h', Matrix.trace, Finset.sum_mul]
  have hm : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨k⟩).ne'
  rw [ha, ha 1, trace_one]
  field_simp

end Published2.MatrixTower
