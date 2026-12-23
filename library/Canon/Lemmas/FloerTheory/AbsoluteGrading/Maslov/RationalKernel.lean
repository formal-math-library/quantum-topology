/-
The real kernel of an integer matrix is spanned by its integer kernel.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# The real kernel of an integer matrix

A real vector killed by an integer matrix is a real combination of integer vectors killed by it:
write its entries in a rational basis of their span, each coordinate vector is then a rational
vector killed by the matrix.  So the real relations among integer classes are real combinations
of integer relations, those that bound periodic domains.

## Main results

* `FloerTheory.AbsoluteGrading.mem_span_intCast_of_mulVec_eq_zero`: the statement.
-/

open Matrix Module

namespace FloerTheory.AbsoluteGrading

variable {m n : Type*} [Fintype n]

/-- A rational vector killed by an integer matrix has a non-zero integer multiple that is an
integer vector killed by it. -/
theorem exists_intCast_eq_smul_of_mulVec_eq_zero (A : Matrix m n ℤ) {q : n → ℚ}
    (hq : A.map (Int.cast : ℤ → ℚ) *ᵥ q = 0) :
    ∃ (N : ℤ) (w : n → ℤ), N ≠ 0 ∧ A *ᵥ w = 0 ∧ ∀ i, (w i : ℚ) = N * q i := by
  classical
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose w hw using hN
  have hw' : ∀ i, (w i : ℚ) = (N : ℤ) * q i := fun i => by
    simpa [zsmul_eq_mul] using hw i
  refine ⟨N, w, nonZeroDivisors.coe_ne_zero N, funext fun i => ?_, hw'⟩
  have h := congrFun hq i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h ⊢
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_zero, Int.cast_sum]
  simp only [Int.cast_mul, hw', mul_left_comm _ ((N : ℤ) : ℚ)]
  rw [← Finset.mul_sum, h, mul_zero]

/-- **The real kernel of an integer matrix is spanned by the integer one.** -/
theorem mem_span_intCast_of_mulVec_eq_zero (A : Matrix m n ℤ) {v : n → ℝ}
    (hv : A.map (Int.cast : ℤ → ℝ) *ᵥ v = 0) :
    v ∈ Submodule.span ℝ ((fun w : n → ℤ => fun i => (w i : ℝ)) '' {w | A *ᵥ w = 0}) := by
  classical
  set U : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v)
  have : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  set e := Module.finBasis ℚ U
  set q : Fin (finrank ℚ U) → n → ℚ := fun k i =>
    e.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ k with hq
  have hve : ∀ i, v i = ∑ k, (q k i : ℝ) * (e k : ℝ) := fun i => by
    have h := congrArg Subtype.val (e.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Rat.smul_def] at h
    exact h.symm
  have hker : ∀ k, A.map (Int.cast : ℤ → ℚ) *ᵥ q k = 0 := fun k => funext fun r => by
    have h0 : (∑ i, (A r i : ℚ) • (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : U)) = 0 := by
      refine Subtype.ext ?_
      have h := congrFun hv r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h
      simpa [Rat.smul_def] using h
    have h1 := congrArg (fun u => e.repr u k) h0
    simp only [map_sum, map_smul, map_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.zero_apply] at h1
    simpa [Matrix.mulVec, dotProduct, hq] using h1
  choose N w hN hw hNw using fun k => exists_intCast_eq_smul_of_mulVec_eq_zero A (hker k)
  have hsum : v = ∑ k, ((e k : ℝ) / (N k : ℝ)) • fun i => ((w k i : ℤ) : ℝ) := funext fun i => by
    rw [hve i, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : ((w k i : ℤ) : ℝ) = (N k : ℝ) * (q k i : ℝ) := by exact_mod_cast hNw k i
    have hNk : (N k : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hN k)
    rw [Pi.smul_apply, smul_eq_mul, h]
    field_simp
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

end FloerTheory.AbsoluteGrading
