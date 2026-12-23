/-
The generators of the Lie algebra of `SU(2)` as a real basis of it and a complex basis of the
Lie algebra of `SL(2, ℂ)`.
-/
import Canon.Lemmas.Gauge.ChernSimons.Components
import Canon.Lemmas.Gauge.SpecialLinearTwo

/-!
# `SU(2)` as a real form of `SL(2, ℂ)`

The group `SL(2, ℂ)` is `MonoidHom.mker Matrix.detMonoidHom`, a submonoid of the complex
`2 × 2` matrices, and `SU(2)` is `Matrix.specialUnitaryGroup (Fin 2) ℂ`.

* `Gauge.linearIndependent_real_su2Generator`, `Gauge.span_real_su2Generator`: the generators
  `Gauge.su2Generator` are a real basis of the Lie algebra of `SU(2)`.
* `Gauge.span_complex_su2Generator`: their complex span is the Lie algebra of `SL(2, ℂ)`.
* `Gauge.trace_mul_self_of_mem_lieAlgebra_specialUnitaryGroup_two`: the trace of the square of
  a matrix of the Lie algebra of `SU(2)` is a real number `≤ 0`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace Gauge

/-- The generators of the Lie algebra of `SU(2)` are linearly independent over the real
numbers. -/
theorem linearIndependent_real_su2Generator : LinearIndependent ℝ su2Generator :=
  linearIndependent_su2Generator.restrict_scalars' ℝ

/-- The real span of the generators `su2Generator` is the Lie algebra of `SU(2)`. -/
theorem span_real_su2Generator :
    (Submodule.span ℝ (Set.range su2Generator) : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  refine congrArg _ (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have h := su2Generator_mem_lieAlgebra a
    rwa [lieAlgebra_specialUnitaryGroup_two] at h
  · intro X hX
    obtain ⟨hskew, htr⟩ := SU2Rep.mem_su2_iff.mp hX
    rw [eq_sum_su2Generator htr]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hconj : (starRingEnd ℂ) (-(su2Generator a * X).trace) =
        -(su2Generator a * X).trace := by
      rw [map_neg, ← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew,
        conjTranspose_su2Generator, neg_mul_neg, Matrix.trace_mul_comm]
    rw [← Complex.conj_eq_iff_re.mp hconj, Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

/-- The complex span of the generators `su2Generator` is the Lie algebra of `SL(2, ℂ)`. -/
theorem span_complex_su2Generator :
    (Submodule.span ℂ (Set.range su2Generator) : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      lieAlgebra (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) := by
  ext X
  rw [mem_lieAlgebra_mker_det_fin_two_iff, SetLike.mem_coe]
  constructor
  · intro hX
    have hle : Submodule.span ℂ (Set.range su2Generator) ≤
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      have h := su2Generator_mem_lieAlgebra a
      rw [lieAlgebra_specialUnitaryGroup_two] at h
      exact (SU2Rep.mem_su2_iff.mp h).2
    exact hle hX
  · intro htr
    rw [eq_sum_su2Generator htr]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

/-- The trace of the square of a matrix of the Lie algebra of `SU(2)` is a real number `≤ 0`:
it is `-2 (a² + b² + c²)` for the matrix with the coordinates `a`, `b`, `c`. -/
theorem trace_mul_self_of_mem_lieAlgebra_specialUnitaryGroup_two
    {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ r : ℝ, r ≤ 0 ∧ (X * X).trace = (r : ℂ) := by
  rw [lieAlgebra_specialUnitaryGroup_two] at hX
  obtain ⟨a, b, c, rfl⟩ := SU2Rep.mem_su2_iff_exists.mp hX
  have hr : -2 * (a * a + b * b + c * c) ≤ 0 := by
    nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  refine ⟨-2 * (a * a + b * b + c * c), hr, ?_⟩
  simp only [SU2Rep.su2Mat, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  linear_combination (2 * (a : ℂ) * a + 2 * (c : ℂ) * c) * Complex.I_mul_I

end Gauge
