import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations and determinants

The derivative of a determinant along a derivation, in row form and in trace form.
-/

open Finset Matrix

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A derivation differentiates a finite product one factor at a time. -/
theorem map_prod_eq_sum (D : Derivation R A A) {β : Type*} [DecidableEq β] (s : Finset β)
    (f : β → A) : D (∏ i ∈ s, f i) = ∑ r ∈ s, D (f r) * ∏ i ∈ s.erase r, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, D.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul,
      mul_sum, add_comm, mul_comm (∏ i ∈ s, f i)]
    refine congrArg _ (sum_congr rfl fun r hr => ?_)
    rw [erase_insert_of_ne fun e : a = r => ha (e ▸ hr),
      prod_insert fun h => ha (mem_of_mem_erase h)]
    ring

/-- Jacobi's formula: `D (det M) = tr (adj M * D M)`. -/
theorem map_det_eq_trace (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = (M.adjugate * M.map D).trace := by
  have hrow : D M.det = ∑ r, (M.updateRow r fun j => D (M r j)).det := by
    simp only [← det_transpose M, ← det_transpose (updateRow _ _ _), det_apply', transpose_apply,
      map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    rw [D.leibniz, D.map_intCast, smul_zero, add_zero, map_prod_eq_sum, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ r), updateRow_self]
    exact congrArg _ (congrArg _ (prod_congr rfl fun i hi => by
      rw [updateRow_ne (ne_of_mem_erase hi)]))
  rw [hrow, trace_mul_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [mulVec, dotProduct, mul_apply, mul_comm]

/-- The logarithmic derivative of a determinant: `D (det P) / det P = tr (P⁻¹ * D P)`, both sides
being zero for a singular matrix. -/
theorem map_det_div {K : Type*} [Field K] [Algebra R K] (D : Derivation R K K)
    (P : Matrix ι ι K) : D P.det / P.det = (P⁻¹ * P.map D).trace := by
  rw [map_det_eq_trace, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul, trace_smul, smul_eq_mul,
    div_eq_inv_mul]

end Derivation
