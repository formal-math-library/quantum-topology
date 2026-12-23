import Canon.Published2.FrobeniusExtension.System
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Frobenius systems of the matrices and of the dual numbers

## Main definitions

* `Published2.FrobeniusSystem.matrixTrace`: the trace on square matrices, with the matrix units as dual
  bases.
* `Published2.FrobeniusSystem.dualNumber`: the dual numbers `k[ε]` over `k`, with `E (a + b ε) = b`.
-/

namespace Published2.FrobeniusSystem

/-- The trace on the square matrices over `S`, with the matrix units `e i j` and `e j i` as dual
bases. -/
noncomputable def matrixTrace (k S m : Type*) [CommRing k] [Ring S] [Algebra k S] [Fintype m]
    [DecidableEq m] : FrobeniusSystem (Matrix.scalarAlgHom m k : S →ₐ[k] Matrix m m S) :=
  let e := (Fintype.equivFin (m × m)).symm
  { E := Matrix.traceLinearMap m k S
    map_mul_mul s a t := by simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
    n := Fintype.card (m × m)
    x i := Matrix.single (e i).1 (e i).2 1
    y i := Matrix.single (e i).2 (e i).1 1
    sum_mul_map a := by
      refine (e.sum_comp fun p : m × m => Matrix.single p.1 p.2 1 * Matrix.scalarAlgHom m k
        (Matrix.traceLinearMap m k S (Matrix.single p.2 p.1 1 * a))).trans ?_
      conv_rhs => rw [Matrix.matrix_eq_sum_single a]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ext
      simp [Matrix.trace_single_mul, Matrix.mul_diagonal, Matrix.single_apply]
    sum_map_mul a := by
      refine (e.sum_comp fun p : m × m => Matrix.scalarAlgHom m k
        (Matrix.traceLinearMap m k S (a * Matrix.single p.1 p.2 1)) *
          Matrix.single p.2 p.1 1).trans ?_
      conv_rhs => rw [Matrix.matrix_eq_sum_single a, Finset.sum_comm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ext
      simp [Matrix.trace_mul_single, Matrix.diagonal_mul, Matrix.single_apply] }

/-- The dual numbers `k[ε]` over `k`, with `E (a + b ε) = b` and the dual bases `1, ε` and `ε, 1`. -/
def dualNumber (k : Type*) [CommRing k] : FrobeniusSystem (Algebra.ofId k (DualNumber k)) where
  E := TrivSqZeroExt.sndHom k k
  map_mul_mul s a t := by
    simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  n := 2
  x := ![1, DualNumber.eps]
  y := ![DualNumber.eps, 1]
  sum_mul_map a := by
    ext <;> simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  sum_map_mul a := by
    ext <;> simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]

end Published2.FrobeniusSystem
