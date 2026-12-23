import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Ring.Rat

/-!
# A topology on two by two matrices which is not symmetric in the two sides

The topology on rational two by two matrices pulled back from the discrete topology along the
second column: the matrices with zero second column are the smallest neighbourhood of `0`.  They
form a left ideal and not a right ideal.
-/

open Topology Filter

namespace SecondColumn

/-- The second column of a rational two by two matrix. -/
def column (m : Matrix (Fin 2) (Fin 2) ℚ) : Fin 2 → ℚ :=
  fun i => m i 1

/-- The topology pulled back along the second column from the discrete topology. -/
@[instance_reducible]
def topology : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℚ) :=
  TopologicalSpace.induced column ⊥

/-- A set is a neighbourhood of `0` exactly when it contains every matrix with zero second
column. -/
theorem mem_nhds_zero_iff {U : Set (Matrix (Fin 2) (Fin 2) ℚ)} :
    U ∈ @nhds _ topology 0 ↔ column ⁻¹' {0} ⊆ U := by
  have h : @nhds _ topology 0 = 𝓟 (column ⁻¹' {0}) := by
    let _ : TopologicalSpace (Fin 2 → ℚ) := ⊥
    have : DiscreteTopology (Fin 2 → ℚ) := ⟨rfl⟩
    rw [topology, nhds_induced, nhds_discrete, comap_pure]
    rfl
  rw [h, mem_principal]

/-- The matrix unit in the first row and second column. -/
def corner : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 0, 0]

/-- The matrix unit in the first row and first column. -/
def first : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, 0; 0, 0]

/-- The second column of `first` is zero. -/
theorem column_first : column first = 0 := by
  funext i
  fin_cases i <;> simp [column, first]

/-- The second column of `first * corner` is not zero. -/
theorem column_first_mul_corner : column (first * corner) ≠ 0 := by
  intro h
  simpa [column, first, corner, Matrix.mul_apply, Fin.sum_univ_two] using congrFun h 0

/-- Multiplying on the left keeps the matrices with zero second column. -/
theorem column_mul (m : Matrix (Fin 2) (Fin 2) ℚ) {v : Matrix (Fin 2) (Fin 2) ℚ}
    (hv : column v = 0) : column (m * v) = 0 := by
  funext i
  have h0 : v 0 1 = 0 := congrFun hv 0
  have h1 : v 1 1 = 0 := congrFun hv 1
  simp [column, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

end SecondColumn
