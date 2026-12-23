import Canon.Lemmas.LinearAlgebra.MatrixRowQuotient
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Other.Proofs.QuantumGroup.ConnectionIndex

/-!
# The connection index of a Cartan datum

The index `Canon.CartanDatum.connectionIndex` of the root lattice in the weight lattice is the
absolute value of the determinant of the Cartan matrix, which is `QuantumGroup.CartanDatum.index`.
Here an infinite index counts as `0`.  So the two agree whenever the determinant is not negative,
in particular in finite type, and otherwise they differ in sign.

## Main results

* `Published.Links.ConnectionIndex.connectionIndex_eq_of_isFiniteType`: they agree in finite type.
* `Published.Links.ConnectionIndex.connectionIndex_eq_natAbs`: the relation for all Cartan data.
* `Published.Links.ConnectionIndex.values_hyperbolic`: they differ for a datum of rank two.
-/

namespace Published.Links.ConnectionIndex

open CartanDatum (cartanDatumEquiv)

variable {I : Type*} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I)

/-- For every Cartan datum the index `Canon.CartanDatum.connectionIndex` of the root lattice in the
weight lattice, with the value `0` if it is infinite, is the absolute value of
`QuantumGroup.CartanDatum.index`, the determinant of the Cartan matrix. -/
theorem connectionIndex_eq_natAbs : (cartanDatumEquiv C).connectionIndex = C.index.natAbs := by
  have h : LinearMap.range (cartanDatumEquiv C).weightLattice.rootHom =
      Submodule.span ℤ (Set.range C.cartan.transpose) :=
    Finsupp.range_linearCombination ℤ
  rw [Canon.CartanDatum.connectionIndex, h, QuantumGroup.CartanDatum.index, ← Matrix.det_transpose]
  exact C.cartan.transpose.natCard_quotient_span_range

/-- **The connection index.**  For a Cartan datum of finite type `Canon.CartanDatum.connectionIndex`
is `QuantumGroup.CartanDatum.index`. -/
theorem connectionIndex_eq_of_isFiniteType (hC : C.IsFiniteType) :
    ((cartanDatumEquiv C).connectionIndex : ℤ) = C.index := by
  rw [connectionIndex_eq_natAbs, Int.natAbs_of_nonneg (C.index_pos hC).le]

/-- The Cartan datum of rank two with the off-diagonal entries `-3`, which is not of finite
type. -/
def hyperbolic : QuantumGroup.CartanDatum (Fin 2) where
  cartan := !![2, -3; -3, 2]
  d _ := 1
  cartan_diag i := by fin_cases i <;> rfl
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos _ := one_pos
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Outside finite type `Canon.CartanDatum.connectionIndex` and `QuantumGroup.CartanDatum.index` may
differ in sign. -/
theorem values_hyperbolic :
    (cartanDatumEquiv hyperbolic).connectionIndex = 5 ∧ hyperbolic.index = -5 := by
  have h : hyperbolic.index = -5 := by
    simp [QuantumGroup.CartanDatum.index, hyperbolic, Matrix.det_fin_two]
  exact ⟨by rw [connectionIndex_eq_natAbs, h]; rfl, h⟩

end Published.Links.ConnectionIndex
