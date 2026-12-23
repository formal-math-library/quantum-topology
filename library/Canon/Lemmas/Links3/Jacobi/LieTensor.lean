/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LieSuper.BasisChange
import Canon.Published2.LieSuper.ClosedTensor
import Canon.Published2.LieWeight.Tensor
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

/-!
# The tensor of a Jacobi diagram for a Lie algebra

## Main results

* `Published2.LieWeight.sum_tensorCoeff_smul_apply`: multilinear maps of the tensor of a diagram do
  not depend on the basis.
* `Published2.LieWeight.toTensorAlgebra_closedTensor`: for a Lie algebra the tensor of a Jacobi
  diagram is that for the Lie superalgebra without odd part.
-/

open Jacobi LieSuperalgebraB Published2.LieSuper

namespace Published2.LieWeight

/-- The value of a multilinear map at the tensor of a diagram is the same in two homogeneous
bases. -/
theorem sum_tensorCoeff_smul_apply {R L M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
    (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι') {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (F : MultilinearMap R (fun _ : Fin m => L) M) :
    ∑ a' : Fin m → ι', g.tensorCoeff B b' D a' • F (fun l => b'.basis (a' l)) =
      ∑ a : Fin m → ι, g.tensorCoeff B b D a • F fun l => b.basis (a l) := by
  have h (a' : Fin m → ι') : F (fun l => b'.basis (a' l)) = ∑ a : Fin m → ι,
      (∏ l, b.basis.repr (b'.basis (a' l)) (a l)) • F fun l => b.basis (a l) := by
    simp_rw [← F.map_smul_univ]
    exact (congrArg F (funext fun l => (b.basis.sum_repr _).symm)).trans
      (F.map_sum fun l j => b.basis.repr (b'.basis (a' l)) j • b.basis j)
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← sum_tensorCoeff_mul_prod_repr b b' D a, Finset.sum_smul]

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- **The tensor of a Jacobi diagram for a metrized Lie algebra** is its tensor for the Lie
superalgebra without odd part, written in the tensor algebra. -/
theorem toTensorAlgebra_closedTensor {B : LinearMap.BilinForm K g}
    (hB : (ofLieAlgebra K g).IsMetrized B) (b : Module.Basis ι K g) (D : TangleDiagram Unit) :
    TensorPower.toTensorAlgebra (closedTensor (ofLieAlgebra K g) B D) = tensor B b D := by
  rw [closedTensor, if_pos hB, map_sum]
  simp only [map_smul, TensorPower.toTensorAlgebra_tprod]
  refine (sum_tensorCoeff_smul_apply ⟨b, fun _ => 0, fun i => by simp [ofLieAlgebra]⟩ _ _
    (TensorAlgebra.tprod K g _)).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [TensorAlgebra.tprod_apply]

end Published2.LieWeight
