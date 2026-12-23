/-
The matrix of a formal series of linear maps.
-/
import Canon.Lemmas.FormalHom.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Matrices of formal series of linear maps

Bases of two modules `V` and `W` turn a series `∑ fₙ hⁿ` of linear maps from `V` to `W` into a
matrix of power series.  Composition of series becomes the product of matrices, and the trace of
the matrix is the series of the traces.

## Main definitions

* `FormalHom.toMatrix b c F`: the matrix of the series `F`.

## Main results

* `FormalHom.toMatrix_comp`, `FormalHom.trace_toMatrix`.
* `FormalHom.toMatrix_rTensor_comp_lTensor`, `FormalHom.toMatrix_comm_comp`,
  `FormalHom.toMatrix_assoc_rTensor`: series on tensor products.
-/

open PowerSeries
open scoped TensorProduct

namespace FormalHom

variable {k : Type*} [CommRing k] {V W Z Y : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]
  {ι κ μ ν : Type*}

/-- The matrix of a series of linear maps, with entries power series. -/
noncomputable def toMatrix (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (F : ℕ → (V →ₗ[k] W)) : Matrix κ ι k⟦X⟧ :=
  Matrix.of fun j i => PowerSeries.mk fun n => c.repr (F n (b i)) j

theorem coeff_toMatrix (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (F : ℕ → (V →ₗ[k] W)) (n : ℕ) (j : κ) (i : ι) :
    coeff n (toMatrix b c F j i) = c.repr (F n (b i)) j := by
  rw [toMatrix, Matrix.of_apply, coeff_mk]

/-- The matrix of a composition is the product of the matrices. -/
theorem toMatrix_comp [Fintype κ] (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (d : Module.Basis μ k Z) (G : ℕ → (W →ₗ[k] Z)) (F : ℕ → (V →ₗ[k] W)) :
    toMatrix b d (comp G F) = toMatrix c d G * toMatrix b c F := by
  ext j i n
  rw [coeff_toMatrix, Matrix.mul_apply, map_sum]
  simp only [coeff_mul, coeff_toMatrix, comp_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_lhs => rw [← c.sum_repr (F p.2 (b i))]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem toMatrix_const_id [DecidableEq ι] (b : Module.Basis ι k V) :
    toMatrix b b (const LinearMap.id) = 1 := by
  ext j i n
  rw [coeff_toMatrix, Matrix.one_apply]
  rcases n with _ | n
  · rw [const_zero, LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm (a := i)]
    split_ifs <;> simp
  · split_ifs <;> simp [coeff_one]

/-- The trace of the matrix of a series of endomorphisms is the series of the traces. -/
theorem trace_toMatrix [Fintype ι] (b : Module.Basis ι k V) (F : ℕ → (V →ₗ[k] V)) :
    (toMatrix b b F).trace = PowerSeries.mk fun n => LinearMap.trace k V (F n) := by
  classical
  ext n
  rw [Matrix.trace, map_sum, coeff_mk, LinearMap.trace_eq_matrix_trace k b]
  exact Finset.sum_congr rfl fun i _ =>
    (coeff_toMatrix b b F n i i).trans (LinearMap.toMatrix_apply b b (F n) i i).symm

/-- The matrix for reindexed bases. -/
theorem toMatrix_reindex (b : Module.Basis ι k V) (c : Module.Basis κ k W) (e : ι ≃ μ) (e' : κ ≃ ν)
    (F : ℕ → (V →ₗ[k] W)) (j : ν) (i : μ) :
    toMatrix (b.reindex e) (c.reindex e') F j i = toMatrix b c F (e'.symm j) (e.symm i) := by
  ext n
  rw [coeff_toMatrix, coeff_toMatrix, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]

/-- The matrix for a tensor product of bases of which the second one is reindexed. -/
theorem toMatrix_tensorProduct_reindex (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (e : κ ≃ μ) (F : ℕ → (V ⊗[k] W →ₗ[k] V ⊗[k] W)) (x y : ι × μ) :
    toMatrix (b.tensorProduct (c.reindex e)) (b.tensorProduct (c.reindex e)) F x y =
      toMatrix (b.tensorProduct c) (b.tensorProduct c) F (x.1, e.symm x.2) (y.1, e.symm y.2) := by
  have h : b.tensorProduct (c.reindex e) =
      (b.tensorProduct c).reindex ((Equiv.refl ι).prodCongr e) :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [Module.Basis.tensorProduct_apply', Module.Basis.reindex_apply,
        Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply']
      rfl
  rw [h]
  exact toMatrix_reindex _ _ _ _ _ _ _

/-- The matrix of a tensor product of two series. -/
theorem toMatrix_rTensor_comp_lTensor (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (d : Module.Basis μ k Z) (e : Module.Basis ν k Y) (F : ℕ → (V →ₗ[k] W))
    (G : ℕ → (Z →ₗ[k] Y)) (j : κ × ν) (i : ι × μ) :
    toMatrix (b.tensorProduct d) (c.tensorProduct e) (comp (rTensor Y F) (lTensor V G)) j i =
      toMatrix b c F j.1 i.1 * toMatrix d e G j.2 i.2 := by
  ext n
  rw [coeff_toMatrix, coeff_mul]
  simp only [coeff_toMatrix, comp_apply, LinearMap.sum_apply, LinearMap.comp_apply, rTensor,
    lTensor, Module.Basis.tensorProduct_apply', LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ =>
    (Module.Basis.tensorProduct_repr_tmul_apply _ _ _ _ j.1 j.2).trans (mul_comm _ _)

/-- The matrix of a series followed by the exchange of two factors. -/
theorem toMatrix_comm_comp (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (d : Module.Basis μ k Z) (F : ℕ → (Z →ₗ[k] V ⊗[k] W)) (j : κ × ι) (i : μ) :
    toMatrix d (c.tensorProduct b) (comp (const (TensorProduct.comm k V W).toLinearMap) F) j i =
      toMatrix d (b.tensorProduct c) F j.swap i := by
  have h : ∀ z : V ⊗[k] W, (c.tensorProduct b).repr (TensorProduct.comm k V W z) j =
      (b.tensorProduct c).repr z j.swap := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      obtain ⟨j, l⟩ := j
      rw [TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply, Prod.swap_prod_mk,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    | add z z' hz hz' =>
      rw [map_add, map_add, Finsupp.add_apply, hz, hz', map_add, Finsupp.add_apply]
  ext n
  rw [coeff_toMatrix, coeff_toMatrix, const_comp]
  exact h _

/-- Coordinates in a tensor product of three modules. -/
theorem repr_assoc_tmul (b : Module.Basis ι k V) (c : Module.Basis κ k W) (d : Module.Basis μ k Z)
    (t : V ⊗[k] W) (z : Z) (i : ι) (j : κ) (l : μ) :
    (b.tensorProduct (c.tensorProduct d)).repr (TensorProduct.assoc k V W Z (t ⊗ₜ z)) (i, (j, l)) =
      (b.tensorProduct c).repr t (i, j) * d.repr z l := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.assoc_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply]
    simp only [smul_eq_mul]
    ring
  | add t t' ht ht' =>
    rw [TensorProduct.add_tmul, map_add, map_add, Finsupp.add_apply, ht, ht', map_add,
      Finsupp.add_apply, add_mul]

/-- The matrix of a series on the first two of three factors. -/
theorem toMatrix_assoc_rTensor [DecidableEq μ] (b : Module.Basis ι k V) (d : Module.Basis μ k Z)
    (F : ℕ → (V ⊗[k] V →ₗ[k] V ⊗[k] V)) (x y : ι × ι × μ) :
    toMatrix (b.tensorProduct (b.tensorProduct d)) (b.tensorProduct (b.tensorProduct d))
        (comp (comp (const (TensorProduct.assoc k V V Z).toLinearMap) (rTensor Z F))
          (const (TensorProduct.assoc k V V Z).symm.toLinearMap)) x y =
      if x.2.2 = y.2.2 then
        toMatrix (b.tensorProduct b) (b.tensorProduct b) F (x.1, x.2.1) (y.1, y.2.1) else 0 := by
  obtain ⟨i, j, l⟩ := x
  obtain ⟨i', j', l'⟩ := y
  ext n
  rw [comp_const, const_comp, coeff_toMatrix, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply]
  change (b.tensorProduct (b.tensorProduct d)).repr (TensorProduct.assoc k V V Z
    (F n (b i' ⊗ₜ b j') ⊗ₜ d l')) (i, (j, l)) = _
  rw [repr_assoc_tmul, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm (a := l')]
  split_ifs
  · rw [mul_one, coeff_toMatrix, Module.Basis.tensorProduct_apply]
  · rw [mul_zero, map_zero]

end FormalHom
