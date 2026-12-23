/-
The quantum Yang–Baxter equation of an endomorphism and of its matrix.
-/
import Canon.Lemmas.Hopf.FRT.YangBaxter
import Canon.YangBaxter.QuantumEquation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# From the equation on `V ⊗ V ⊗ V` to the equation in coordinates

In the product of a basis with itself the matrix of a solution of the quantum Yang–Baxter equation
is a solution in coordinates.
-/

open TensorProduct Module

universe u

namespace Bialgebra.FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*}
  [AddCommGroup V] [Module k V]

/-- The matrix of a solution of the quantum Yang–Baxter equation solves it in coordinates. -/
theorem IsQYBE.of_isQuantumYangBaxter (b : Basis ι k V) {R : Module.End k (V ⊗[k] V)}
    (hR : IsQuantumYangBaxter R) :
    IsQYBE (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R) := by
  set e := b.tensorProduct b with he
  set M := LinearMap.toMatrix e e R with hM
  have hR' : ∀ a c, R (b a ⊗ₜ b c) = ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y) := fun a c => by
    rw [← Basis.tensorProduct_apply, ← Fintype.sum_prod_type', ← he]
    refine (e.sum_repr _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [hM, LinearMap.toMatrix_apply, he, Basis.tensorProduct_apply', Basis.tensorProduct_apply]
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) :=
    (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  have h12 : ∀ a c d, R₁₂ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y ⊗ₜ[k] b d) := fun a c d => by
    simp only [R₁₂, LinearMap.rTensor_tmul, hR', sum_tmul, smul_tmul']
  have h23 : ∀ a c d, R₂₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ y, ∑ z, M (y, z) (c, d) • (b a ⊗ₜ[k] b y ⊗ₜ[k] b z) := fun a c d => by
    simp [R₂₃, LinearEquiv.conj_apply, hR', tmul_sum, tmul_smul, map_sum, map_smul]
  have h13 : ∀ a c d, R₁₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ z, M (x, z) (a, d) • (b x ⊗ₜ[k] b c ⊗ₜ[k] b z) := fun a c d => by
    simp [R₁₃, R₁₂, LinearEquiv.conj_apply, hR', sum_tmul, ← smul_tmul', map_sum, map_smul]
  intro i j c m n p
  have key := congrArg ((e.tensorProduct b).coord ((i, j), c))
    (LinearMap.congr_fun (show R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂ from hR)
      (b m ⊗ₜ b n ⊗ₜ b p))
  simp only [Module.End.mul_apply, h12, h23, h13, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Basis.coord_apply, he, Basis.tensorProduct_repr_tmul_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm)).trans ?_
  refine Eq.trans ?_ (key.trans ?_) <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

/-- A solution in coordinates gives a solution of the quantum Yang–Baxter equation. -/
theorem IsQYBE.isQuantumYangBaxter (b : Basis ι k V) {M : Matrix (ι × ι) (ι × ι) k}
    (h : IsQYBE M) :
    IsQuantumYangBaxter (Matrix.toLin (b.tensorProduct b) (b.tensorProduct b) M) := by
  set e := b.tensorProduct b with he
  set R := Matrix.toLin e e M with hR
  have hR' : ∀ a c, R (b a ⊗ₜ b c) = ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y) := fun a c => by
    rw [← Basis.tensorProduct_apply, ← he, hR, Matrix.toLin_self, Fintype.sum_prod_type]
    simp only [he, Basis.tensorProduct_apply]
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) :=
    (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  have h12 : ∀ a c d, R₁₂ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ y, M (x, y) (a, c) • (b x ⊗ₜ[k] b y ⊗ₜ[k] b d) := fun a c d => by
    simp only [R₁₂, LinearMap.rTensor_tmul, hR', sum_tmul, smul_tmul']
  have h23 : ∀ a c d, R₂₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ y, ∑ z, M (y, z) (c, d) • (b a ⊗ₜ[k] b y ⊗ₜ[k] b z) := fun a c d => by
    simp [R₂₃, LinearEquiv.conj_apply, hR', tmul_sum, tmul_smul, map_sum, map_smul]
  have h13 : ∀ a c d, R₁₃ (b a ⊗ₜ b c ⊗ₜ b d) =
      ∑ x, ∑ z, M (x, z) (a, d) • (b x ⊗ₜ[k] b c ⊗ₜ[k] b z) := fun a c d => by
    simp [R₁₃, R₁₂, LinearEquiv.conj_apply, hR', sum_tmul, ← smul_tmul', map_sum, map_smul]
  show R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂
  refine (e.tensorProduct b).ext fun ⟨⟨m, n⟩, p⟩ => (e.tensorProduct b).ext_elem fun ⟨⟨i, j⟩, c⟩ =>
    ?_
  simp only [Module.End.mul_apply, he, Basis.tensorProduct_apply, h12, h23, h13, map_sum, map_smul,
    Finset.smul_sum, smul_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Basis.tensorProduct_repr_tmul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine Eq.trans ?_ ((h i j c m n p).trans ?_)
  · refine ((Finset.sum_comm.trans (Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm)).trans ?_).symm
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

end Bialgebra.FRT
