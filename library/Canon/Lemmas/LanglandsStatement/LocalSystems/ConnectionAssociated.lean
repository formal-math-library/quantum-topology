import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorDescent
import Mathlib.RingTheory.Derivation.Basic

/-!
# The connection on an associated bundle

A connection on the torsor `Spec B → Spec A` along a derivation of `A` is a derivation `E` of `B`
that extends it and commutes with the coaction. Acting on the first factor of `B ⊗ V` it keeps the
equivariant elements, so it is a connection on the associated module: it obeys the Leibniz rule
and keeps the elements with coefficients in every subspace of `B` that `E` keeps. The last fact
turns the regularity of the torsor connection at a place into that of the associated connection.

## Main results

* `RightComodule.derivation_rTensor_mem_equivariantElements`.
* `RightComodule.exists_connection_equivariantElements`.
-/

open TensorProduct

namespace RightComodule

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B] {V : Type*} [AddCommGroup V] [Module k V] (δ : RightComodule k H V)
  (ρ : B →ₐ[A] B ⊗[k] H) (D : Derivation k B B)

/-- A derivation commuting with the coaction commutes with the defect of equivariance. -/
theorem torsorDefect_derivation_rTensor
    (hD : ∀ b, ρ (D b) = (D : B →ₗ[k] B).rTensor H (ρ b)) (y : B ⊗[k] V) :
    δ.torsorDefect ρ ((D : B →ₗ[k] B).rTensor V y) =
      (D : B →ₗ[k] B).rTensor (V ⊗[k] H) (δ.torsorDefect ρ y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul b v =>
    simp only [torsorDefect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul,
      AlgHom.toLinearMap_apply, AlgebraTensorModule.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, Derivation.coeFn_coe, hD]
    congr 1
    generalize ρ b = r
    generalize δ.coact v = c
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add r r' hr hr' => simp only [map_add, add_tmul, hr, hr']
    | tmul p h =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' => simp only [tmul_add, map_add, hc, hc']
      | tmul u l => simp [diagonalProduct]

/-- A derivation commuting with the coaction keeps the equivariant elements. -/
theorem derivation_rTensor_mem_equivariantElements
    (hD : ∀ b, ρ (D b) = (D : B →ₗ[k] B).rTensor H (ρ b)) {y : B ⊗[k] V}
    (hy : y ∈ δ.equivariantElements ρ) :
    (D : B →ₗ[k] B).rTensor V y ∈ δ.equivariantElements ρ := by
  rw [equivariantElements, LinearMap.mem_ker] at hy ⊢
  rw [torsorDefect_derivation_rTensor δ ρ D hD, hy, map_zero]

/-- **The connection on the associated module.** -/
theorem exists_connection_equivariantElements (d : Derivation k A A)
    (hd : ∀ a, D (algebraMap A B a) = algebraMap A B (d a))
    (hD : ∀ b, ρ (D b) = (D : B →ₗ[k] B).rTensor H (ρ b)) :
    ∃ nabla : δ.equivariantElements ρ →+ δ.equivariantElements ρ,
      (∀ y, (nabla y : B ⊗[k] V) = (D : B →ₗ[k] B).rTensor V y) ∧
        ∀ (a : A) (y : δ.equivariantElements ρ), nabla (a • y) = d a • y + a • nabla y := by
  refine ⟨AddMonoidHom.mk' (fun y => ⟨(D : B →ₗ[k] B).rTensor V y,
    derivation_rTensor_mem_equivariantElements δ ρ D hD y.2⟩)
    fun y z => Subtype.ext (by simp), fun y => rfl, fun a y => Subtype.ext ?_⟩
  simp only [AddMonoidHom.mk'_apply, Submodule.coe_add, Submodule.coe_smul]
  generalize (y : B ⊗[k] V) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]; abel
  | tmul b v =>
    simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, Derivation.coeFn_coe, ← add_tmul]
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, D.leibniz, hd, smul_eq_mul,
      smul_eq_mul, add_comm, mul_comm b]

/-- A derivation keeps the elements with coefficients in a subspace that it keeps. -/
theorem derivation_rTensor_mem_range {S : Submodule k B} (hS : ∀ b ∈ S, D b ∈ S)
    {y : B ⊗[k] V} (hy : y ∈ LinearMap.range (S.subtype.rTensor V)) :
    (D : B →ₗ[k] B).rTensor V y ∈ LinearMap.range (S.subtype.rTensor V) := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨(((D : B →ₗ[k] B).restrict hS)).rTensor V z, by
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    rfl⟩

end RightComodule
