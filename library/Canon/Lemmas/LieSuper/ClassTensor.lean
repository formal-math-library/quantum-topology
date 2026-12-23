import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.VogelCharacter
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The tensor of a class of Jacobi diagrams in the tensor power of a Lie superalgebra

`LieSuperalgebraB.diagramTensor` gives the tensor of a class of Jacobi diagrams with `m` numbered
legs by its coordinates in a homogeneous basis. The coordinates in all bases are those of one
element of the `m`-th tensor power of the Lie superalgebra.

## Main results

* `LieSuperalgebraB.existsUnique_linearMap_diagramTensor`: there is exactly one linear map from
  the space of diagrams to the tensor power whose values have these coordinates.
-/

open scoped TensorProduct

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The tensor `T_g` is a linear map into the `m`-th tensor power of the Lie superalgebra `g`: there
is exactly one linear map from the space of Jacobi diagrams with `m` numbered legs to the tensor
power such that, in every homogeneous basis `b`, the coefficients of the value at `x` at the basis
tensors `b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))` are the values of `LieSuperalgebraB.diagramTensor`. -/
theorem existsUnique_linearMap_diagramTensor [FiniteDimensional K L] (k : Type*) [CommRing k]
    [Algebra k K] (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (m : ℕ) :
    ∃! T : Jacobi.Space k (Fin m) →ₗ[k] ⨂[K] _ : Fin m, L,
      ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)) (x : Jacobi.Space k (Fin m)),
        T x = ∑ a : Fin m → Fin d,
          g.diagramTensor k B b m x a • PiTensorProduct.tprod K fun i => b.basis (a i) := by
  obtain ⟨d₀, ⟨b₀⟩⟩ := nonempty_homogeneousBasis g
  refine ⟨{ toFun := fun x => ∑ a : Fin m → Fin d₀,
              g.diagramTensor k B b₀ m x a • PiTensorProduct.tprod K fun i => b₀.basis (a i)
            map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [Finset.smul_sum] }, fun d b x => ?_, fun T hT => ?_⟩
  · have expand (a' : Fin m → Fin d₀) :
        (PiTensorProduct.tprod K fun i => b₀.basis (a' i)) = ∑ a : Fin m → Fin d,
          (∏ i, b.basis.repr (b₀.basis (a' i)) (a i)) •
            PiTensorProduct.tprod K fun i => b.basis (a i) := by
      conv_lhs =>
        enter [2, i]
        rw [← b.basis.sum_repr (b₀.basis (a' i))]
      rw [MultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun a _ => MultilinearMap.map_smul_univ _ _ _
    show ∑ a' : Fin m → Fin d₀, _ = _
    simp_rw [expand, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul, ← coordChange_diagramTensor k (b := b) (b' := b₀)]
    rfl
  · exact LinearMap.ext fun x => hT d₀ b₀ x

end LieSuperalgebraB
