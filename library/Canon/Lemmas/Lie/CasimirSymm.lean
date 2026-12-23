import Canon.Lemmas.Lie.CasimirTensorSum
import Canon.Lie.InvariantTensor
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The Casimir tensor of a symmetric invariant form is a symmetric invariant tensor

For a bilinear form `B` on a finitely generated projective module `g` over a commutative ring,
exchanging the two arguments of `B` exchanges the two factors of the Casimir tensor of `B`; so
the Casimir tensor of a symmetric form is symmetric.  With the invariance of the Casimir tensor
of an invariant form (`LieAlgebra.lie_casimirTensor_of_lieInvariant`) this makes the Casimir
tensor of a symmetric invariant form on a Lie algebra a symmetric invariant tensor
(`LieAlgebra.isSymmInvariantTensor_casimirTensor_of_isSymm`).
-/

open scoped TensorProduct

namespace LieAlgebra

section Module

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g] [Module.Finite K g]
  [Module.Projective K g]

/-- Exchanging the arguments of a form exchanges the two factors of its Casimir tensor. -/
theorem casimirTensor_flip_eq_comm (B : LinearMap.BilinForm K g) :
    casimirTensor B.flip = TensorProduct.comm K g g (casimirTensor B) := by
  have hff : B.flip.flip = B := by
    ext x y; simp
  by_cases hB : Function.Bijective B
  · have hB' : Function.Bijective B.flip :=
      (LinearMap.IsPerfPair.of_bijective B hB).bijective_right
    refine (ext_of_contract B.flip hB' fun z => ?_).symm
    rw [contract_casimirTensor B.flip hB', hff]
    have key : ∀ (c : Module.Dual K g ⊗[K] g) (x : g),
        B (TensorProduct.lid K g (LinearMap.rTensor g (B z)
          (TensorProduct.comm K g g
            (LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap c)))) x =
        B z (dualTensorHom K g g c x) := by
      intro c x
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul φ y =>
        have h : B ((LinearEquiv.ofBijective B hB).symm φ) = φ :=
          (LinearEquiv.ofBijective B hB).apply_symm_apply φ
        simp [h, mul_comm]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    apply hB.1
    ext x
    rw [casimirTensor, dif_pos hB, key]
    have h2 : dualTensorHom K g g ((dualTensorHomEquiv K g g).symm LinearMap.id) =
        LinearMap.id := (dualTensorHomEquiv K g g).apply_symm_apply LinearMap.id
    rw [h2, LinearMap.id_apply]
  · have hB' : ¬ Function.Bijective B.flip := fun h =>
      hB (hff ▸ (LinearMap.IsPerfPair.of_bijective B.flip h).bijective_right)
    rw [casimirTensor, dif_neg hB', casimirTensor, dif_neg hB, map_zero]

/-- The Casimir tensor of a symmetric form is fixed by the exchange of the two factors. -/
theorem comm_casimirTensor_of_isSymm (B : LinearMap.BilinForm K g) (hs : B.IsSymm) :
    TensorProduct.comm K g g (casimirTensor B) = casimirTensor B := by
  have hflip : B.flip = B := by
    ext x y; simp [hs.eq y x]
  rw [← casimirTensor_flip_eq_comm, hflip]

end Module

section Lie

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [Module.Finite K g]
  [Module.Projective K g]

/-- The Casimir tensor of a symmetric invariant form on a Lie algebra is a symmetric invariant
tensor. -/
theorem isSymmInvariantTensor_casimirTensor_of_isSymm (B : LinearMap.BilinForm K g)
    (hs : B.IsSymm) (hinv : B.lieInvariant g) : IsSymmInvariantTensor K (casimirTensor B) :=
  ⟨comm_casimirTensor_of_isSymm B hs, lie_casimirTensor_of_lieInvariant B hinv⟩

end Lie

end LieAlgebra
