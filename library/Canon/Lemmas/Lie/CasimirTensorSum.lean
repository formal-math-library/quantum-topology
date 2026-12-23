/-
The Casimir tensor in dual bases.
-/
import Canon.Lie.Casimir
import Mathlib.Algebra.Lie.InvariantForm

/-!
# The Casimir tensor in dual bases
-/

open scoped TensorProduct

namespace LieAlgebra

section Module

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g] [Module.Finite K g]
  [Module.Projective K g]

/-- Contracting the first factor of the Casimir tensor with the linear form `B · z` gives
`z`. -/
theorem contract_casimirTensor (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    (z : g) : TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) (casimirTensor B)) = z := by
  rw [casimirTensor, dif_pos hB]
  have key : ∀ c : Module.Dual K g ⊗[K] g,
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z)
        (LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap c)) =
      dualTensorHom K g g c z := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul φ y =>
      have h : B ((LinearEquiv.ofBijective B hB).symm φ) = φ :=
        (LinearEquiv.ofBijective B hB).apply_symm_apply φ
      simp [h]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [key]
  have h2 : dualTensorHom K g g ((dualTensorHomEquiv K g g).symm LinearMap.id) = LinearMap.id :=
    (dualTensorHomEquiv K g g).apply_symm_apply LinearMap.id
  rw [h2, LinearMap.id_apply]

/-- A tensor is determined by the contractions of its first factor with the linear forms
`B · z`. -/
theorem ext_of_contract (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    {s s' : g ⊗[K] g}
    (h : ∀ z, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s) =
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s')) : s = s' := by
  let e : g ⊗[K] g ≃ₗ[K] (g →ₗ[K] g) :=
    (LinearEquiv.rTensor g (LinearEquiv.ofBijective B hB)).trans (dualTensorHomEquiv K g g)
  have he : ∀ (t : g ⊗[K] g) (z : g),
      e t z = TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) t) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  apply e.injective
  ext z
  rw [he, he, h]

/-- The Casimir tensor of a form `B` that induces a bijection onto the dual is `∑ i, e' i ⊗ e i`
for a basis `e` and a family `e'` with `B (e' i) (e j) = δ i j`. -/
theorem casimirTensor_eq_sum_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) (b : Module.Basis ι K g)
    (b' : ι → g) (h : ∀ i j, B (b' i) (b j) = if i = j then 1 else 0) :
    casimirTensor B = ∑ i, b' i ⊗ₜ[K] b i := by
  refine ext_of_contract B hB fun z => ?_
  rw [contract_casimirTensor B hB]
  have hz : ∀ i, B.flip z (b' i) = b.repr z i := fun i => by
    have h2 : B (b' i) = b.coord i := b.ext fun j => by
      rw [h i j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    change B (b' i) z = _
    rw [h2, Module.Basis.coord_apply]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hz]
  exact (b.sum_repr z).symm

end Module

section Lie

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [Module.Finite K g]
  [Module.Projective K g]

/-- The Casimir tensor of an invariant form is invariant under the adjoint action. -/
theorem lie_casimirTensor_of_lieInvariant (B : LinearMap.BilinForm K g)
    (hinv : B.lieInvariant g) (x : g) : ⁅x, casimirTensor B⁆ = 0 := by
  by_cases hB : Function.Bijective B
  · refine ext_of_contract B hB fun z => ?_
    have key : ∀ s : g ⊗[K] g,
        TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) ⁅x, s⁆) =
          ⁅x, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s)⁆ -
            TensorProduct.lid K g (LinearMap.rTensor g (B.flip ⁅x, z⁆) s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have h1 : B ⁅x, a⁆ z = - B a ⁅x, z⁆ := hinv x a z
        simp [TensorProduct.LieModule.lie_tmul_right, h1]
        abel
      | add a b ha hb => simp only [lie_add, map_add, ha, hb]; abel
    rw [key, contract_casimirTensor B hB, contract_casimirTensor B hB, sub_self, map_zero,
      map_zero]
  · rw [casimirTensor, dif_neg hB, lie_zero]

end Lie

end LieAlgebra
