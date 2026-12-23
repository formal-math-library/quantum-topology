/-
Contraction of the second leg of a two-tensor against a linear functional.
-/
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Contracting the second leg of a two-tensor

For a module `M` over a commutative ring `k` and `Q = ∑ xᵢ ⊗ yᵢ` in `M ⊗[k] M`, the linear map
`Hopf.contractSnd k Q` sends a functional `f` on `M` to `(id ⊗ f)(Q) = ∑ f(yᵢ) xᵢ`. For a
two-tensor of a Hopf algebra this is the Drinfeld–Reshetikhin map of `Q`.

* `Hopf.bijective_contractSnd_sum_basis`: if `Q = ∑ bᵢ ⊗ b'ᵢ` for two finite bases `b`, `b'`,
  the contraction is bijective.
* `Hopf.exists_basis_of_bijective_contractSnd`: conversely, if the contraction of `Q` is
  bijective and `b'` is a finite basis, then `Q = ∑ bᵢ ⊗ b'ᵢ` for a basis `b`.
-/

open TensorProduct

namespace Hopf

variable (k : Type*) {M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

/-- The contraction `Q ↦ (f ↦ (id ⊗ f)(Q))` of the second leg of a two-tensor against a
functional, as a bilinear map. -/
noncomputable def contractSnd : M ⊗[k] M →ₗ[k] Module.Dual k M →ₗ[k] M :=
  ((LinearMap.lTensorHom M).flip : M ⊗[k] M →ₗ[k] Module.Dual k M →ₗ[k] M ⊗[k] k).compr₂
    (TensorProduct.rid k M).toLinearMap

variable {k}

/-- The contraction is `(id ⊗ f)` followed by the identification `M ⊗ k = M`. -/
theorem contractSnd_apply (Q : M ⊗[k] M) (f : Module.Dual k M) :
    contractSnd k Q f = TensorProduct.rid k M (f.lTensor M Q) := rfl

/-- The contraction of a pure tensor: `(id ⊗ f)(x ⊗ y) = f(y) x`. -/
@[simp]
theorem contractSnd_tmul (x y : M) (f : Module.Dual k M) :
    contractSnd k (x ⊗ₜ[k] y) f = f y • x := by
  simp [contractSnd_apply]

/-- If `Q = ∑ bᵢ ⊗ b'ᵢ` for two finite bases, the contraction of `Q` is bijective. -/
theorem bijective_contractSnd_sum_basis {ι : Type*} [Fintype ι] (b b' : Module.Basis ι k M) :
    Function.Bijective (contractSnd k (∑ i, b i ⊗ₜ[k] b' i)) := by
  have h : ∀ f : Module.Dual k M,
      contractSnd k (∑ i, b i ⊗ₜ[k] b' i) f = ∑ i, f (b' i) • b i := by
    intro f
    simp [map_sum]
  constructor
  · intro f f' hff'
    rw [h, h] at hff'
    have h2 := congrArg (fun x => (b.repr x : ι → k)) hff'
    simp only [Module.Basis.repr_sum_self] at h2
    exact b'.ext fun i => congrFun h2 i
  · intro x
    refine ⟨b'.constr k fun i => b.repr x i, ?_⟩
    rw [h]
    simp only [Module.Basis.constr_basis]
    exact b.sum_repr x

/-- Expansion of the second leg of a two-tensor in a finite basis `b'`:
`Q = ∑ (id ⊗ b'ᵢ*)(Q) ⊗ b'ᵢ`. -/
theorem sum_contractSnd_coord_tmul {ι : Type*} [Fintype ι] (b' : Module.Basis ι k M)
    (Q : M ⊗[k] M) : ∑ i, contractSnd k Q (b'.coord i) ⊗ₜ[k] b' i = Q := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [contractSnd_tmul, Module.Basis.coord_apply]
    simp_rw [smul_tmul, ← tmul_sum, b'.sum_repr]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib, hx, hy]

/-- If the contraction of `Q` is bijective and `b'` is a finite basis, then `Q = ∑ bᵢ ⊗ b'ᵢ`
for a basis `b`. -/
theorem exists_basis_of_bijective_contractSnd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b' : Module.Basis ι k M) {Q : M ⊗[k] M} (hQ : Function.Bijective (contractSnd k Q)) :
    ∃ b : Module.Basis ι k M, Q = ∑ i, b i ⊗ₜ[k] b' i := by
  refine ⟨b'.dualBasis.map (LinearEquiv.ofBijective (contractSnd k Q) hQ), ?_⟩
  conv_lhs => rw [← sum_contractSnd_coord_tmul b' Q]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end Hopf
