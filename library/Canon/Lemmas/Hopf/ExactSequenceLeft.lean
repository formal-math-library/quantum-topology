/-
Short exact sequences of Hopf algebras, with the coinvariants on the left.
-/
import Canon.Hopf.ExactSequence
import Canon.Lemmas.Hopf.BialgHomAntipode

/-!
# Exact sequences of Hopf algebras and coinvariants on the left

In a short exact sequence `k → K → A → B → k` of Hopf algebras the first end `K` is the algebra of
coinvariants of the map `π : A → B`.  `Hopf.IsShortExact` takes the coinvariants on the right,
Andruskiewitsch and Devoto take them on the left.

## Main results

* `Hopf.isShortExact_iff_left`: the exact sequences are the same if the antipode of `A` is
  injective and maps `K` onto `K`.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace Hopf

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
  {K : Subalgebra k A} {π : A →ₐc[k] B}

/-- The antipode carries coinvariants on the left to coinvariants on the right. -/
theorem lTensor_comul_antipode {x : A}
    (h : (π : A →ₗ[k] B).rTensor A (comul x) = 1 ⊗ₜ[k] x) :
    (π : A →ₗ[k] B).lTensor A (comul (antipode k x)) = antipode k x ⊗ₜ[k] 1 := by
  have key (t : A ⊗[k] A) : (π : A →ₗ[k] B).lTensor A
      (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A t)) =
      TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k B A ((π : A →ₗ[k] B).rTensor A t)) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [bialgHom_antipode]
  rw [comul_antipode, key, h]
  simp

/-- The antipode carries coinvariants on the right to coinvariants on the left. -/
theorem rTensor_comul_antipode {x : A}
    (h : (π : A →ₗ[k] B).lTensor A (comul x) = x ⊗ₜ[k] 1) :
    (π : A →ₗ[k] B).rTensor A (comul (antipode k x)) = 1 ⊗ₜ[k] antipode k x := by
  have key (t : A ⊗[k] A) : (π : A →ₗ[k] B).rTensor A
      (TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A t)) =
      TensorProduct.map (antipode k) (antipode k)
        (TensorProduct.comm k A B ((π : A →ₗ[k] B).lTensor A t)) := by
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b => simp [bialgHom_antipode]
  rw [comul_antipode, key, h]
  simp

/-- **Coinvariants on the left.** A Hopf subalgebra `K` of `A` and a surjective homomorphism `π`
with kernel `A K⁺` form a short exact sequence exactly when `K` is the algebra of the `x` with
`(π ⊗ 1) (Δ x) = 1 ⊗ x`, if the antipode of `A` is injective and maps `K` onto `K`, as it does for
a finite-dimensional `K`. -/
theorem isShortExact_iff_left (hS : Function.Injective (antipode k : A →ₗ[k] A))
    (hK : ∀ y ∈ K, ∃ z ∈ K, antipode k z = y) :
    IsShortExact K π ↔ IsHopfSubalgebra K ∧ Function.Surjective π ∧
      (∀ x, π x = 0 ↔
        x ∈ Submodule.span k {w | ∃ a, ∃ y ∈ K, (counit y : k) = 0 ∧ w = a * y}) ∧
      ∀ x, x ∈ K ↔ (π : A →ₗ[k] B).rTensor A (comul x) = 1 ⊗ₜ[k] x := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, Submodule.ext fun x => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := hK x hx
    refine rTensor_comul_antipode (BialgHom.mem_hopfKernel.1 ?_)
    rwa [h4]
  · obtain ⟨y, hy, hyx⟩ := hK (antipode k x) (by
      rw [← Subalgebra.mem_toSubmodule, ← h4, BialgHom.mem_hopfKernel]
      exact lTensor_comul_antipode hx)
    exact hS hyx ▸ hy
  · rw [BialgHom.mem_hopfKernel, Subalgebra.mem_toSubmodule]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hK (antipode k x) ((h4 _).2 (rTensor_comul_antipode hx))
      exact hS hyx ▸ hy
    · obtain ⟨z, hz, rfl⟩ := hK x hx
      exact lTensor_comul_antipode ((h4 z).1 hz)

end Hopf
