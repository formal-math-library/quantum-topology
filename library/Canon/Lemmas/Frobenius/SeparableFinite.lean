/-
A separable algebra that is projective as a module is finitely generated.
-/
import Canon.Frobenius.Separable
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Separable projective algebras are finitely generated

A separable algebra `A` over a commutative ring `k` that is projective as a `k`-module is
finitely generated as a `k`-module (DeMeyer–Ingraham, *Separable algebras over commutative
rings*, Proposition II.2.1, after Villamayor–Zelinsky). Hence the finiteness clause in
`Frobenius.IsFullyDualizable` follows from the other two.

## Main results

* `Frobenius.IsSeparableAlgebra.finite_of_projective`
* `Frobenius.isFullyDualizable_iff`
-/

open scoped TensorProduct

namespace Frobenius

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A separable `k`-algebra that is projective as a `k`-module is finitely generated as a
`k`-module.

Take a separability element `e = ∑ xⱼ ⊗ yⱼ` and a dual family `(p, fₚ)` of the projective
module `A`, so that `y = ∑ₚ fₚ(y) • p`, and let `Φ(u)(p) = (id ⊗ fₚ) u` for `u : A ⊗ A`. Since
`Φ((a ⊗ 1) * u)(p) = a * Φ(u)(p)` and `(a ⊗ 1) * e = e * (1 ⊗ a)`, the support of
`Φ(e * (1 ⊗ a))` lies in the finite support `S` of `Φ(e)`, whatever `a` is. Multiplying out,
`a = ∑_{p ∈ S} ∑ⱼ fₚ(yⱼ * a) • (xⱼ * p)`, so the finitely many `xⱼ * p` span `A`. -/
theorem IsSeparableAlgebra.finite_of_projective (h : IsSeparableAlgebra k A)
    [Module.Projective k A] : Module.Finite k A := by
  classical
  obtain ⟨e, hc, he⟩ := h
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective k A›
  let Φ : A ⊗[k] A →ₗ[k] (A →₀ A) :=
    (TensorProduct.finsuppScalarRight k k A A).toLinearMap ∘ₗ s.lTensor A
  let Ψ : (A →₀ A) →ₗ[k] A := Finsupp.lsum k (fun p => LinearMap.mulRight k p)
  have hΦt : ∀ (x y p : A), Φ (x ⊗ₜ[k] y) p = s y p • x := fun x y p => by
    simp [Φ, TensorProduct.finsuppScalarRight_apply_tmul_apply]
  have hs' : ∀ y : A, (s y).sum (fun p c => c • p) = y := fun y => by
    have := congrArg (fun f => f y) hs
    simpa [Finsupp.linearCombination_apply] using this
  have hΨΦ : ∀ u : A ⊗[k] A, Ψ (Φ u) = LinearMap.mul' k A u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [Φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, TensorProduct.finsuppScalarRight_apply_tmul, LinearMap.mul'_apply]
      rw [map_finsuppSum]
      conv_rhs => rw [← hs' y]
      simp only [Ψ, Finsupp.lsum_single, LinearMap.mulRight_apply, Finsupp.sum, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hΦ : ∀ (a : A) (u : A ⊗[k] A) (p : A), Φ ((a ⊗ₜ[k] (1 : A)) * u) p = a * Φ u p := by
    intro a u p
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hΦt]
    | add u v hu hv => simp only [mul_add, map_add, Finsupp.add_apply, hu, hv]
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset e
  set e := T.sum fun t => t.1 ⊗ₜ[k] t.2 with he_def
  refine ⟨⟨Finset.image₂ (fun (t : A × A) (p : A) => t.1 * p) T (Φ e).support, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  have hmul : ∀ u : A ⊗[k] A,
      LinearMap.mul' k A (u * ((1 : A) ⊗ₜ[k] a)) = LinearMap.mul' k A u * a := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mul_assoc]
    | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  have key : a = Ψ (Φ (e * ((1 : A) ⊗ₜ[k] a))) := by rw [hΨΦ, hmul, he, one_mul]
  have hsupp : ∀ p, p ∉ (Φ e).support → Φ (e * ((1 : A) ⊗ₜ[k] a)) p = 0 := by
    intro p hp
    rw [← hc a, hΦ, Finsupp.notMem_support_iff.1 hp, mul_zero]
  have hval : ∀ p, Φ (e * ((1 : A) ⊗ₜ[k] a)) p = T.sum fun t => s (t.2 * a) p • t.1 := by
    intro p
    rw [he_def, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hΦt]
  rw [key]
  simp only [Ψ, Finsupp.lsum_apply, Finsupp.sum, LinearMap.mulRight_apply]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hpS : p ∈ (Φ e).support := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hp) (hsupp p h)
  rw [hval, Finset.sum_mul]
  refine Submodule.sum_mem _ fun t ht => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image₂_of_mem ht hpS))

/-- An algebra is fully dualizable exactly when it is separable and projective as a module:
finite generation is then automatic. -/
theorem isFullyDualizable_iff :
    IsFullyDualizable k A ↔ IsSeparableAlgebra k A ∧ Module.Projective k A :=
  ⟨fun h => ⟨h.separable, h.projective⟩, fun h =>
    have := h.2
    ⟨h.1, h.2, h.1.finite_of_projective⟩⟩

end Frobenius
