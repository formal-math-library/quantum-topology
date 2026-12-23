/-
Invariant polynomial functions of a finite linear group.
-/
import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Finite linear groups and their invariant functions

The invariant polynomial functions of a finite group of automorphisms of a vector space over an
infinite field separate its orbits, and one of them vanishes at all vectors that a nontrivial
element fixes and at the zeros of given linear forms.

## Main results

* `FurtherTheory.exists_apply_eq_of_forall_invariant`: the orbits are separated.
* `FurtherTheory.exists_invariant_free`: a function that is nonzero at free orbits only.
-/

noncomputable section

open Module

namespace FurtherTheory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W : Subgroup (V ≃ₗ[K] V)}

/-- The product of the translates of a polynomial function is invariant. -/
theorem prod_comp_mem_polynomialInvariantFunctions [Fintype W] {p : V → K}
    (hp : p ∈ polynomialFunctions K V) :
    (∏ σ : W, p ∘ σ.1) ∈ Representation.polynomialInvariantFunctions
      ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp W.subtype) := by
  refine ⟨prod_mem fun σ _ ↦ comp_mem_polynomialFunctions hp σ.1.toLinearMap, fun τ v ↦ ?_⟩
  rw [Finset.prod_apply, Finset.prod_apply]
  exact Fintype.prod_equiv (Equiv.mulRight τ) _ _ fun σ ↦ rfl

variable [Infinite K] [Finite W]

/-- Two vectors at which all invariant polynomial functions agree lie in one orbit. -/
theorem exists_apply_eq_of_forall_invariant {v w : V}
    (h : ∀ f ∈ Representation.polynomialInvariantFunctions
      ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp W.subtype), f v = f w) :
    ∃ σ ∈ W, σ v = w := by
  have := Fintype.ofFinite W
  by_contra hne
  push Not at hne
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) (fun σ : W ↦ σ.1 v - w)
    fun σ ↦ sub_ne_zero.2 (hne σ.1 σ.2)
  have hp : (fun u ↦ l u - l w) ∈ polynomialFunctions K V :=
    sub_mem (Algebra.subset_adjoin ⟨l, rfl⟩) (algebraMap_mem _ (l w))
  have hvw := h _ (prod_comp_mem_polynomialInvariantFunctions (W := W) hp)
  have h0 : (∏ σ : W, (fun u ↦ l u - l w) ∘ σ.1) w = 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : W)) (sub_self (l w))
  rw [h0, Finset.prod_apply, Finset.prod_eq_zero_iff] at hvw
  obtain ⟨σ, -, hσ⟩ := hvw
  exact hl σ ((map_sub l _ _).trans hσ)

/-- An invariant function that is nonzero only at vectors which no nontrivial element fixes and
at which given linear forms do not vanish. -/
theorem exists_invariant_free {ι : Type*} [Finite ι] {μ : ι → Dual K V} (hμ : ∀ j, μ j ≠ 0) :
    ∃ f ∈ Representation.polynomialInvariantFunctions
      ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp W.subtype), f ≠ 0 ∧
        ∀ v, f v ≠ 0 → (∀ j, μ j v ≠ 0) ∧ ∀ σ ∈ W, σ v = v → σ = 1 := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite ι
  have hσ (σ : {σ : W // σ ≠ 1}) :
      ∃ l : Dual K V, l ∘ₗ (σ.1.1.toLinearMap - LinearMap.id) ≠ 0 := by
    obtain ⟨u, hu⟩ : ∃ u, σ.1.1 u - u ≠ 0 := by
      by_contra h
      push Not at h
      exact σ.2 (Subtype.ext (LinearEquiv.ext fun u ↦ sub_eq_zero.1 (h u)))
    obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) (fun _ : Unit ↦ σ.1.1 u - u)
      fun _ ↦ hu
    exact ⟨l, fun h ↦ hl () (LinearMap.congr_fun h u)⟩
  choose l hl using hσ
  let ν : ι ⊕ {σ : W // σ ≠ 1} → Dual K V :=
    Sum.elim μ fun σ ↦ l σ ∘ₗ (σ.1.1.toLinearMap - LinearMap.id)
  have hν : ∀ j, ν j ≠ 0 := by
    rintro (j | σ)
    exacts [hμ j, hl σ]
  classical
  have hp : (∏ j, (ν j : V → K)) ∈ polynomialFunctions K V :=
    prod_mem fun j _ ↦ Algebra.subset_adjoin ⟨ν j, rfl⟩
  refine ⟨_, prod_comp_mem_polynomialInvariantFunctions (W := W) hp, fun h0 ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun q : W × (ι ⊕ {σ : W // σ ≠ 1}) ↦ ν q.2 ∘ₗ q.1.1.toLinearMap) fun q ↦ by
        by_contra h
        push Not at h
        exact hν q.2 (LinearMap.ext fun u ↦ by simpa using h (q.1.1.symm u))
    have := congrFun h0 v
    rw [Finset.prod_apply, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
    obtain ⟨σ, -, hσ⟩ := this
    rw [Function.comp_apply, Finset.prod_apply, Finset.prod_eq_zero_iff] at hσ
    obtain ⟨j, -, hj⟩ := hσ
    exact hv (σ, j) hj
  · rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at hv
    have hv1 := hv 1 (Finset.mem_univ _)
    rw [Function.comp_apply, Finset.prod_apply, Finset.prod_ne_zero_iff] at hv1
    refine ⟨fun j ↦ hv1 (Sum.inl j) (Finset.mem_univ _), fun σ hσ hσv ↦ ?_⟩
    by_contra hne
    refine hv1 (Sum.inr ⟨⟨σ, hσ⟩, fun h ↦ hne (congrArg Subtype.val h)⟩) (Finset.mem_univ _) ?_
    change l _ (σ v - v) = 0
    rw [hσv, sub_self, map_zero]

end FurtherTheory

end
