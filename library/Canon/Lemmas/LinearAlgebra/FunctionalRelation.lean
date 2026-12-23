/-
Factoring linear maps over a field, and extending functionals along a linear relation.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# Factoring linear maps over a field

Over a field, a linear map factors through any linear map whose kernel it kills.  Two
consequences are used in diagram chases on representatives:

* `Submodule.exists_linearMap_of_relation`: a functional can be transported along a linear
  relation `G ⊆ V × W` and made to vanish on a subspace `Y` of `V`, provided the obvious
  necessary condition holds;
* `Submodule.exists_linearMap_eqOn_of_inf`: a linear map which vanishes on `X ⊓ Y` agrees on `X`
  with a linear map which vanishes on `Y`.
-/

namespace LinearMap

variable {K V V' N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup N] [Module K N]

/-- Over a field, a linear map `e` which vanishes on the kernel of a linear map `f` factors
through `f`. -/
theorem exists_comp_eq_of_ker_le (f : V →ₗ[K] V') (e : V →ₗ[K] N) (h : ker f ≤ ker e) :
    ∃ E : V' →ₗ[K] N, E ∘ₗ f = e := by
  obtain ⟨E, hE⟩ := LinearMap.exists_extend
    (((ker f).liftQ e h) ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨E, LinearMap.ext fun x => ?_⟩
  have h1 := congrArg (fun g => g ⟨f x, LinearMap.mem_range_self f x⟩) hE
  simp only [coe_comp, Function.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h1
  rw [coe_comp, Function.comp_apply, h1, quotKerEquivRange_symm_apply_image]
  rfl

end LinearMap

namespace Submodule

variable {K V W N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [AddCommGroup N] [Module K N]

/-- **Extension of a functional along a linear relation.**  Let `G` be a subspace of `V × W`,
let `Y` be a subspace of `V` and let `l` be a linear map on `W` such that `l w = 0` whenever
`(v, w) ∈ G` with `v ∈ Y`.  Then there is a linear map `L` on `V` which vanishes on `Y` and
satisfies `L v = l w` for all `(v, w) ∈ G`. -/
theorem exists_linearMap_of_relation (G : Submodule K (V × W)) (Y : Submodule K V)
    (l : W →ₗ[K] N) (h : ∀ p ∈ G, p.1 ∈ Y → l p.2 = 0) :
    ∃ L : V →ₗ[K] N, (∀ y ∈ Y, L y = 0) ∧ ∀ p ∈ G, L p.1 = l p.2 := by
  obtain ⟨E, hE⟩ := LinearMap.exists_comp_eq_of_ker_le
    (Y.mkQ ∘ₗ LinearMap.fst K V W ∘ₗ G.subtype) (l ∘ₗ LinearMap.snd K V W ∘ₗ G.subtype)
    (by
      intro p hp
      rw [LinearMap.mem_ker] at hp ⊢
      exact h p.1 p.2 ((Submodule.Quotient.mk_eq_zero Y).1 hp))
  refine ⟨E ∘ₗ Y.mkQ, fun y hy => ?_, fun p hp => ?_⟩
  · rw [LinearMap.comp_apply, mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).2 hy, map_zero]
  · exact congrArg (fun g => g ⟨p, hp⟩) hE

/-- Over a field, a linear map which vanishes on the intersection of two subspaces `X` and `Y`
agrees on `X` with a linear map that vanishes on `Y`. -/
theorem exists_linearMap_eqOn_of_inf (X Y : Submodule K V) (l : V →ₗ[K] N)
    (h : ∀ x ∈ X, x ∈ Y → l x = 0) :
    ∃ L : V →ₗ[K] N, (∀ y ∈ Y, L y = 0) ∧ ∀ x ∈ X, L x = l x := by
  obtain ⟨E, hE⟩ := LinearMap.exists_comp_eq_of_ker_le (Y.mkQ ∘ₗ X.subtype) (l ∘ₗ X.subtype)
    (by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      exact h x.1 x.2 ((Submodule.Quotient.mk_eq_zero Y).1 hx))
  refine ⟨E ∘ₗ Y.mkQ, fun y hy => ?_, fun x hx => ?_⟩
  · rw [LinearMap.comp_apply, mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).2 hy, map_zero]
  · exact congrArg (fun g => g ⟨x, hx⟩) hE

end Submodule
