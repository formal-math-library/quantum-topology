/-
Quotient covering maps under an equivariant homeomorphism of the covering space.
-/
import Mathlib.Topology.Covering.Quotient

/-!
# Equivariant homeomorphisms of covering spaces

Let `p : E → X` be a quotient covering map for the action of a group `Γ` on `E`. A homeomorphism of
`E` onto a space `E'` that carries the action of `Γ` to that of a group `Γ'` makes the composite
`E' → E → X` a quotient covering map for the action of `Γ'`.
-/

open Topology

namespace Published2.DevelopingTransport

variable {X E E' Γ Γ' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [Group Γ] [Group Γ'] [MulAction Γ E] [MulAction Γ' E']

/-- The inverse of an equivariant homeomorphism is equivariant. -/
theorem symm_smul (f : E ≃ₜ E') (φ : Γ ≃* Γ') (hf : ∀ γ p, f (γ • p) = φ γ • f p) (γ' : Γ')
    (p' : E') : f.symm (γ' • p') = φ.symm γ' • f.symm p' := by
  rw [f.symm_apply_eq, hf, φ.apply_symm_apply, f.apply_symm_apply]

/-- An equivariant homeomorphism carries a quotient covering map to a quotient covering map. -/
theorem isQuotientCoveringMap_comp_symm {p : E → X} (hp : IsQuotientCoveringMap p Γ)
    (f : E ≃ₜ E') (φ : Γ ≃* Γ') (hf : ∀ γ q, f (γ • q) = φ γ • f q) :
    IsQuotientCoveringMap (p ∘ f.symm) Γ' where
  toIsQuotientMap := hp.toIsQuotientMap.comp f.symm.isQuotientMap
  continuous_const_smul γ' := by
    have h : (fun q' : E' => γ' • q') = fun q' => f (φ.symm γ' • f.symm q') := funext fun q' => by
      rw [← symm_smul f φ hf, f.apply_symm_apply]
    rw [h]
    exact f.continuous.comp ((hp.continuous_const_smul _).comp f.symm.continuous)
  apply_eq_iff_mem_orbit {x y} := by
    rw [Function.comp_apply, Function.comp_apply, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨φ γ, f.symm.injective ?_⟩
      rw [← hγ]
      exact (symm_smul f φ hf _ _).trans (by rw [φ.symm_apply_apply])
    · rintro ⟨γ', rfl⟩
      exact ⟨φ.symm γ', (symm_smul f φ hf _ _).symm⟩
  disjoint q' := by
    obtain ⟨U, hU, h⟩ := hp.disjoint (f.symm q')
    refine ⟨f.symm ⁻¹' U, f.symm.continuous.continuousAt hU, fun γ' => ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine φ.symm.map_eq_one_iff.1 (h _ ⟨_, ⟨_, hx, rfl⟩, ?_⟩)
    rw [Set.mem_preimage, symm_smul f φ hf] at hy
    exact hy

end Published2.DevelopingTransport
