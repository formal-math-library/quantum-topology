import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex

/-!
# Lagrangian subspaces

Some proofs call a subspace of a real space with a bilinear form Lagrangian when it equals its own
orthogonal (`Canon.IsLagrangian`); officially it is a maximal totally isotropic subspace
(`LinearMap.BilinForm.IsLagrangianB`). For alternating forms, those of the proofs, this is the same.
For any form the first condition implies the second, and the product of real numbers, which is
symmetric, separates them.

## Main results

* `Published3.Links.isLagrangian_iff_isLagrangianB`: the two notions agree for alternating forms.
* `Published3.Links.isLagrangian_iff_isLagrangianB_and`: what has to be added for other forms.
* `Published3.Links.isLagrangianB_bot_and_not_isLagrangian`: they differ for a symmetric form.
-/

namespace Published3.Links

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {L : Submodule ℝ V}

/-- **Lagrangian subspaces.** For an alternating form a subspace equals its own orthogonal exactly
when it is a maximal totally isotropic subspace. -/
theorem isLagrangian_iff_isLagrangianB (hω : ω.IsAlt) :
    Canon.IsLagrangian ω L ↔ ω.IsLagrangianB L :=
  hω.isLagrangian_iff_orthogonal_eq.symm

/-- For an arbitrary bilinear form a subspace equals its own orthogonal exactly when it is a maximal
totally isotropic subspace and contains every vector to which it is orthogonal. -/
theorem isLagrangian_iff_isLagrangianB_and :
    Canon.IsLagrangian ω L ↔ ω.IsLagrangianB L ∧ ∀ x, (∀ a ∈ L, ω a x = 0) → x ∈ L := by
  constructor
  · intro h
    have hmem : ∀ x, x ∈ L ↔ ∀ a ∈ L, ω a x = 0 := fun x => by
      conv_lhs => rw [← h]
      exact LinearMap.BilinForm.mem_orthogonal_iff
    exact ⟨⟨fun a ha b hb => (hmem b).1 hb a ha,
      fun L' hL hL' x hx => (hmem x).2 fun a ha => hL' a (hL ha) x hx⟩, fun x => (hmem x).2⟩
  · rintro ⟨h, hmem⟩
    refine le_antisymm (fun x hx => hmem x fun a ha => ?_) fun x hx => ?_
    · exact LinearMap.BilinForm.mem_orthogonal_iff.1 hx a ha
    · exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun a ha => h.1 a ha x hx

/-- For the product of real numbers, a symmetric form, the zero subspace is a maximal totally
isotropic subspace but not its own orthogonal. -/
theorem isLagrangianB_bot_and_not_isLagrangian :
    LinearMap.BilinForm.IsLagrangianB (LinearMap.mul ℝ ℝ) ⊥ ∧
      ¬ Canon.IsLagrangian (LinearMap.mul ℝ ℝ) ⊥ := by
  refine ⟨⟨fun a ha b _ => ?_, fun L' _ hL' x hx => ?_⟩, fun h => ?_⟩
  · rw [(Submodule.mem_bot ℝ).1 ha, map_zero, LinearMap.zero_apply]
  · exact (Submodule.mem_bot ℝ).2 (mul_self_eq_zero.1 (hL' x hx x hx))
  · refine one_ne_zero (α := ℝ) ((Submodule.mem_bot ℝ).1 ?_)
    exact (isLagrangian_iff_isLagrangianB_and.1 h).2 1 fun a ha => by
      rw [(Submodule.mem_bot ℝ).1 ha, map_zero, LinearMap.zero_apply]

end Published3.Links
