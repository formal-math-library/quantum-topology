/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.ReductiveDecomposition

/-!
# Invariant forms on reductive Lie algebras

The Killing form of a Lie algebra whose radical is its centre becomes nondegenerate when a form on
the centre is added to it.

## Main results

* `LieAlgebra.exists_nondegenerate_invariantForm`: a reductive Lie algebra has a nondegenerate
  invariant symmetric form.
-/

namespace LieAlgebra

variable {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [Module.Finite k g]

/-- **A reductive Lie algebra has a nondegenerate invariant symmetric form.** -/
theorem exists_nondegenerate_invariantForm (h : radical k g = center k g) :
    ∃ κ : LinearMap.BilinForm k g, κ.IsSymm ∧ κ.Nondegenerate ∧ κ.lieInvariant g := by
  have hc := LieSubmodule.isCompl_toSubmodule.2
    (isCompl_center_derivedSeries_of_radical_eq_center h)
  let p := Submodule.projectionOnto _ _ hc
  let b := Module.finBasis k (LieSubmodule.toSubmodule (center k g))
  let β : LinearMap.BilinForm k g :=
    ∑ i, (LinearMap.mul k k).compl₁₂ (b.coord i ∘ₗ p) (b.coord i ∘ₗ p)
  have hβ : ∀ x y, β x y = ∑ i, b.repr (p x) i * b.repr (p y) i := fun x y => by
    simp only [β, LinearMap.sum_apply]
    rfl
  have hp : ∀ x y : g, p ⁅x, y⁆ = 0 := fun x y =>
    Submodule.projectionOnto_apply_of_mem_right hc
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y))
  have hz : ∀ x, ∀ y ∈ center k g, killingForm k g x y = 0 := fun x y hy => by
    have : LieModule.toEnd k g g y = 0 := LinearMap.ext fun z => by
      rw [LieModule.toEnd_apply_apply, ← lie_skew, (LieModule.mem_maxTrivSubmodule k g g y).1 hy z,
        neg_zero, LinearMap.zero_apply]
    rw [killingForm_apply_apply, LieAlgebra.ad, this, LinearMap.comp_zero, map_zero]
  have hs : (killingForm k g + β).IsSymm := ⟨fun x y => by
    simp [hβ, LieModule.traceForm_comm k g g x y, mul_comm]⟩
  refine ⟨_, hs, hs.isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_, fun x y z => by
    simp [hβ, hp, LieModule.traceForm_lieInvariant k g g x y z]⟩
  -- the part of `x` in the centre is zero, as the Killing form does not see the centre
  have hx₀ : p x = 0 := b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => by
    have := hx (b i)
    rw [LinearMap.add_apply, LinearMap.add_apply, hz x _ (b i).2, hβ,
      Submodule.projectionOnto_apply_left] at this
    simpa [Finsupp.single_apply] using this)
  have hx₁ : x ∈ center k g := h ▸ killingCompl_top_le_radical k g
    ((LieIdeal.mem_killingCompl k g ⊤).2 fun y _ => by
      have := hx y
      rw [LinearMap.add_apply, LinearMap.add_apply, hβ, hx₀] at this
      rw [LieModule.traceForm_comm]
      simpa using this)
  exact congrArg Subtype.val ((Submodule.projectionOnto_apply_left hc ⟨x, hx₁⟩).symm.trans hx₀)

end LieAlgebra
