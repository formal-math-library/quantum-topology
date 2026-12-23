/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomClass.ThomSquare

/-!
# When all free generators are Thom classes

Let a compact group act on a real vector space that has equivariant spinors.  Every free generator
of its equivariant `K`-group with compact supports is the Thom class of a module of spinors exactly
when the units of the representation ring are characters, up to sign.  So the groups of this kind,
the connected ones among them, are those for which the Thom classes are just the free generators.

## Main results

* `KTheory.SpinorModule.forall_isFreeGenerator_iff`: the criterion.
-/

namespace KTheory

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]

/-- **All free generators are Thom classes**, on a representation that has spinors, exactly when the
units of the representation ring of the group are characters, up to sign. -/
theorem SpinorModule.forall_isFreeGenerator_iff {q : V → ℝ} (S : SpinorModule K V q) :
    (∀ u : ScalarK K V, IsFreeGenerator u → ∃ S' : SpinorModule K V q, u = S'.thomClass) ↔
      HasCharacterUnits K := by
  refine ⟨fun h r r' hr => ?_, fun h u hu => h.exists_eq_thomClass hu S⟩
  have hS := S.isFreeGenerator_thomClass_of_compact
  obtain ⟨S', hS'⟩ := h _ (hS.repAct_unit hr)
  have hS₁ := S'.isFreeGenerator_thomClass_of_compact.1
  obtain ⟨χ, hχ, h₁⟩ := S.exists_thomClass_eq S'
  refine ⟨χ, hχ, h₁.imp (fun h₁ => (hS.2 _ hS₁).unique hS' h₁.symm)
    fun h₁ => (hS.2 _ hS₁).unique hS' ?_⟩
  rw [map_neg, AddMonoidHom.neg_apply]
  exact h₁.symm

end KTheory
