/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.SliceSuspended

/-!
# A twisting as one for a subgroup

A twisting of a space for a group is one for each of its subgroups.

## Main definitions

* `KTheory.CompactOperatorBundle.onSubgroup`: a twisting as one for a subgroup.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (K : Subgroup G)

omit [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] in
/-- The inclusion of a subgroup is continuous. -/
theorem continuous_subgroupSubtype : Continuous K.subtype :=
  continuous_subtype_val

omit [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] in
/-- A subgroup acts as its elements. -/
theorem subgroup_smul_eq {Z : Type*} [MulAction G Z] (k : K) (z : Z) : k • z = K.subtype k • z :=
  rfl

/-- A twisting as one for a subgroup. -/
def onSubgroup [ContinuousSMul K X] : CompactOperatorBundle K X H P :=
  τ.comapGroup K.subtype (continuous_subgroupSubtype K) (subgroup_smul_eq K) (subgroup_smul_eq K)

end KTheory.CompactOperatorBundle
