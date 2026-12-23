/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Maps

/-!
# Twistings under a change of group

A twisting for a group `G` is one for each group that maps continuously to `G`, with the same
sections, and restriction to an invariant part of the base turns this into an equivariant map of
the algebras of sections along the homomorphism.

## Main results

* `KTheory.CompactOperatorBundle.comapGroup`: the twisting for the other group.
* `KTheory.CompactOperatorBundle.restrictGroup`: the identity of the sections as an equivariant
  map along the homomorphism.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X] [ContinuousSMul K X] [MulAction K P]
  (φ : K →* G) (hφ : Continuous φ) (hX : ∀ (k : K) (x : X), k • x = φ k • x)
  (hP : ∀ (k : K) (p : P), k • p = φ k • p)

/-- **A twisting as one for a group that maps continuously to its group**, for actions that
agree along the homomorphism. -/
def comapGroup : CompactOperatorBundle K X H P where
  proj := τ.proj
  continuous_proj := τ.continuous_proj
  act := τ.act
  act_one := τ.act_one
  act_mul := τ.act_mul
  proj_act := τ.proj_act
  exists_trivialization := τ.exists_trivialization
  proj_smul k p := by rw [hP, hX, τ.proj_smul]
  smul_act k p u := by rw [hP, hP, τ.smul_act]
  continuous_smul := (τ.continuous_smul.comp
    ((hφ.comp continuous_fst).prodMk continuous_snd)).congr fun q => (hP q.1 q.2).symm

/-- The sections as those of the twisting for the other group. -/
def restrictGroup : τ.Sections →ₙₐ[ℂ] (τ.comapGroup φ hφ hX hP).Sections where
  toFun s := Sections.mk s s.isSection
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The change of group does not change the values of a section. -/
@[simp]
theorem restrictGroup_apply (s : τ.Sections) (p : P) :
    τ.restrictGroup φ hφ hX hP s p = s p := rfl

/-- The change of group preserves the norm. -/
theorem norm_restrictGroup (s : τ.Sections) : ‖τ.restrictGroup φ hφ hX hP s‖ = ‖s‖ :=
  le_antisymm ((Sections.norm_le (norm_nonneg s)).2 fun p => s.norm_apply_le p)
    ((Sections.norm_le (norm_nonneg _)).2 fun p =>
      (τ.restrictGroup φ hφ hX hP s).norm_apply_le p)

/-- The change of group is bijective on sections. -/
theorem bijective_restrictGroup : Function.Bijective (τ.restrictGroup φ hφ hX hP) :=
  ⟨fun _ _ h => Sections.ext fun p => DFunLike.congr_fun h p,
    fun s => ⟨Sections.mk s s.isSection, Sections.ext fun _ => rfl⟩⟩

/-- The change of group is continuous. -/
theorem continuous_restrictGroup : Continuous (τ.restrictGroup φ hφ hX hP) :=
  AddMonoidHomClass.continuous_of_bound (τ.restrictGroup φ hφ hX hP) 1 fun s => by
    rw [one_mul, τ.norm_restrictGroup φ hφ hX hP s]

/-- The change of group commutes with the translations. -/
theorem isEquivariant_restrictGroup [IsTopologicalGroup G] [CompactSpace G]
    [IsTopologicalGroup K] [CompactSpace K] :
    (τ.sectionsAction.comap φ hφ).IsEquivariant (τ.comapGroup φ hφ hX hP).sectionsAction
      (τ.restrictGroup φ hφ hX hP) := fun k s => Sections.ext fun p => by
  simp [sectionsAction, AlgAction.comap, hP, map_inv]

end KTheory.CompactOperatorBundle
