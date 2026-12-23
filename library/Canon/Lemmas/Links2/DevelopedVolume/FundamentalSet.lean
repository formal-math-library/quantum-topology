/-
The volume of a hyperbolic structure and fundamental sets.
-/
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness
import Canon.Lemmas.Links2.DevelopedVolume.PullbackMeasure
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Published2.DevelopedVolume

/-!
# The volume of a hyperbolic structure as the measure of a fundamental set

The developing map of a hyperbolic structure on `X` pulls the hyperbolic volume back to a measure on
the universal cover, invariant under the covering transformations. The volume of `X` is the measure
of every fundamental set.

## Main results

* `Published2.DevelopedVolume.developedVolume_eq_of_existsUnique`: the volume is the integral of the
  number of the points of a fundamental set that develop to a point.
* `Published2.DevelopedVolume.developedVolume_eq_of_isFundamentalDomain`: the same for a fundamental
  domain up to sets of measure zero.
-/

open Hyperbolic MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Published2.DevelopedVolume

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e)

include P in
/-- The universal cover has a countable basis of its topology. -/
theorem secondCountableTopology : SecondCountableTopology E :=
  have := P.secondCountableTopology
  have := P.simplyConnectedSpace
  Port.secondCountableTopology_of_isCoveringMap P.isQuotientCoveringMap_proj.isCoveringMap

include P in
/-- The group of covering transformations is countable. -/
theorem countable_group : Countable Γ := by
  have := secondCountableTopology P
  have := P.simplyConnectedSpace
  have hΓ := P.isQuotientCoveringMap
  have := hΓ.toContinuousConstSMul
  obtain ⟨p⟩ : Nonempty E := inferInstance
  obtain ⟨U, hU, h⟩ := hΓ.disjoint p
  have hp := mem_interior_iff_mem_nhds.2 hU
  have h1 : (univ : Set Γ).PairwiseDisjoint fun γ => γ • interior U := fun γ _ δ _ hne =>
    pairwise_disjoint_smul_of_forall_ne_one (fun γ hγ => disjoint_iff_inter_eq_empty.2 <|
      not_nonempty_iff_eq_empty.1 fun hn => hγ <| h γ <| hn.mono <|
        inter_subset_inter (image_mono interior_subset) interior_subset) hne
  exact countable_univ_iff.1 <| h1.countable_of_isOpen (fun γ _ => isOpen_interior.smul γ)
    fun γ _ => ⟨γ • p, smul_mem_smul_set hp⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The hyperbolic volume on the universal cover, pulled back by the developing map. -/
noncomputable def coverMeasure : Measure E :=
  have := secondCountableTopology P
  PullbackMeasure.pullback volume (Checks.MetricCompleteness.isLocalHomeomorph_dev P)

/-- A measurable set has the integral of the number of its points that develop to a point as its
measure. -/
theorem coverMeasure_apply {B : Set E} (hB : MeasurableSet B) :
    coverMeasure P B = ∫⁻ x, (B ∩ P.dev ⁻¹' {x}).encard :=
  have := secondCountableTopology P
  PullbackMeasure.pullback_apply volume (Checks.MetricCompleteness.isLocalHomeomorph_dev P) hB

/-- The covering transformations preserve the volume. -/
theorem smulInvariantMeasure : SMulInvariantMeasure Γ E (coverMeasure P) := by
  have := secondCountableTopology P
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  refine ⟨fun γ B hB => ?_⟩
  rw [coverMeasure_apply P (measurable_const_smul γ hB), coverMeasure_apply P hB,
    ← (UpperHalfSpace.measurePreserving_isometryEquiv (P.hol γ)).lintegral_comp
      (PullbackMeasure.measurable_encard (Checks.MetricCompleteness.isLocalHomeomorph_dev P) hB)]
  refine lintegral_congr fun x => ?_
  rw [← (MulAction.injective γ).encard_image]
  congr 2
  ext p
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, (P.dev_apply γ p).trans (congrArg _ hp.2)⟩
  · refine fun hp => ⟨γ⁻¹ • p, ⟨?_, (P.hol γ).injective ?_⟩, smul_inv_smul γ p⟩
    · rw [mem_preimage, smul_inv_smul]
      exact hp.1
    · rw [← P.dev_apply, smul_inv_smul]
      exact hp.2

/-- The volume is the supremum of the measures of the sets that are disjoint from their translates.
-/
theorem developedVolume_eq_iSup : developedVolume P =
    ⨆ B ∈ {B : Set E | MeasurableSet B ∧ ∀ γ : Γ, γ ≠ 1 → Disjoint (γ • B) B},
      coverMeasure P B := by
  rw [developedVolume, ← BorelSpace.measurable_eq (α := E)]
  exact iSup_congr fun B => iSup_congr fun hB => (coverMeasure_apply P hB.1).symm

/-- The volume is the measure of every measurable fundamental domain. -/
theorem developedVolume_eq_of_isFundamentalDomain {D : Set E} (hDm : MeasurableSet D)
    (hD : IsFundamentalDomain Γ D (coverMeasure P)) : developedVolume P = coverMeasure P D := by
  have := countable_group P
  have := secondCountableTopology P
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  have := smulInvariantMeasure P
  rw [developedVolume_eq_iSup]
  refine le_antisymm (iSup₂_le fun B hB => ?_) ?_
  · exact hD.measure_le_of_forall_disjoint hB.1.nullMeasurableSet hB.2
  · obtain ⟨B, -, hBm, hB, h⟩ := hD.exists_measurableSet_forall_disjoint hDm
    rw [← h]
    exact le_iSup₂ (f := fun B _ => coverMeasure P B) B ⟨hBm, hB⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The volume is the integral over hyperbolic space of the number of the points of a fundamental
set that develop to a point. -/
theorem developedVolume_eq_of_existsUnique {D : Set E} (hDm : MeasurableSet[borel E] D)
    (hD : ∀ p : E, ∃! γ : Γ, γ • p ∈ D) :
    developedVolume P = ∫⁻ x, (D ∩ P.dev ⁻¹' {x}).encard := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← coverMeasure_apply P hDm]
  exact developedVolume_eq_of_isFundamentalDomain P hDm (.mk' hDm.nullMeasurableSet hD)

end Published2.DevelopedVolume
