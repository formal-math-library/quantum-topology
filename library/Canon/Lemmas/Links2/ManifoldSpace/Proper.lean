import Canon.Lemmas.Links2.ManifoldSpace.Family
import Canon.Published2.ManifoldSpace.Proper
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous families of submanifolds that are proper over a vector space: a criterion

A continuous family of closed submanifolds is proper over a vector space when the parts of the
members over a bounded set are bounded, locally uniformly in the parameter.

## Main results

* `Published2.ManifoldSpace.isProperFamily_iff`: this criterion.
* `Published2.ManifoldSpace.IsProperFamily.comp`: pullback along a continuous map of parameters.
-/

open Set Filter
open scoped Topology

namespace Published2.ManifoldSpace

variable {P Q V B : Type*} [TopologicalSpace P] [TopologicalSpace Q] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ∞} {d : ℕ} {q : V →L[ℝ] B}
  {M : P → Set V}

/-- The members of a proper family are bounded over a bounded set, locally uniformly in the
parameter. -/
theorem IsProperFamily.exists_bound [FiniteDimensional ℝ B] (h : IsProperFamily n d q M) (p₀ : P)
    (R : ℝ) : ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ M p, ‖q x‖ ≤ R → ‖x‖ ≤ C := by
  have : ProperSpace B := FiniteDimensional.proper ℝ B
  let F : {z : P × V // z.2 ∈ M z.1} → P × B := fun z => (z.1.1, q z.1.2)
  have hK : IsCompact ({p₀} ×ˢ Metric.closedBall (0 : B) R) :=
    isCompact_singleton.prod (isCompact_closedBall _ _)
  have hF : IsCompact (F ⁻¹' ({p₀} ×ˢ Metric.closedBall (0 : B) R)) :=
    h.isProperMap.isCompact_preimage hK
  have hnorm : Continuous fun z : {z : P × V // z.2 ∈ M z.1} => ‖z.1.2‖ :=
    (continuous_snd.comp continuous_subtype_val).norm
  obtain ⟨C, hC⟩ := (hF.image hnorm).bddAbove
  have hA : IsClosed (F '' {z | C + 1 ≤ ‖z.1.2‖}) :=
    h.isProperMap.isClosedMap _ (isClosed_le continuous_const hnorm)
  obtain ⟨u, v, hu, -, hpu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : B) R) hA.isOpen_compl (by
      rintro y hy ⟨z, hz, rfl⟩
      have := hC ⟨z, hy, rfl⟩
      exact absurd (hz.trans this) (by simp))
  refine ⟨C + 1, mem_of_superset (hu.mem_nhds (hpu rfl)) fun p hp x hx hxR => ?_⟩
  by_contra hlt
  exact huv (mk_mem_prod hp (hv (mem_closedBall_zero_iff.2 hxR)))
    ⟨⟨(p, x), hx⟩, (not_le.1 hlt).le, rfl⟩

/-- A continuous family of closed submanifolds is proper over `B` exactly when the parts of the
members over a bounded set are bounded, locally uniformly in the parameter. -/
theorem isProperFamily_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] :
    IsProperFamily n d q M ↔ IsContinuousFamily n d univ M ∧
      ∀ p₀ R, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ M p, ‖q x‖ ≤ R → ‖x‖ ≤ C := by
  refine ⟨fun h => ⟨h.toIsContinuousFamily, h.exists_bound⟩, fun ⟨h, hb⟩ => ⟨h, ?_⟩⟩
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine isProperMap_iff_ultrafilter.2 ⟨by fun_prop, fun 𝒰 y hy => ?_⟩
  obtain ⟨p₀, b₀⟩ := y
  obtain ⟨C, hC⟩ := hb p₀ (‖b₀‖ + 1)
  rw [nhds_prod_eq, tendsto_prod_iff'] at hy
  have h1 : Tendsto (fun z : {z : P × V // z.2 ∈ M z.1} => z.1.1) 𝒰 (𝓝 p₀) := hy.1
  have h2 : Tendsto (fun z : {z : P × V // z.2 ∈ M z.1} => q z.1.2) 𝒰 (𝓝 b₀) := hy.2
  have hball : ∀ᶠ z : {z : P × V // z.2 ∈ M z.1} in 𝒰, z.1.2 ∈ Metric.closedBall (0 : V) C := by
    filter_upwards [h1.eventually hC, h2.norm.eventually (gt_mem_nhds (lt_add_one ‖b₀‖))]
      with z hz hzR
    exact mem_closedBall_zero_iff.2 (hz _ z.2 hzR.le)
  let f : {z : P × V // z.2 ∈ M z.1} → V := fun z => z.1.2
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : V) C).ultrafilter_le_nhds (𝒰.map f)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 hball))
  have h3 : Tendsto f 𝒰 (𝓝 x₀) := hx₀
  have h4 : Tendsto (fun z : {z : P × V // z.2 ∈ M z.1} => z.1) 𝒰 (𝓝 (p₀, x₀)) :=
    h1.prodMk_nhds h3
  have hmem : x₀ ∈ M p₀ := h.mem_of_mem_closure (p₀, x₀)
    (mem_closure_of_tendsto h4 (Eventually.of_forall fun z => z.2)) trivial
  refine ⟨⟨(p₀, x₀), hmem⟩, ?_, ?_⟩
  · exact congrArg (Prod.mk p₀) (tendsto_nhds_unique ((q.continuous.tendsto x₀).comp h3) h2)
  · rw [nhds_subtype_eq_comap]
    exact tendsto_iff_comap.1 h4

/-- A proper family pulled back along a continuous map of parameters. -/
theorem IsProperFamily.comp [FiniteDimensional ℝ V] [FiniteDimensional ℝ B]
    (h : IsProperFamily n d q M) {g : Q → P} (hg : Continuous g) :
    IsProperFamily n d q fun r => M (g r) := by
  refine isProperFamily_iff.2 ⟨h.toIsContinuousFamily.comp hg, fun r R => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound (g r) R
  exact ⟨C, hg.continuousAt.eventually hC⟩

end Published2.ManifoldSpace
