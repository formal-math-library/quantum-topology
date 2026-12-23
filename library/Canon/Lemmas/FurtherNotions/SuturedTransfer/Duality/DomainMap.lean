/-
Every periodic domain is dual to a map to the circle.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapRegions
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.CircleExtend
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.LocalSplit
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.ZeroDomain

/-!
# The map to the circle of a periodic domain

Off the zeros of the gradient-like field the manifold is covered by the points that come from the
bottom, those that come from the top and those whose trajectories pass the surface close to a
crossing.  A periodic domain and its splitting near the crossings give integers on the common parts
of these sets, hence a map to the circle.

## Main results

* `FurtherNotions.SuturedTransfer.exists_map_of_isPeriodicDomain`: every periodic domain is dual to a
  map to the circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {P : D.Surface → ℤ}

/-- The surface carries the topology of the middle level. -/
theorem map_inclusion_nhds (z : D.Surface) :
    map D.inclusion (𝓝 z) = 𝓝[{q | D.height q = 0}] D.inclusion z := by
  have h1 := D.isEmbedding.map_nhds_eq z
  rwa [show range D.inclusion = (𝓡∂ 3).interior M ∩ {q | D.height q = 0} from D.range_inclusion,
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds
      ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds
        (D.range_inclusion.subset (mem_range_self z)).1))] at h1

/-- Integers on the surface, put to zero elsewhere, are locally constant on the middle level where
they are on the surface. -/
theorem eventually_extend {k : D.Surface → ℤ} {z : D.Surface} (h : ∀ᶠ w in 𝓝 z, k w = k z) :
    ∀ᶠ m in 𝓝[{q | D.height q = 0}] D.inclusion z,
      extend D.inclusion k 0 m = extend D.inclusion k 0 (D.inclusion z) := by
  rw [← map_inclusion_nhds, eventually_map]
  filter_upwards [h] with w hw
  rw [D.isEmbedding.injective.extend_apply, D.isEmbedding.injective.extend_apply, hw]

/-- The domain, put to zero elsewhere, is locally constant on the middle level off the circles. -/
theorem eventually_extend_domain (hP : IsPeriodicDomain univ (circleSet D.lower)
    (circleSet D.upper) D.outerRegions P) {m : M}
    (hm : m ∉ D.inclusion '' (circleSet D.lower ∪ circleSet D.upper)) (hm0 : D.height m = 0) :
    ∀ᶠ q in 𝓝[{q | D.height q = 0}] m,
      extend D.inclusion P 0 q = extend D.inclusion P 0 m := by
  by_cases hmi : m ∈ (𝓡∂ 3).interior M
  · obtain ⟨z, rfl⟩ := D.range_inclusion.superset ⟨hmi, hm0⟩
    refine eventually_extend ?_
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hz : z ∈ (circleSet D.lower ∪ circleSet D.upper)ᶜ := fun h => hm ⟨z, h, rfl⟩
    have ho : IsOpen (circleSet D.lower ∪ circleSet D.upper)ᶜ :=
      ((isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed)).isOpen_compl
    filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)] with w hw
    exact hP.1 z ⟨mem_univ _, hz⟩ w (by rwa [← compl_eq_univ_sdiff])
  · have hr : ∀ q ∉ D.inclusion '' D.outerRegionsᶜ, extend D.inclusion P 0 q = 0 := fun q hq => by
      by_cases h : ∃ z, D.inclusion z = q
      · obtain ⟨z, rfl⟩ := h
        rw [D.isEmbedding.injective.extend_apply]
        exact hP.2.1 z (not_not.1 fun hz => hq ⟨z, hz, rfl⟩)
      · exact extend_apply' _ _ _ h
    have hc : IsClosed (D.inclusion '' D.outerRegionsᶜ) :=
      ((FarFloer.Sutured.isCompact_compl_outerRegions D).image D.isEmbedding.continuous).isClosed
    have hm' : m ∉ D.inclusion '' D.outerRegionsᶜ := by
      rintro ⟨z, -, rfl⟩
      exact hmi (D.range_inclusion.subset (mem_range_self z)).1
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hc.isOpen_compl.mem_nhds hm'] with q hq
    rw [hr q hq, hr m hm']

/-- **Every periodic domain is dual to a map to the circle** that is `1` on the boundary. -/
theorem exists_map_of_isPeriodicDomain (hP : IsPeriodicDomain univ (circleSet D.lower)
    (circleSet D.upper) D.outerRegions P) :
    ∃ θ : C(M, Circle), (∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1) ∧ IsDualDomain D θ P := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨N, hN, hNc, A, B, hA, hB, hAB⟩ := exists_eq_sub_near_crossings hP
  obtain ⟨v, Θ, H, H', hsad, hsad'⟩ := exists_sideFlows D
  have hgc := H.flow.contMDiff_height.continuous
  obtain ⟨b, hb, -, hb0, hU, hUf, hUz⟩ := exists_low_level H (b₀ := 0) (by norm_num)
  obtain ⟨c, hc, -, hc0, hV, hVf, hVz⟩ := exists_low_level H' (b₀ := 0) (by norm_num)
  set U := {q | ∃ t, D.height (Θ t q) < b}
  set V := {q | ∃ t, -D.height (Θ (-t) q) < c}
  -- the point where a trajectory crosses the surface
  let σ : M → M := fun q => Θ (levelTime D.height Θ 0 q) q
  have hσ0 : ∀ {q}, (∃ t, D.height (Θ t q) = 0) → D.height (σ q) = 0 := fun h =>
    IsHeightFlow.apply_levelTime h
  have hσc : ∀ {q}, v q ≠ 0 → (∃ t, D.height (Θ t q) = 0) →
      Tendsto σ (𝓝 q) (𝓝[{q | D.height q = 0}] σ q) := fun {q} hq hex => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact H.flow.continuous_flow.continuousAt.comp (x := q)
        ((H.flow.continuousAt_levelTime hq hex).prodMk continuousAt_id)
    · filter_upwards [H.flow.eventually_levelTime_mem hq hex one_pos] with y hy using hσ0 hy.1
  have hσU : ∀ {q}, q ∈ U → σ q ∈ U := fun hq => hUf _ _ hq
  have hσV : ∀ {q}, q ∈ V → σ q ∈ V := fun {q} hq => by
    have := hVf q (-levelTime D.height Θ 0 q) hq
    rwa [neg_neg] at this
  have hUV : ∀ q ∈ U, q ∈ V → v q ≠ 0 ∧ ∃ t, D.height (Θ t q) = 0 := by
    rintro q ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨fun hv => ?_, mem_range_of_exists_le_of_exists_ge
      (hgc.comp (H.flow.continuous_orbit q)) ⟨t, (ht.trans hb0).le⟩ ⟨-t', by linarith⟩⟩
    rw [H.flow.flow_of_eq_zero hv] at ht ht'
    linarith
  set W := {q | v q ≠ 0 ∧ (∃ t, D.height (Θ t q) = 0) ∧ σ q ∈ D.inclusion '' N}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun q ⟨hq, hex, z, hz, hzq⟩ => by
    have h1 : D.inclusion '' N ∈ 𝓝[{q | D.height q = 0}] σ q := by
      rw [← hzq, ← map_inclusion_nhds]
      exact image_mem_map (hN.mem_nhds hz)
    filter_upwards [H.flow.eventually_field_ne_zero hq, H.flow.eventually_levelTime_mem hq hex
      one_pos, (hσc hq hex) h1] with y hy1 hy2 hy3 using ⟨hy1, hy2.1, hy3⟩
  obtain ⟨u, f, g, hu, hf, hg, hfu, hgu, hfg, hfg0⟩ := exists_circle_of_transitions hU hV hW
    (n := fun q => extend D.inclusion P 0 (σ q)) (α := fun q => extend D.inclusion A 0 (σ q))
    (β := fun q => extend D.inclusion B 0 (σ q))
    (fun q hq hq' => by
      obtain ⟨hv, hex⟩ := hUV q hq hq'
      refine (hσc hv hex).eventually (eventually_extend_domain hP ?_ (hσ0 hex))
      rintro ⟨z, hz | hz, hzq⟩
      · exact hUz z (hzq ▸ hσU hq) hz
      · exact hVz z (hzq ▸ hσV hq') hz)
    (fun q hq hq' => by
      obtain ⟨hv, hex, z, hz, hzq⟩ := hq'
      have := (hσc hv hex).eventually
        (hzq ▸ eventually_extend (hA z hz (hUz z (hzq ▸ hσU hq))))
      exact this)
    (fun q hq hq' => by
      obtain ⟨hv, hex, z, hz, hzq⟩ := hq'
      have := (hσc hv hex).eventually
        (hzq ▸ eventually_extend (hB z hz (hVz z (hzq ▸ hσV hq))))
      exact this)
    fun q hq hq' hw => by
      obtain ⟨hv, hex, z, hz, hzq⟩ := hw
      simp only [← hzq, D.isEmbedding.injective.extend_apply]
      exact hAB z hz fun h => h.elim (hUz z (hzq ▸ hσU hq)) (hVz z (hzq ▸ hσV hq'))
  have hιU : ∀ z ∉ circleSet D.lower, D.inclusion z ∈ U := fun z hz =>
    exists_time_lt_of_notMem H hz hb
  have hιV : ∀ z ∉ circleSet D.upper, D.inclusion z ∈ V := fun z hz =>
    exists_time_lt_of_notMem H' hz hc
  have hcross : ∀ q ∈ crossingPart v D.height Θ, q ∈ U ∪ V ∪ W := fun q ⟨hi, hv, hex⟩ => by
    obtain ⟨z, hz⟩ := D.range_inclusion.superset
      ⟨(H.flow.mem_interior_iff (levelTime D.height Θ 0 q) q).2 hi, hσ0 hex⟩
    by_cases hzL : z ∈ circleSet D.lower
    · by_cases hzU : z ∈ circleSet D.upper
      · exact Or.inr ⟨hv, hex, z, hNc ⟨hzL, hzU⟩, hz⟩
      · obtain ⟨t, ht⟩ := hz ▸ hιV z hzU
        exact Or.inl (Or.inr ⟨t - levelTime D.height Θ 0 q, by
          rwa [neg_sub, sub_eq_neg_add, H.flow.map_add]⟩)
    · obtain ⟨t, ht⟩ := hz ▸ hιU z hzL
      exact Or.inl (Or.inl ⟨t + levelTime D.height Θ 0 q, by rwa [H.flow.map_add]⟩)
  set Z := range D.lowerZero ∪ range D.upperZero
  have hcover : Zᶜ ⊆ U ∪ V ∪ W := fun q hq => by
    rcases le_total (D.height q) 0 with h | h
    · rcases exists_time_lt_or_mem_crossingPart H hsad (fun h => hq (Or.inl h)) h hb with h | h
      exacts [Or.inl (Or.inl h), hcross q h]
    · rcases exists_time_lt_or_mem_crossingPart H' hsad' (fun h => hq (Or.inr h)) (by linarith) hc
        with h | ⟨h1, h2, t, ht⟩
      exacts [Or.inl (Or.inr h), hcross q ⟨h1, neg_ne_zero.1 h2, -t, neg_eq_zero.1 ht⟩]
  obtain ⟨θ, hθ⟩ := exists_circleMap_eq_off ((finite_range _).union (finite_range _)) (Z := Z)
    (O := (𝓡∂ 3).interior M ∩ {q | D.height q ≠ 0}) (fun z hz => by
      rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨k, Φ, hΦ⟩ := hsad i
        exact ⟨Φ, hΦ.mem⟩
      · obtain ⟨k, Φ, hΦ⟩ := hsad' j
        exact ⟨Φ, hΦ.mem⟩) (hu.mono hcover)
    ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter (isOpen_ne_fun hgc continuous_const)) (by
      rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨H.mem_interior i, (H.height_neg i).ne⟩
      · exact ⟨H'.mem_interior j, fun h0 => by simpa [h0] using H'.height_neg j⟩)
  have hbd : ∀ q ∈ (𝓡∂ 3).boundary M, (q ∈ U → f q = 0) ∧ (q ∈ V → g q = 0) := fun q hq => by
    have hσ : ∀ z, D.inclusion z ≠ σ q := fun z hz => by
      have h1 : σ q ∈ (𝓡∂ 3).boundary M := H.flow.mem_boundary_flow hq _
      rw [← ModelWithCorners.compl_interior, ← hz] at h1
      exact h1 (D.range_inclusion.subset (mem_range_self z)).1
    refine hfg0 q ?_ (extend_apply' _ _ _ fun ⟨z, hz⟩ => hσ z hz)
    rintro ⟨-, -, z, -, hz⟩
    exact hσ z hz
  refine ⟨θ, fun q hq => ?_, f ∘ D.inclusion, g ∘ D.inclusion,
    ⟨hf.comp D.isEmbedding.continuous.continuousOn hιU, fun z hz => ?_,
      tendsto_cocompact_level H hf hιU fun q hq h0 => ?_⟩,
    ⟨hg.comp D.isEmbedding.continuous.continuousOn hιV, fun z hz => ?_,
      tendsto_cocompact_level H' hg hιV fun q hq h0 => ?_⟩, fun z hz => ?_⟩
  · rw [hθ q fun h => by
      rw [← ModelWithCorners.compl_interior] at hq
      exact hq h.1]
    rcases le_total (D.height q) 0 with h | h
    · have hqU := exists_time_lt_of_boundary H hq h hb
      rw [← hfu q hqU, (hbd q hq).1 hqU, mul_zero, Circle.exp_zero]
    · have hqV := exists_time_lt_of_boundary H' hq (by linarith) hc
      rw [← hgu q hqV, (hbd q hq).2 hqV, mul_zero, Circle.exp_zero]
  · exact (hfu _ (hιU z hz)).trans
      (hθ _ fun h => h.2 (D.range_inclusion.subset (mem_range_self z)).2).symm
  · have hqU := exists_time_lt_of_boundary H hq h0.le hb
    exact ⟨hqU, (hbd q hq).1 hqU⟩
  · exact (hgu _ (hιV z hz)).trans
      (hθ _ fun h => h.2 (D.range_inclusion.subset (mem_range_self z)).2).symm
  · have hqV := exists_time_lt_of_boundary H' hq h0.le hc
    exact ⟨hqV, (hbd q hq).2 hqV⟩
  · have hzU := hιU z fun h => hz (Or.inl h)
    have hzV := hιV z fun h => hz (Or.inr h)
    have h0 : D.height (Θ 0 (D.inclusion z)) = 0 := by
      rw [H.flow.map_zero]
      exact (D.range_inclusion.subset (mem_range_self z)).2
    have hσz : σ (D.inclusion z) = D.inclusion z := by
      show Θ (levelTime D.height Θ 0 (D.inclusion z)) (D.inclusion z) = D.inclusion z
      rw [H.flow.levelTime_eq (hUV _ hzU hzV).1 h0, H.flow.map_zero]
    rw [comp_apply, comp_apply, hfg _ hzU hzV, hσz, D.isEmbedding.injective.extend_apply]

end FurtherNotions.SuturedTransfer
