/-
Signs of characters along a split stabilisation of cappings.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapRegions
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.CappedMap
import Canon.Lemmas.FloerAnalysis.NICE.ConformalMap
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Selection
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.SplitBend

/-!
# Signs of characters along a split stabilisation

A split stabilisation of balanced diagrams that keeps the domains of maps to the circle carries, on
cappings that form a split stabilisation extending it on the circles, the domain of a map to the
domain of the same map.  Hence a character gives the same signs to carried domains.

## Main results

* `FurtherNotions.SuturedTransfer.carryDomain_extend_eq`: the carried domain of a map.
* `FurtherNotions.SuturedTransfer.cappedCharRule_carryDomain_iff`: the signs of characters.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis Sutured FarFloer FarFloer.Sutured
open Manifold3 (circleSet IsPeriodicDomain)
open FarFloer.Based (cappedDiagram carryDomain carryDomain_apply carryDomain_of_mem
  carryDomain_of_notMem circles_subset_source map_mem_baseRegion_iff
  mem_baseRegion_of_notMem_target)

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- **Holomorphic maps of Riemann surfaces that agree at points near a point** agree near it. -/
theorem eventuallyEq_of_frequently {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {u v : S → T}
    {N : Set S} (hN : IsOpen N) (hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u N)
    (hv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v N) {x : S} (hx : x ∈ N) (hxx : u x = v x)
    (h : ∃ᶠ y in 𝓝[≠] x, u y = v y) : u =ᶠ[𝓝 x] v := by
  set φ := chartAt ℂ x
  set d := chartAt ℂ (u x)
  have hds : IsOpen d.source := d.open_source
  set W := (N ∩ u ⁻¹' d.source) ∩ (N ∩ v ⁻¹' d.source)
  have hW : IsOpen W := (hu.continuousOn.isOpen_inter_preimage hN hds).inter
    (hv.continuousOn.isOpen_inter_preimage hN hds)
  have hxW : x ∈ W := ⟨⟨hx, mem_chart_source ℂ (u x)⟩, hx, by
    rw [mem_preimage, ← hxx]
    exact mem_chart_source ℂ (u x)⟩
  have hd : ∀ {k : S → T}, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) k N → (∀ y ∈ W, k y ∈ d.source) →
      AnalyticAt ℂ (fun z => d (k (φ.symm z))) (φ x) := fun {k} hk hkW =>
    analyticAt_chartAt (F := d ∘ k) (fun y hy => ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
      (hkW y hy)).comp_mdifferentiableWithinAt y ((hk y hy.1.1).mono fun z hz => hz.1.1))) hW hxW
  have h₁ := hd hu fun y hy => hy.1.2
  have h₂ := hd hv fun y hy => hy.2.2
  have hφ : Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt (mem_chart_source ℂ x)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ x)),
      self_mem_nhdsWithin] with y hy hne heq
    exact hne (φ.injOn hy (mem_chart_source ℂ x) heq)
  have hev := (h₁.frequently_eq_iff_eventually_eq h₂).1 <| by
    refine hφ.frequently ((h.and_eventually (nhdsWithin_le_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ x)))).mono fun y hy => ?_)
    show d (u (φ.symm (φ y))) = d (v (φ.symm (φ y)))
    rw [φ.left_inv hy.2, hy.1]
  filter_upwards [(φ.continuousAt (mem_chart_source ℂ x)).eventually hev,
    φ.open_source.mem_nhds (mem_chart_source ℂ x), hW.mem_nhds hxW] with y hy hys hyW
  rw [φ.left_inv hys] at hy
  exact d.injOn hyW.1.2 hyW.2.2 hy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D₁ : BalancedDiagram γ}

/-- The extension of a periodic domain vanishes on the base region and is constant on the others. -/
theorem extend_region {K : Set D.Surface} (C : D.Capping K) (hs : 0 < D.size)
    (hC : D.outerRegionsᶜ ⊆ C.map.source) {g : D.Surface → ℤ}
    (hg : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions g) :
    (∀ q ∈ (cappedDiagram C hs).baseRegion, C.extend g q = 0) ∧
      ∀ x ∈ offCurves (range ∘ C.lower) (range ∘ C.upper),
        ∀ y ∈ connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) x,
          C.extend g y = C.extend g x := by
  have hbase : ∀ q ∈ (cappedDiagram C hs).baseRegion, C.extend g q = 0 := fun q hq => by
    by_cases hqt : q ∈ C.map.target
    · obtain ⟨r, hr, rfl⟩ : ∃ r ∈ C.map.source, C.map r = q :=
        ⟨_, C.map.map_target hqt, C.map.right_inv hqt⟩
      rw [C.extend_map g hr]
      exact hg.2.1 _ ((map_mem_baseRegion_iff C hs (isCompact_compl_outerRegions D) hC
        (compl_compl _).subset hr).1 hq)
    · exact C.extend_of_notMem g hqt
  refine ⟨hbase, fun x hx y hy => ?_⟩
  set U := connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) x
  have hB : (cappedDiagram C hs).baseRegion =
      connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) C.base :=
    (cappedDiagram C hs).baseRegion_eq rfl 0
  by_cases hxb : x ∈ (cappedDiagram C hs).baseRegion
  · rw [hbase x hxb, hbase y]
    rw [hB] at hxb ⊢
    rwa [connectedComponentIn_eq hxb]
  have hUt : U ⊆ C.map.target := fun z hz => by_contra fun hzt => hxb <| by
    have hzb := mem_baseRegion_of_notMem_target C hs hzt
    rw [hB] at hzb ⊢
    rw [connectedComponentIn_eq hzb, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hx
  have hconn : IsPreconnected (C.map.symm '' U) := isPreconnected_connectedComponentIn.image _
    (C.map.continuousOn_symm.mono hUt)
  have hoff : C.map.symm '' U ⊆ univ \ (circleSet D.lower ∪ circleSet D.upper) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_univ _, (Sheet.mem_offCurves_iff C.carriesCurves (C.map.map_target (hUt hz))).2 ?_⟩
    rw [C.map.right_inv (hUt hz)]
    exact connectedComponentIn_subset _ _ hz
  have hval : ∀ z ∈ U, C.extend g z = g (C.map.symm z) := fun z hz => by
    rw [← C.extend_map g (C.map.map_target (hUt hz)), C.map.right_inv (hUt hz)]
  have hxU : x ∈ U := mem_connectedComponentIn hx
  rw [hval x hxU, hval y hy]
  exact hg.1 _ (hoff (mem_image_of_mem _ hxU)) _
    (hconn.subset_connectedComponentIn (mem_image_of_mem _ hxU) hoff (mem_image_of_mem _ hy))

section Split

variable {K : Set D.Surface} {K₁ : Set D₁.Surface} {C : D.Capping K} {C₁ : D₁.Capping K₁}
  {hs : 0 < D.size} {hs₁ : 0 < D₁.size} {e : OpenPartialHomeomorph D.Surface D₁.Surface}
  {W : Set D₁.Surface} {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c : D₁.Surface}
  {f : OpenPartialHomeomorph C.Closed C₁.Closed} {W' : Set C₁.Closed}
  {σ' τ' : Option (Fin D.size) ≃ Fin D₁.size} {c' : C₁.Closed} {K' : Set C.Closed}

/-- **Near the circles** the map of the cappings is that of the surfaces: both are holomorphic. -/
theorem eventually_capped_eq (h : IsSplitStabilisation D D₁ e W σ τ c)
    (h' : Based.IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C₁ hs₁) f W' σ' τ' c' K')
    (hf : ∀ r ∈ circleSet D.lower ∪ circleSet D.upper, f (C.map r) = C₁.map (e r)) {r : D.Surface}
    (hr : r ∈ circleSet D.lower ∪ circleSet D.upper) :
    ∀ᶠ z in 𝓝 r, f (C.map z) = C₁.map (e z) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this⟩
  have key : ∀ (a : Circle → D.Surface), Continuous a → Injective a →
      (∀ t, a t ∈ circleSet D.lower ∪ circleSet D.upper) → (∀ t, a t ∈ e.source) →
      (∀ t, e (a t) ∈ C₁.map.source) → ∀ t, ∀ᶠ z in 𝓝 (a t), f (C.map z) = C₁.map (e z) := by
    intro a ha hai hac hae hat t
    have hat' : ∀ t, a t ∈ C.map.source := fun t => circles_subset_source C (hac t)
    have hfs : C.map (a t) ∈ f.source := h'.subset_source <| interior_subset <|
      h'.circles_subset <| by
        simpa [circleSet, BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp,
          image_union, image_iUnion] using mem_image_of_mem C.map (hac t)
    refine eventuallyEq_of_frequently
      ((C.map.isOpen_inter_preimage f.open_source).inter
        (e.isOpen_inter_preimage C₁.map.open_source))
      (((h'.contMDiffOn.comp (C.contMDiffOn_omega.1.mono fun z hz => hz.1.1)
        fun z hz => hz.1.2).mdifferentiableOn (by simp)))
      (((C₁.contMDiffOn_omega.1.comp (h.contMDiffOn.mono fun z hz => hz.2.1)
        fun z hz => hz.2.2).mdifferentiableOn (by simp)))
      ⟨⟨hat' t, hfs⟩, hae t, hat t⟩ (hf _ (hac t)) ?_
    have hlim : Tendsto a (𝓝[≠] t) (𝓝[≠] a t) := tendsto_nhdsWithin_iff.2
      ⟨ha.continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs hst => hs (hai hst)⟩
    exact hlim.frequently (Eventually.frequently (Eventually.of_forall fun s => hf _ (hac s)))
  rcases hr with hr | hr <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hr
  · exact key (D.lower k) (D.isCurveFamily_lower.continuous k)
      (D.lower_isSmoothEmbedding k).isEmbedding.injective
      (fun s => Or.inl (mem_iUnion.2 ⟨k, mem_range_self s⟩))
      (fun s => (h.lower_old k).1 (mem_range_self s))
      (fun s => C₁.lower_mem_source _ ((h.lower_old k).2.subset
        (mem_image_of_mem e (mem_range_self s)))) t
  · exact key (D.upper k) (D.isCurveFamily_upper.continuous k)
      (D.upper_isSmoothEmbedding k).isEmbedding.injective
      (fun s => Or.inr (mem_iUnion.2 ⟨k, mem_range_self s⟩))
      (fun s => (h.upper_old k).1 (mem_range_self s))
      (fun s => C₁.upper_mem_source _ ((h.upper_old k).2.subset
        (mem_image_of_mem e (mem_range_self s)))) t

/-- **The domain of a map on the cappings** of a split stabilisation is carried along their map. -/
theorem carryDomain_extend_eq (h : IsSplitStabilisation D D₁ e W σ τ c) (hkeep : KeepsDomains e)
    (h' : Based.IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C₁ hs₁) f W' σ' τ' c' K')
    (hf : ∀ r ∈ circleSet D.lower ∪ circleSet D.upper, f (C.map r) = C₁.map (e r))
    (hC : D.outerRegionsᶜ ⊆ C.map.source) (hC₁ : D₁.outerRegionsᶜ ⊆ C₁.map.source)
    {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {g : D.Surface → ℤ} {g₁ : D₁.Surface → ℤ}
    (hg : IsMapDomain D η g) (hg₁ : IsMapDomain D₁ η g₁) {q : C₁.Closed}
    (hq : q ∈ offCurves (range ∘ C₁.lower) (range ∘ C₁.upper)) :
    carryDomain f (C.extend g) C.base q = C₁.extend g₁ q := by
  obtain ⟨hb, hreg⟩ := extend_region C hs hC hg.isPeriodicDomain
  obtain ⟨hb₁, hreg₁⟩ := extend_region C₁ hs₁ hC₁ hg₁.isPeriodicDomain
  by_cases hqb : q ∈ (cappedDiagram C₁ hs₁).baseRegion
  · rw [hb₁ q hqb]
    by_cases hqt : q ∈ f.target
    · rw [carryDomain_of_mem hqt]
      refine hb _ ((h'.base_iff _ (f.map_target hqt)).1 ?_)
      rwa [f.right_inv hqt]
    · rw [carryDomain_of_notMem hqt, C.extend_of_notMem g C.base_notMem]
  obtain ⟨p, hpK, rfl⟩ : q ∈ f '' K' :=
    by_contra fun h => hqb (h'.mem_baseRegion_of_notMem_image hq h)
  have hpf := h'.subset_source hpK
  rw [carryDomain_apply hpf]
  have hp := (h'.apply_mem_offCurves_iff hpf).1 hq
  have hpb : p ∉ (cappedDiagram C hs).baseRegion := fun h => hqb ((h'.base_iff p hpf).2 h)
  set U := connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) p with hU
  -- the region lies in the core
  have hUb : ∀ z ∈ U, z ∉ (cappedDiagram C hs).baseRegion := fun z hz hzb => hpb <| by
    rw [(cappedDiagram C hs).baseRegion_eq rfl 0] at hzb ⊢
    rw [connectedComponentIn_eq hzb]
    exact connectedComponentIn_eq hz ▸ mem_connectedComponentIn hp
  have hUf : U ⊆ f.source := fun z hz =>
    h'.subset_source (by_contra fun hzK => hUb z hz (h'.base_of_notMem z hzK))
  -- a point of a circle at its end
  obtain ⟨y, hyU, r, hr, rfl⟩ : ∃ y ∈ closure U, ∃ r ∈ circleSet D.lower ∪ circleSet D.upper,
      C.map r = y := by
    have hoff : ∀ y, y ∉ offCurves (range ∘ C.lower) (range ∘ C.upper) →
        ∃ r ∈ circleSet D.lower ∪ circleSet D.upper, C.map r = y := fun y hy => by
      rcases not_not.1 hy with hy | hy <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hy
      exacts [⟨_, Or.inl (mem_iUnion.2 ⟨k, mem_range_self t⟩), rfl⟩,
        ⟨_, Or.inr (mem_iUnion.2 ⟨k, mem_range_self t⟩), rfl⟩]
    by_contra hno
    push Not at hno
    have hcl : closure U ⊆ U :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hp)) fun y hy => by_contra fun hy' =>
        let ⟨r, hr, he⟩ := hoff y hy'
        hno y hy r hr he
    have : LocallyConnectedSpace (cappedDiagram C hs).Surface :=
      ChartedSpace.locallyConnectedSpace ℂ C.Closed
    have huniv : U = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset hcl,
      (cappedDiagram C hs).isOpen_offCurves.connectedComponentIn⟩ ⟨p, mem_connectedComponentIn hp⟩
    exact connectedComponentIn_subset _ _ (huniv.superset (mem_univ (C.lower ⟨0, hs⟩ 1)))
      (Or.inl (mem_iUnion.2 ⟨⟨0, hs⟩, mem_range_self 1⟩))
  have hrs := circles_subset_source C hr
  have hre : r ∈ e.source ∧ e r ∈ C₁.map.source := by
    rcases hr with hr | hr <;> obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hr
    · exact ⟨(h.lower_old k).1 (mem_range_self t), C₁.lower_mem_source _
        ((h.lower_old k).2.subset (mem_image_of_mem e (mem_range_self t)))⟩
    · exact ⟨(h.upper_old k).1 (mem_range_self t), C₁.upper_mem_source _
        ((h.upper_old k).2.subset (mem_image_of_mem e (mem_range_self t)))⟩
  have hev : ∀ᶠ w in 𝓝 (C.map r), w ∈ C.map.target ∧ f (C.map (C.map.symm w)) =
      C₁.map (e (C.map.symm w)) ∧ C.map.symm w ∈ e.source ∧ e (C.map.symm w) ∈ C₁.map.source :=
    (C.map.open_target.eventually_mem (C.map.map_source hrs)).and
      ((C.map.tendsto_symm hrs).eventually ((eventually_capped_eq h h' hf hr).and
        ((e.open_source.eventually_mem hre.1).and ((e.continuousAt hre.1).eventually
          (C₁.map.open_source.eventually_mem hre.2)))))
  obtain ⟨w, ⟨hwt, hw, hwe, hwe₁⟩, hwU⟩ := mem_closure_iff_nhds.1 hyU _ hev
  rw [C.map.right_inv hwt] at hw
  have hwo := connectedComponentIn_subset _ _ hwU
  have hfU : f '' U ⊆ offCurves (range ∘ C₁.lower) (range ∘ C₁.upper) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (h'.apply_mem_offCurves_iff (hUf hz)).2 (connectedComponentIn_subset _ _ hz)
  have h1 := hreg₁ _ hq _ ((isPreconnected_connectedComponentIn.image f
    (f.continuousOn.mono hUf)).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hp)) hfU (mem_image_of_mem f hwU))
  rw [← hreg p hp w hwU, ← h1, hw, C₁.extend_map g₁ hwe₁, ← C.map.right_inv hwt,
    C.extend_map g (C.map.map_target hwt), C.map.right_inv hwt]
  refine (hkeep η g g₁ hg hg₁ _ hwe ?_).symm
  refine (Sheet.mem_offCurves_iff C₁.carriesCurves hwe₁).2 ?_
  rw [← hw]
  exact hfU (mem_image_of_mem f hwU)

/-- **The signs of characters correspond** on the cappings of a split stabilisation, for the domains
that vanish at the basepoint. -/
theorem cappedCharRule_carryDomain_iff (h : IsSplitStabilisation D D₁ e W σ τ c)
    (hkeep : KeepsDomains e)
    (h' : Based.IsSplitStabilisation (cappedDiagram C hs) (cappedDiagram C₁ hs₁) f W' σ' τ' c' K')
    (hf : ∀ r ∈ circleSet D.lower ∪ circleSet D.upper, f (C.map r) = C₁.map (e r))
    (hC : D.outerRegionsᶜ ⊆ C.map.source) (hC₁ : D₁.outerRegionsᶜ ⊆ C₁.map.source)
    (χ : Character M) {F : C.Closed → ℤ} {F₁ : C₁.Closed → ℤ} (ε : ℤˣ)
    (hF : ∀ p ∈ offCurves (range ∘ C.lower) (range ∘ C.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) p, F q = F p)
    (h0 : F C.base = 0) (hF₁ : ∀ q ∈ offCurves (range ∘ C₁.lower) (range ∘ C₁.upper),
      F₁ q = carryDomain f F C.base q) :
    cappedCharRule C hs χ F ε ↔ cappedCharRule C₁ hs₁ χ F₁ ε := by
  constructor
  · rintro ⟨g, ⟨η, hη, rfl⟩, hg⟩
    obtain ⟨g₁, hη₁⟩ := exists_isMapDomain D₁ η
    refine ⟨g₁, ⟨η, hη₁, rfl⟩, fun q hq => ?_⟩
    rw [hF₁ q hq, ← carryDomain_extend_eq h hkeep h' hf hC hC₁ hη hη₁ hq]
    by_cases hqt : q ∈ f.target
    · rw [carryDomain_of_mem hqt, carryDomain_of_mem hqt, hg]
      rwa [← h'.apply_mem_offCurves_iff (f.map_target hqt), f.right_inv hqt]
    · rw [carryDomain_of_notMem hqt, carryDomain_of_notMem hqt, h0,
        C.extend_of_notMem g C.base_notMem]
  · rintro ⟨g₁, ⟨η, hη₁, rfl⟩, hg₁⟩
    obtain ⟨g, hη⟩ := exists_isMapDomain D η
    refine ⟨g, ⟨η, hη, rfl⟩, fun p hp => ?_⟩
    by_cases hpf : p ∈ f.source
    · have hq := (h'.apply_mem_offCurves_iff hpf).2 hp
      refine (carryDomain_apply (F := F) (a := C.base) hpf).symm.trans ?_
      rw [← hF₁ _ hq, hg₁ _ hq, ← carryDomain_extend_eq h hkeep h' hf hC hC₁ hη hη₁ hq,
        carryDomain_apply hpf]
    · have hpb := h'.base_of_notMem p fun hpK => hpf (h'.subset_source hpK)
      rw [(extend_region C hs hC hη.isPeriodicDomain).1 p hpb, ← h0]
      exact (cappedDiagram C hs).eq_on_baseRegion rfl hF hpb 0

end Split

end FurtherNotions.SuturedTransfer

end
