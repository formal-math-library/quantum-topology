import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Keep.Filling

/-!
# Patched maps and transported fillings

A map of a part of the chart, the identity outside a compact set of the chart, changes the
identity of the space into a map continuous wherever the given one is.  Fillings are carried
along homeomorphisms, and the complement of the core of a filling of a connected, locally path
connected space is path connected.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.continuousOn_patch`: continuity of a
  patched map.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TubeFilling.map`: fillings along
  homeomorphisms.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TubeFilling.pathConnectedSpace`: the
  complement is connected. -/

open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

section Patch

variable {P X : Type*} {i : P → X} {V K : Set P} {f : P → P}

open Classical in
/-- The identity changed to `f` on the part `V` of a chart. -/
def patch (i : P → X) (V : Set P) (f : P → P) : X → X :=
  extend i (fun z => if z ∈ V then i (f z) else i z) id

/-- On the part the patched map is the given one. -/
theorem patch_apply (hi : Injective i) {z : P} (hz : z ∈ V) : patch i V f (i z) = i (f z) := by
  classical
  exact (hi.extend_apply _ _ z).trans (if_pos hz)

/-- Off the part the patched map is the identity. -/
theorem patch_of_notMem (hi : Injective i) {x : X} (hx : x ∉ i '' V) : patch i V f x = x := by
  classical
  by_cases h : x ∈ range i
  · obtain ⟨z, rfl⟩ := h
    exact (hi.extend_apply _ _ z).trans (if_neg fun hz => hx ⟨z, hz, rfl⟩)
  · exact extend_apply' _ _ _ h

variable [TopologicalSpace P] [TopologicalSpace X] [T2Space X]

/-- **A patched map is continuous** where the given one is. -/
theorem continuousOn_patch (hi : IsOpenEmbedding i) (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) {A : Set X} (hf : ContinuousOn f (V ∩ i ⁻¹' A))
    (hid : ∀ z ∈ V \ K, i z ∈ A → f z = z) : ContinuousOn (patch i V f) A := by
  intro x hx
  by_cases hxK : x ∈ i '' K
  · obtain ⟨z, hz, rfl⟩ := hxK
    have hopen : i '' V ∈ 𝓝 (i z) :=
      (hi.isOpenMap V hV).mem_nhds (mem_image_of_mem i (hKV hz))
    refine (continuousWithinAt_inter hopen).1 ?_
    rw [ContinuousWithinAt, patch_apply hi.injective (hKV hz)]
    have hmap : 𝓝[A ∩ i '' V] (i z) = Filter.map i (𝓝[V ∩ i ⁻¹' A] z) := by
      rw [hi.isEmbedding.map_nhdsWithin_eq]
      congr 1
      ext y
      constructor
      · rintro ⟨hy, w, hw, rfl⟩
        exact ⟨w, ⟨hw, hy⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwA⟩, rfl⟩
        exact ⟨hwA, w, hw, rfl⟩
    rw [hmap, tendsto_map'_iff]
    refine ((hi.continuous.tendsto _).comp (hf z ⟨hKV hz, hx⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (patch_apply hi.injective hw.1).symm
  · refine continuousWithinAt_id.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hK.image hi.continuous).isClosed.isOpen_compl.mem_nhds hxK)] with y hy hyK
    by_cases h : y ∈ i '' V
    · obtain ⟨w, hw, rfl⟩ := h
      rw [patch_apply hi.injective hw, hid w ⟨hw, fun hk => hyK ⟨w, hk, rfl⟩⟩ hy]
      rfl
    · exact patch_of_notMem hi.injective h

end Patch

namespace TubeFilling

variable {A Z A' Z' : Type} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace A']
  [TopologicalSpace Z']

/-- A filling carried along homeomorphisms of the space and of the complement. -/
def map (F : TubeFilling A Z) (e : A ≃ₜ A') (d : Z ≃ₜ Z') : TubeFilling A' Z' where
  tube := (e : C(A, A')).comp F.tube
  incl := ((e : C(A, A')).comp F.incl).comp (d.symm : C(Z', Z))
  isOpenEmbedding_tube := e.isOpenEmbedding.comp F.isOpenEmbedding_tube
  isOpenEmbedding_incl :=
    (e.isOpenEmbedding.comp F.isOpenEmbedding_incl).comp d.symm.isOpenEmbedding
  range_incl := by
    show range ((e ∘ F.incl) ∘ d.symm) = _
    rw [d.symm.surjective.range_comp, range_comp, F.range_incl, e.image_compl, ← range_comp]
    rfl
  meridian := (d : C(Z, Z')).comp F.meridian
  incl_meridian θ := by
    show e (F.incl (d.symm (d (F.meridian θ)))) = e (F.tube (1, θ))
    rw [d.symm_apply_apply, F.incl_meridian]

/-- The complement of the core in a connected, locally path connected space is path connected. -/
theorem pathConnectedSpace (F : TubeFilling A Z) [ConnectedSpace A] [LocallyPathConnectedSpace A] :
    PathConnectedSpace Z := by
  have : LocallyPathConnectedSpace Z := F.isOpenEmbedding_incl.locallyPathConnectedSpace
  have hP : IsPathConnected (({0} : Set ℂ)ᶜ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have : PathConnectedSpace ↥(({0} : Set ℂ)ᶜ) := isPathConnected_iff_pathConnectedSpace.1 hP
  have hS : IsPreconnected (range F.cuffToComplement) :=
    isPreconnected_range F.cuffToComplement.continuous
  have hne : Nonempty Z := ⟨F.meridian 1⟩
  have hpre : PreconnectedSpace Z := by
    refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
    wlog hcuff : range F.cuffToComplement ⊆ U generalizing U with H
    · refine (H Uᶜ hU.compl ?_).symm.imp compl_univ_iff.1 compl_empty_iff.1
      rcases hS.subset_or_subset hU.isOpen hU.compl.isOpen disjoint_compl_right
        (by rw [union_compl_self]; exact subset_univ _) with h | h
      · exact absurd h hcuff
      · exact h
    refine Or.inr (compl_empty_iff.1 ?_)
    have hcl : IsClopen (F.incl '' Uᶜ) := by
      refine ⟨⟨?_⟩, F.isOpenEmbedding_incl.isOpenMap _ hU.compl.isOpen⟩
      rw [show (F.incl '' Uᶜ)ᶜ = F.incl '' U ∪ range F.tube from ?_]
      · exact (F.isOpenEmbedding_incl.isOpenMap _ hU.isOpen).union
          F.isOpenEmbedding_tube.isOpen_range
      ext x
      by_cases hx : x ∈ range F.incl
      · obtain ⟨z, rfl⟩ := hx
        simp only [mem_compl_iff, F.isOpenEmbedding_incl.injective.mem_set_image, not_not,
          mem_union]
        refine ⟨Or.inl, fun h => h.elim id ?_⟩
        rintro ⟨q, hq⟩
        obtain ⟨p, hp, -⟩ := F.isMayerVietorisSquare.exists_of_eq z q hq.symm
        exact hcuff ⟨p, hp⟩
      · refine iff_of_true (fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩) (Or.inr ?_)
        rw [F.range_incl, mem_compl_iff, not_not] at hx
        obtain ⟨θ, hθ⟩ := hx
        exact ⟨_, hθ⟩
    rcases isClopen_iff.1 hcl with h | h
    · exact image_eq_empty.1 h
    · obtain ⟨z, -, hz⟩ := h.ge (mem_univ (F.tube (1, 0)))
      exact absurd ⟨1, hz.symm⟩ (F.range_incl.le (mem_range_self z))
  exact pathConnectedSpace_iff_connectedSpace.2 ⟨hne⟩

end TubeFilling

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
