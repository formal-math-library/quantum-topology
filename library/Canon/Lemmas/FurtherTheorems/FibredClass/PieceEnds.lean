/-
An open piece of a surface is connected near each point.
-/
import Canon.Lemmas.Surface.CircleCompletion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Open pieces of a surface near their ends

A compact surface with boundary that lies in another surface, its interior being open there, has an
interior that is connected near each point of the other surface: near a boundary circle it is one
side of the circle.

## Main results

* `Surface.IsCircleCompletion.isOpenEmbedding_comp`: the open piece is openly embedded.
* `Surface.IsCircleCompletion.exists_mem_nhds_isPreconnected`: it is connected near each point.
-/

open Set Topology
open scoped NNReal

namespace Surface.IsCircleCompletion

variable {S' Q S κ : Type*} [TopologicalSpace S'] [TopologicalSpace Q] [TopologicalSpace S]
  [TopologicalSpace κ] [CompactSpace Q] [T2Space S] {j : S' → Q} {c : κ × Circle × ℝ≥0 → Q}
  {e : Q → S}

/-- The open piece of a compact space completed by circles which is embedded in another space is
openly embedded as soon as its image is open. -/
theorem isOpenEmbedding_comp (h : IsCircleCompletion j c) (he : Continuous e)
    (hei : Function.Injective e) (ho : IsOpen (range (e ∘ j))) : IsOpenEmbedding (e ∘ j) :=
  ⟨(he.isClosedEmbedding hei).isEmbedding.comp h.interior.isEmbedding, ho⟩

/-- Such an open piece is connected near each point of the other space. -/
theorem exists_mem_nhds_isPreconnected [DiscreteTopology κ] [LocallyConnectedSpace S]
    (h : IsCircleCompletion j c) (he : Continuous e) (hei : Function.Injective e)
    (ho : IsOpen (range (e ∘ j))) (s : S) {N : Set S} (hN : N ∈ 𝓝 s) :
    ∃ N' ∈ 𝓝 s, N' ⊆ N ∧ IsPreconnected (N' ∩ range (e ∘ j)) := by
  by_cases hs : s ∈ range (e ∘ j)
  · obtain ⟨V, hV, hVo, hsV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      ‹LocallyConnectedSpace S› s _ (Filter.inter_mem hN (ho.mem_nhds hs))
    exact ⟨V, hVo.mem_nhds hsV, hV.trans inter_subset_left,
      (inter_eq_left.2 (hV.trans inter_subset_right)).symm ▸ hVc.isPreconnected⟩
  have hemb := he.isClosedEmbedding hei
  by_cases hs' : s ∈ range e
  swap
  · refine ⟨N ∩ (range e)ᶜ, Filter.inter_mem hN (hemb.isClosed_range.isOpen_compl.mem_nhds hs'),
      inter_subset_left, ?_⟩
    convert isPreconnected_empty
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨-, hx⟩, y, rfl⟩
    exact hx ⟨j y, rfl⟩
  obtain ⟨q, rfl⟩ := hs'
  obtain ⟨k, u, rfl⟩ : ∃ k u, c (k, u, 0) = q := by
    by_contra! hq
    exact hs (by rw [range_comp]; exact ⟨q, (h.mem_range_iff q).2 hq, rfl⟩)
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hc := (he.comp h.collar.continuous).continuousAt.preimage_mem_nhds (x := (k, u, 0)) hN
  obtain ⟨K, hK, W, hW, hKW⟩ := mem_nhds_prod_iff.1 hc
  obtain ⟨A₀, hA₀, D, hD, hAD⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨A, hA, hAo, huA, hAc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this u A₀ hA₀
  obtain ⟨d, hd, hdD⟩ := (nhds_bot_basis (α := ℝ≥0)).mem_iff.1 hD
  have hB : ({k} : Set κ) ×ˢ A ×ˢ Iio d ⊆ e ∘ c ⁻¹' N :=
    (prod_mono (singleton_subset_iff.2 (mem_of_mem_nhds hK))
      ((prod_mono hA hdD).trans hAD)).trans hKW
  obtain ⟨O, hO, hOB⟩ := hemb.isEmbedding.isOpen_iff.1 (h.collar.isOpenMap _
    ((isOpen_discrete ({k} : Set κ)).prod (hAo.prod isOpen_Iio) : IsOpen ({k} ×ˢ A ×ˢ Iio d)))
  have hOc : ∀ p ∈ ({k} : Set κ) ×ˢ A ×ˢ Iio d, e (c p) ∈ O := fun p hp =>
    hOB.ge (mem_image_of_mem c hp)
  refine ⟨O ∩ N, Filter.inter_mem (hO.mem_nhds (hOc _ ⟨rfl, huA, hd⟩)) hN, inter_subset_right, ?_⟩
  have himage : O ∩ N ∩ range (e ∘ j) = e ∘ c '' (({k} : Set κ) ×ˢ A ×ˢ Ioo 0 d) := by
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩, y, rfl⟩
      obtain ⟨p, hp, hpy⟩ := hOB.le hx
      refine ⟨p, ⟨hp.1, hp.2.1, ?_, hp.2.2⟩, congrArg e hpy⟩
      exact pos_iff_ne_zero.2 (h.apply_mem_range_iff.1 (hpy ▸ mem_range_self y))
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ ({k} : Set κ) ×ˢ A ×ˢ Iio d := ⟨hp.1, hp.2.1, hp.2.2.2⟩
      obtain ⟨y, hy⟩ := h.apply_mem_range_iff.2 hp.2.2.1.ne'
      exact ⟨⟨hOc p hp', hB hp'⟩, y, congrArg e hy⟩
  rw [himage]
  exact (isPreconnected_singleton.prod (hAc.isPreconnected.prod isPreconnected_Ioo)).image _
    (he.comp h.collar.continuous).continuousOn

end Surface.IsCircleCompletion
