/-
The web after gluing the spheres round two of its vertices.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.TightWeb.Complement
import Canon.Lemmas.FurtherProofs.TightWeb.ConeChart

/-!
# The web after gluing

When the spheres round two vertices of a web are glued, the web in the new manifold is a web again,
and it has two vertices less.

## Main results

* `FurtherProofs.TightWeb.IsGluing.isWeb`: the new web.
* `FurtherProofs.TightWeb.IsGluing.ncard_vertices`: the number of its vertices.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N N' : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
  {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

namespace IsGluing

variable (h : IsGluing K V K' V' b A q)
include h

theorem isOpen_outside : IsOpen (outside b) :=
  (isClosed_iUnion_of_finite fun s => ((isCompact_closedBall 0 _).image
    (h.isConeChart s).isOpenEmbedding.continuous).isClosed).isOpen_compl

/-- Near every point of the outside the gluing map is a diffeomorphism onto an open set. -/
theorem exists_localMap {x : N} (hx : x ∈ outside b) :
    ∃ Q : OpenPartialHomeomorph N N', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q Q.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Q.symm Q.target ∧ x ∈ Q.source ∧ Q.source ⊆ outside b ∧
      EqOn q Q Q.source := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := h.isLocalDiffeomorphOn ⟨x, hx⟩
  refine ⟨Φ.toOpenPartialHomeomorph.restrOpen _ h.isOpen_outside, Φ.contMDiffOn_toFun.mono
    inter_subset_left, Φ.contMDiffOn_invFun.mono inter_subset_left, ⟨hxΦ, hx⟩, inter_subset_right,
    hΦ.mono inter_subset_left⟩

omit [T2Space N] in
theorem vertices_eq : V' = q '' (V ∩ outside b) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := h.image_outside.superset (mem_univ y)
    exact ⟨x, ⟨(h.mem_vertices x hx).1 hy, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hxV, hx⟩, rfl⟩
    exact (h.mem_vertices x hx).2 hxV

omit [T2Space N] in
/-- The vertices of a web in the cone charts are the centres. -/
theorem eq_zero_of_mem_vertices {s : Bool} {z : Space} (hz : b s z ∈ V) : z = 0 :=
  (h.isConeChart s).preimage_vertices.subset hz

omit [T2Space N] in
theorem injOn_vertices : InjOn q (V ∩ outside b) := fun x hx y hy e => by
  obtain e | ⟨z, hz, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := (h.eq_iff x hx.2 y hy.2).1 e
  · exact e
  · rw [h.eq_zero_of_mem_vertices hx.1, norm_zero] at hz
    exact absurd hz.1 (by norm_num)
  · rw [h.eq_zero_of_mem_vertices hy.1, norm_zero] at hz
    exact absurd hz.1 (by norm_num)

omit [T2Space N] in
/-- **The glued web has two vertices less.** -/
theorem ncard_vertices (hw : IsWeb K V) : V'.ncard + 2 = V.ncard := by
  have hb (s : Bool) : b s 0 ∈ V := (h.isConeChart s).preimage_vertices.superset rfl
  have ho (s : Bool) : b s 0 ∉ outside b := fun h0 => by
    have h1 := (h.mem_outside_iff s 0).1 h0
    rw [norm_zero] at h1
    linarith
  have e : V = insert (b false 0) (insert (b true 0) (V ∩ outside b)) := by
    ext x
    constructor
    · intro hx
      by_cases hxo : x ∈ outside b
      · exact Or.inr (Or.inr ⟨hx, hxo⟩)
      · obtain ⟨s, z, -, rfl⟩ := mem_iUnion.1 (not_not.1 hxo)
        rw [h.eq_zero_of_mem_vertices hx]
        cases s
        exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rintro (rfl | rfl | hx)
      exacts [hb false, hb true, hx.1]
  have hf : (V ∩ outside b).Finite := hw.finite_vertices.inter_of_left _
  conv_rhs => rw [e]
  rw [h.vertices_eq, h.injOn_vertices.ncard_image, ncard_insert_of_notMem ?_
    (hf.insert _), ncard_insert_of_notMem (fun hx => ho true hx.2) hf]
  rintro (hx | hx)
  exacts [h.ne _ _ hx, ho false hx.2]

/-- **The glued web is a web.** -/
theorem isWeb (hw : IsWeb K V) : IsWeb K' V' where
  isClosed := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := h.image_outside.superset (mem_univ y)
    rw [← (h.isLocalDiffeomorphOn ⟨x, hx⟩).map_nhds_eq', Filter.mem_map]
    filter_upwards [h.isOpen_outside.mem_nhds hx, hw.isClosed.isOpen_compl.mem_nhds
      fun hK => hy ((h.mem_web x hx).2 hK)] with z hz hzK using fun hzK' =>
        hzK ((h.mem_web z hz).1 hzK')
  finite_vertices := h.vertices_eq ▸ (hw.finite_vertices.inter_of_left _).image q
  exists_lineChart y hy := by
    obtain ⟨x, hx, rfl⟩ := h.image_outside.superset (mem_univ y)
    obtain ⟨Q, hQ, hQ', hxQ, hQo, hqQ⟩ := h.exists_localMap hx
    obtain ⟨φ, hxφ, h0, hφ, hφ', hK⟩ := hw.exists_lineChart x
      ⟨(h.mem_web x hx).1 hy.1, fun hV => hy.2 ((h.mem_vertices x hx).2 hV)⟩
    have hx' : Q.symm (q x) = x := by rw [hqQ hxQ, Q.left_inv hxQ]
    refine ⟨Q.symm.trans φ, ⟨hqQ hxQ ▸ Q.map_source hxQ, (congrArg (· ∈ φ.source) hx').mpr hxφ⟩,
      (congrArg φ hx').trans h0, hφ.comp (hQ'.mono fun z hz => hz.1) fun z hz => hz.2,
      hQ.comp (hφ'.mono fun z hz => hz.1) fun z hz => hz.2, fun z hz => ?_⟩
    have hz' := Q.map_target hz.1
    refine Iff.trans ?_ ((h.mem_web _ (hQo hz')).trans (hK _ hz.2))
    rw [hqQ hz', Q.right_inv hz.1]
  exists_coneChart y hy := by
    obtain ⟨x, hx, rfl⟩ := h.image_outside.superset (mem_univ y)
    obtain ⟨Q, -, -, hxQ, hQo, hqQ⟩ := h.exists_localMap hx
    obtain ⟨c₀, hc₀, rfl⟩ := hw.exists_coneChart x ((h.mem_vertices x hx).1 hy)
    obtain ⟨c, hc, h0, hcQ⟩ := hc₀.exists_small (Q.open_source.mem_nhds hxQ)
    have hcQ' (z : Space) : c z ∈ Q.source := hcQ (mem_range_self z)
    have e : q ∘ c = Q ∘ c := funext fun z => hqQ (hcQ' z)
    refine ⟨q ∘ c, ⟨?_, fun z => ?_, ?_, ?_⟩, congrArg q h0⟩
    · rw [e]
      refine .of_continuous_injective_isOpenMap
        (Q.continuousOn.comp_continuous hc.isOpenEmbedding.continuous hcQ')
        (fun z w hzw => hc.isOpenEmbedding.injective (Q.injOn (hcQ' z) (hcQ' w) hzw)) fun U hU => ?_
      rw [image_comp]
      exact Q.isOpen_image_of_subset_source (hc.isOpenEmbedding.isOpenMap U hU)
        ((image_subset_range c U).trans hcQ)
    · exact (hc.isLocalDiffeomorphOn z).comp (hg := h.isLocalDiffeomorphOn ⟨_, hQo (hcQ' z)⟩)
    · rw [← hc.preimage_web]
      exact ext fun z => h.mem_web _ (hQo (hcQ' z))
    · rw [← hc.preimage_vertices]
      exact ext fun z => h.mem_vertices _ (hQo (hcQ' z))

end IsGluing

end FurtherProofs.TightWeb
