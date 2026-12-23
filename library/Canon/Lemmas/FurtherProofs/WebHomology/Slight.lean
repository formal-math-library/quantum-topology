/-
The singular points of the orbifold of a web.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.WebHomology.Double

/-!
# The singular points of the orbifold of a web

In the charts of the orbifold of a web the singular points lie on the coordinate axes.

## Main result

* `FurtherProofs.WebHomology.IsBifold.isSlight`: they have codimension two.
-/

open scoped Manifold ContDiff Topology
open Set GaugeAnalysis.WebAtlas
open InstantonWeb (IsFree)

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]
  {K V : Set N}

/-- Near a singular point the singular points lie on the axes. -/
private theorem exists_chart (h : IsBifold K V) {y : Cover (𝓡 3) N} (hy : y ∉ regular) :
    ∃ f : Space → Cover (𝓡 3) N, f 0 = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧
      ∀ᶠ v in 𝓝 0, f v ∉ regular → ∃ T, ¬IsFree T v := by
  have hK : proj y ∈ K := of_not_not fun h1 => hy ((h.mem_regular_iff y).2 h1)
  by_cases hV : proj y ∈ V
  · obtain ⟨f, b, h1, h2, hb, h3⟩ := h.exists_vertex hV
    refine ⟨f, h1, h2, h3.mono fun v hv hr => ⟨_, (vertexMap_mem_tripod_iff v).1 ?_⟩⟩
    rw [h.mem_regular_iff, not_not, hv] at hr
    exact hb.preimage_web ▸ hr
  · obtain ⟨f, b, h1, ⟨Ψ, h0, hΨ⟩, ⟨Φ, hΦ0, hΦ⟩, h3⟩ := h.exists_edge ⟨hK, hV⟩
    refine ⟨f, h1, ⟨Ψ, h0, hΨ⟩, ?_⟩
    have h4 : IsOpen (GaugeAnalysis.WebAtlas.sq ⁻¹' Φ.source) :=
      Φ.open_source.preimage contDiff_sq.continuous
    have h5 : GaugeAnalysis.WebAtlas.sq 0 ∈ Φ.source := by
      rwa [show GaugeAnalysis.WebAtlas.sq 0 = 0 by simp [GaugeAnalysis.WebAtlas.sq]]
    filter_upwards [h4.mem_nhds h5, h3.eventually_nhds, Ψ.open_source.mem_nhds h0]
      with v hv hv' hvΨ hr
    refine ⟨{1, 2}, fun hfree => hr (h.isSharp _ ?_)⟩
    obtain ⟨e, he, hve, -⟩ := (isDiffeoAt_sq hfree).exists_chart
    refine ⟨f '' {u | u ∈ e.source ∧ GaugeAnalysis.WebAtlas.sq u ∈ Φ.source ∧
      proj (f u) = b (GaugeAnalysis.WebAtlas.sq u)}, ?_, ?_⟩
    · rw [← IsLocalDiffeomorphAt.map_nhds_eq' ⟨Ψ, hvΨ, hΨ⟩]
      exact Filter.image_mem_map (Filter.inter_mem (e.open_source.mem_nhds hve)
        (Filter.inter_mem (h4.mem_nhds hv) hv'))
    · rintro _ ⟨u, ⟨hu, huΦ, hup⟩, rfl⟩ _ ⟨w, ⟨hw, hwΦ, hwp⟩, rfl⟩ huw
      rw [hup, hwp, hΦ huΦ, hΦ hwΦ] at huw
      have h6 := Φ.injOn huΦ hwΦ huw
      rw [← he, ← he] at h6
      rw [e.injOn hu hw h6]

/-- **The singular points** of the orbifold of a web have codimension two. -/
theorem IsBifold.isSlight (h : IsBifold K V) :
    IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N))ᶜ := by
  refine .of_forall isOpen_regular.isClosed_compl (by simp) fun y hy => ?_
  obtain ⟨f, rfl, ⟨Ψ, h0, hΨ⟩, h1⟩ := exists_chart h hy
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 (h1.and (Ψ.open_source.mem_nhds h0))
  refine ⟨f '' O, ?_, O, O ∩ {v | ∃ T, ¬IsFree T v}, f, hOo, inter_subset_left,
    (Ψ.contMDiffOn.congr hΨ |>.mono fun v hv => (hO v hv).2).of_le (by simp), ?_, ?_⟩
  · rw [← IsLocalDiffeomorphAt.map_nhds_eq' ⟨Ψ, h0, hΨ⟩]
    exact Filter.image_mem_map (hOo.mem_nhds h0O)
  · rintro _ ⟨⟨v, hv, rfl⟩, hr⟩
    exact ⟨v, ⟨hv, (hO v hv).1 hr⟩, rfl⟩
  · refine (add_le_add_left (dimH_mono inter_subset_right) 2).trans ?_
    rw [finrank_euclideanSpace_fin]
    exact Official.dimH_setOf_not_isFree_add_two_le (by norm_num)

end FurtherProofs.WebHomology
