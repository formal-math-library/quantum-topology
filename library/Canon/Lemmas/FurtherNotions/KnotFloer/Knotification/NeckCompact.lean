/-
A three-manifold completed by a neck stays compact and connected.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# Compact and connected manifolds with a neck

A three-manifold completed by a neck stays compact and connected.

## Main results

* `FurtherNotions.KnotFloer.compactSpace_of_isNeck`, `FurtherNotions.KnotFloer.connectedSpace_of_isNeck`.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {i : N → M}
  {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}

/-- A point which lies in a ball is a point of the neck. -/
theorem mem_image_neck_of_isNeck (h : IsNeck i G b) {y : N} (hy : y ∉ G '' ({0} ×ˢ univ)) {j : Bool}
    {w : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≤ 1) (hw : w ∈ ball 0 r) (e : i y = b j w) :
    y ∈ G '' (Ioo (-r) r ×ˢ univ) := by
  have h0 : w ≠ 0 := by
    rintro rfl
    exact (h.image_compl ▸ mem_image_of_mem i hy : i y ∈ (range fun c => b c 0)ᶜ) ⟨j, e.symm⟩
  have hn : ‖w‖ ∈ Ioo 0 r := ⟨norm_pos_iff.2 h0, mem_ball_zero_iff.1 hw⟩
  have hn' : ‖w‖ ∈ Ioo 0 1 := ⟨hn.1, hn.2.trans_le hr⟩
  have hv : ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.1.ne']
  have hG := h.apply_neck ‖w‖ hn' ⟨_, hv⟩
  rw [smul_inv_smul₀ hn.1.ne'] at hG
  have key : ∀ s ∈ Ioo (-r) r, s ≠ 0 → i (G (s, ⟨_, hv⟩)) = b j w →
      y ∈ G '' (Ioo (-r) r ×ˢ univ) := fun s hs hs0 hi =>
    ⟨(s, ⟨_, hv⟩), ⟨hs, mem_univ _⟩, h.injOn_compl (h.notMem_middle
      ⟨(neg_le_neg hr).trans_lt hs.1, hs.2.trans_le hr⟩ hs0 _) hy (hi.trans e.symm)⟩
  cases j
  · exact key (-‖w‖) ⟨neg_lt_neg hn.2, (neg_neg_of_pos hn.1).trans (hn.1.trans hn.2)⟩
      (neg_ne_zero.2 hn.1.ne') hG.2
  · exact key ‖w‖ ⟨(neg_neg_of_pos (hn.1.trans hn.2)).trans hn.1, hn.2⟩ hn.1.ne' hG.1

variable [T2Space N]

/-- A manifold completed by a neck is compact. -/
theorem compactSpace_of_isNeck [CompactSpace M] (h : IsNeck i G b) : CompactSpace N := by
  obtain ⟨k, hk, hki⟩ := h.exists_smoothInverse
  have hb : ∀ j, IsOpen (b j '' ball 0 (1 / 2)) := fun j => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := ball_subset_ball (by norm_num) hw
    exact Manifold.map_nhds_eq_of_bijective_mfderiv (((h.contMDiffOn_ball j).contMDiffAt
      (isOpen_ball.mem_nhds hw')).of_le (by simp)) (h.bijective_mfderiv_ball j w hw') ▸
        image_mem_map (isOpen_ball.mem_nhds hw)
  have h₁ : IsCompact (G '' (Icc (-1 / 2) (1 / 2) ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn (h.contMDiffOn_neck.continuousOn.mono
      (Set.prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) le_rfl))
  have h₂ : IsCompact (k '' (⋃ j, b j '' ball 0 (1 / 2))ᶜ) := by
    refine (isOpen_iUnion hb).isClosed_compl.isCompact.image_of_continuousOn fun x hx =>
      (hk x ?_).1.continuousAt.continuousWithinAt
    rintro ⟨j, rfl⟩
    exact hx (mem_iUnion.2 ⟨j, 0, by simp, rfl⟩)
  refine ⟨(h₁.union h₂).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
  by_cases hy : y ∈ G '' ({0} ×ˢ univ)
  · exact .inl (image_mono (Set.prod_mono (singleton_subset_iff.2 (by norm_num)) le_rfl) hy)
  by_cases hy' : i y ∈ ⋃ j, b j '' ball 0 (1 / 2)
  · obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 hy'
    exact .inl (image_mono (Set.prod_mono (by
      rw [neg_div]
      exact Ioo_subset_Icc_self) le_rfl) (mem_image_neck_of_isNeck h hy (by norm_num) hw e.symm))
  · exact .inr ⟨i y, hy', (hki y hy).2⟩

/-- A manifold completed by a neck is connected. -/
theorem connectedSpace_of_isNeck [T2Space M] [ConnectedSpace M] (h : IsNeck i G b) :
    ConnectedSpace N := by
  obtain ⟨k, hk, hki⟩ := h.exists_smoothInverse
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : Nonempty N := ⟨G (0, v₀)⟩
  have hc : IsPreconnected (G '' ({0} ×ˢ univ))ᶜ := by
    have h₁ := (Manifold.isPreconnected_diff_finite (I := 𝓡 3) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) isOpen_univ (isPreconnected_univ (α := M))
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range fun c => b c 0)).image k
          fun x hx => (hk x hx.2).1.continuousAt.continuousWithinAt
    convert h₁ using 1
    ext y
    constructor
    · exact fun hy => ⟨i y, ⟨mem_univ _, (hki y hy).1⟩, (hki y hy).2⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hk x hx.2).2.1
  have hd : closure (G '' ({0} ×ˢ univ))ᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ G '' ({0} ×ˢ univ)
    · obtain ⟨⟨t, v⟩, ⟨rfl, -⟩, rfl⟩ := hy
      have hG : Tendsto (fun s => G (s, v)) (𝓝[>] 0) (𝓝 (G (0, v))) :=
        ((h.contMDiffAt (by simp) v).continuousAt.tendsto.comp
          (continuous_id.prodMk continuous_const).continuousAt).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hG ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact h.notMem_middle ⟨neg_one_lt_zero.trans hs.1, hs.2⟩ hs.1.ne' v
    · exact subset_closure hy
  exact { isPreconnected_univ := hd ▸ hc.closure, toNonempty := this }

end FurtherNotions.KnotFloer
