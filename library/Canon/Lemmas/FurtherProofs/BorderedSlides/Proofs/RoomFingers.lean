/-
Rooms before and after a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Rooms
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareFingerRegions

/-!
# Rooms and fingers

A finger off a closed set leaves the rooms alone that it does not meet, except behind the line that
is pushed, and the room behind the line reaches the alpha circle beyond the finger's mouth.

## Main results

* `FurtherProofs.BorderedSlides.room_subset_of_fingered`: a finger keeps the rooms behind it.
* `FurtherProofs.BorderedSlides.mem_closure_room_of_fingered`: they reach the alpha line.
* `FurtherProofs.BorderedSlides.regionSet_old_subset`: old regions grow only in the chart.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H H' : CurveSystem S m k} {Z : Set S} {c : H.FingerChart o} {y z : S}

/-- The part of a finger chart at the heights of an interval without `0` and `1` is in one room. -/
theorem symm_mem_room (hcZ : Disjoint c.chart.source Z) {I : Set ℝ} (hI : Convex ℝ I)
    (h0 : (0 : ℝ) ∉ I) (h1 : (1 : ℝ) ∉ I) {v w : E2} (hv : v 1 ∈ I) (hw : w 1 ∈ I)
    (h : c.chart.symm v ∈ room H Z z) : c.chart.symm w ∈ room H Z z := by
  have hconv : Convex ℝ {u : E2 | u 1 ∈ I} :=
    hI.linear_preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap
  refine subset_room (hconv.isPreconnected.image _ c.continuous_symm.continuousOn) ?_
    ⟨v, hv, rfl⟩ h ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(c.mem_complement_iff' (c.symm_mem_source _)).2 ?_,
    Set.disjoint_left.1 hcZ (c.symm_mem_source _)⟩
  rw [c.apply_symm]
  exact ⟨fun h => h0 (h ▸ hu), fun h => h1 (h ▸ hu)⟩

/-- A finger keeps the rooms that it meets at most behind the line that is pushed. -/
theorem room_subset_of_fingered (hf : c.IsFingered H')
    (h : ∀ q ∈ room H Z y, q ∈ c.chart.source → c.chart q 1 < 0) :
    room H Z y ⊆ room H' Z y := by
  by_cases hy : y ∈ H.complement \ Z
  · refine isPreconnected_room.subset_connectedComponentIn (mem_room hy.1 hy.2) fun q hq =>
      ⟨?_, (room_subset hq).2⟩
    by_cases hqs : q ∈ c.chart.source
    · have hlt := h q hq hqs
      refine (hf.mem_complement_iff hqs).2 ⟨(hlt.trans one_pos).ne, fun he => ?_⟩
      exact absurd (fingerProfile_mem_Icc (c.chart q 0)).1 (he ▸ not_le.2 hlt)
    · exact (hf.mem_complement_iff_of_notMem hqs).2 (room_subset hq).1
  · rw [room, connectedComponentIn_eq_empty hy]
    exact empty_subset _

/-- The room behind the line that is pushed reaches the alpha line in the finger. -/
theorem mem_closure_room_of_fingered (hf : c.IsFingered H') (hcZ : Disjoint c.chart.source Z)
    {s : ℝ} (hs : s < 1) (h : c.chart.symm !₂[0, s] ∈ room H' Z y) :
    c.chart.symm !₂[0, 1] ∈ closure (room H' Z y) := by
  have hsub : (fun r : ℝ => c.chart.symm !₂[0, r]) '' Ico s 1 ⊆ room H' Z y := by
    refine subset_room (isPreconnected_Ico.image _
      (c.continuous_symm.comp (by fun_prop)).continuousOn) ?_ ⟨s, ⟨le_rfl, hs⟩, rfl⟩ h
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(hf.mem_complement_iff (c.symm_mem_source _)).2 ?_,
      Set.disjoint_left.1 hcZ (c.symm_mem_source _)⟩
    have h1 : 1 < fingerProfile 0 := one_lt_fingerProfile_iff.2 (by norm_num)
    rw [c.apply_symm]
    exact ⟨by simpa using hr.2.ne, by simpa using (hr.2.trans h1).ne⟩
  refine closure_mono hsub (mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ))
    (f := fun r : ℝ => c.chart.symm !₂[0, r]) ?_ ?_)
  · exact ((c.continuous_symm.comp (by fun_prop)).tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hs] with r hr
    exact ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩

/-- **The region of an old dart grows only in the chart.** -/
theorem regionSet_old_subset {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    {o : Canon.ManifoldOrientation (𝓡 2) S} {H H' : CurveSystem S m k} {c : H.FingerChart o}
    {F : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
    (FF : c.FingerFrame F H' i j u₁ u₂ v v') (hf : c.IsFingered H') (d : H.Dart) :
    H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ⊆
      H.regionSet (dartRegion F.isTransverse d) ∪ c.chart.source := by
  set R := dartRegion F.isTransverse d
  set R' := dartRegion FF.frame.isTransverse (FF.old d)
  have ho' : IsOpen H'.complement := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, hEid, -⟩ := hf.exists_regionsHomeomorph F.isOpen_complement ho'
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  obtain ⟨z, ⟨hzR, hzR'⟩, hzid, hzc⟩ := ((FF.frequently_region d).and_eventually
    ((hEid _ hp).and (c.eventually_notMem_cut hp))).exists
  have hzs : z ∈ E.source := by rw [hEs]; exact ⟨regionSet_subset_complement R hzR, hzc⟩
  have hzE : E z = z := hzid hzs
  by_cases ht : ∃ y ∈ H'.regionSet R', y ∈ c.tip
  · obtain ⟨y, hy, hyt⟩ := ht
    exact (hf.regionSet_subset_tip F.isOpen_complement ho' hy hyt).trans
      (c.tip_subset_source.trans subset_union_right)
  push Not at ht
  have hsub : H'.regionSet R' ⊆ E.target :=
    hEt.symm ▸ fun y hy => ⟨regionSet_subset_complement R' hy, ht y hy⟩
  have hcon : IsPreconnected (E.symm '' H'.regionSet R') := by
    refine IsPreconnected.image ?_ _ (E.continuousOn_symm.mono hsub)
    rw [regionSet_eq_connectedComponentIn hzR']
    exact isPreconnected_connectedComponentIn
  intro q hq
  by_cases hqs : q ∈ c.chart.source
  · exact .inr hqs
  have hqE : q ∈ E.source := by
    rw [hEs]
    exact ⟨(hf.mem_complement_iff_of_notMem hqs).1 (regionSet_subset_complement R' hq),
      fun h => hqs (c.cut_subset_source h)⟩
  refine .inl (subset_regionSet_of_isPreconnected hcon ?_ ⟨z, hzR', ?_⟩ hzR ⟨q, hq, ?_⟩)
  · rintro _ ⟨y, hy, rfl⟩
    have := E.map_target (hsub hy)
    rw [hEs] at this
    exact this.1
  · conv_lhs => rw [← hzE]
    exact E.left_inv hzs
  · conv_lhs => rw [← (hEid q hqs).self_of_nhds hqE]
    exact E.left_inv hqE

end FurtherProofs.BorderedSlides
