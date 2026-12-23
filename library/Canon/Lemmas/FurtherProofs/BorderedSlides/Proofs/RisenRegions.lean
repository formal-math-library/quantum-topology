/-
Where the regions after a finger come from.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerLeaves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RisingPush

/-!
# Regions after a rising push

A finger is made by an isotopy that moves no point of its chart down.  So the points of a region
after the finger come from the region in its place before, the points of the finger from the region
behind it, and points beyond the crossed line may also come from the region that the finger crosses.

## Main results

* `FurtherProofs.BorderedSlides.regionSet_old_subset_image`: the regions in the place of old ones.
* `FurtherProofs.BorderedSlides.regionSet_tip_subset_image`: the tip of the finger.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)
open Sutured.Nice (cut_union_tip_subset eventually_agree component_cases regionSet_eq_component
  image_connectedComponentIn_source)

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o}

/-- The points of a convex part of the chart off the two lines are in one region. -/
theorem mem_regionSet_of_convex (c : H.FingerChart o) {P : Set E2} (hP : Convex ℝ P)
    (h : ∀ v ∈ P, v 1 ≠ 0 ∧ v 1 ≠ 1) {v w : E2} (hv : v ∈ P) (hw : w ∈ P) {R : H.Region}
    (hR : c.chart.symm v ∈ H.regionSet R) : c.chart.symm w ∈ H.regionSet R := by
  refine subset_regionSet_of_isPreconnected
    (hP.isPreconnected.image _ c.continuous_symm.continuousOn) ?_ ⟨v, hv, rfl⟩ hR ⟨w, hw, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (c.mem_complement_iff' (c.symm_mem_source _)).2 (by rw [c.apply_symm]; exact h u hu)

/-- The lower half of the chart is convex. -/
theorem convex_lower : Convex ℝ {v : E2 | v 1 < 0} :=
  (convex_Iio (0 : ℝ)).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap

/-- The part of the chart beyond the alpha line is convex. -/
theorem convex_upper : Convex ℝ {v : E2 | 1 < v 1} :=
  (convex_Ioi (1 : ℝ)).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap

/-- **Where a point comes from**: from the region in the place of its own, or it is beyond the
alpha line and comes from the strip. -/
theorem mem_regionSet_or_strip {φ : S → S} (hφ : IsRise c φ)
    {E : OpenPartialHomeomorph S S} (hEs : E.source = H.complement \ c.cut)
    (hEid : ∀ z ∉ c.chart.source, ∀ᶠ y in 𝓝 z, y ∈ E.source → E y = y)
    (hE : ∀ v ∈ fingerDomain, ∃ w, E (c.chart.symm v) = c.chart.symm w ∧
      (v 1 < 0 → w 1 < 1 ∧ w 1 < fingerProfile (w 0)) ∧
      (1 < v 1 → 1 < w 1 ∧ fingerProfile (w 0) < w 1) ∧
      (v 1 ∈ Ioo 0 1 → fingerProfile (w 0) < w 1 ∧ w 1 < 1 ∧ 0 < v 0 * w 0))
    {R : H.Region} {y z : S} (hy : y ∈ H.regionSet R) (hys : y ∈ E.source) (hz : φ z = E y)
    (hzc : z ∈ H.complement) :
    z ∈ H.regionSet R ∨ z ∈ H.regionSet c.stripRegion ∧
      ∀ w : E2, 1 < w 1 → c.chart.symm w ∈ H.regionSet R := by
  by_cases hyc : y ∈ c.chart.source
  · have hv : c.chart y ∈ fingerDomain := (c.mem_complement_diff_cut_iff hyc).1 (hEs ▸ hys)
    obtain ⟨w, hw, hlow, hhigh, hmid⟩ := hE _ hv
    rw [c.chart.left_inv hyc] at hw
    have hzs : z ∈ c.chart.source := hφ.mem_source_iff.1 (hz ▸ hw ▸ c.symm_mem_source w)
    have hzw : c.chart (φ z) = w := by rw [hz, hw, c.apply_symm]
    have hle := hφ.le z hzs
    have hneg := hφ.neg_iff z hzs
    have hpos := hφ.pos_iff z hzs
    rw [hzw] at hle hneg hpos
    have hyR : c.chart.symm (c.chart y) ∈ H.regionSet R := by rwa [c.chart.left_inv hyc]
    have hzc' := (c.mem_complement_iff' hzs).1 hzc
    rcases lt_trichotomy (c.chart y 1) 0 with h | h | h
    · refine .inl (c.chart.left_inv hzs ▸ mem_regionSet_of_convex c convex_lower
        (fun v (hv : v 1 < 0) => ⟨hv.ne, (hv.trans one_pos).ne⟩) h (hneg.2 (hlow h).2) hyR)
    · exact absurd h hv.1
    have hz0 : 0 < c.chart z 1 := by
      rcases lt_or_gt_of_ne hv.2.1 with h1 | h1
      exacts [hpos.2 (hmid ⟨h, h1⟩).1, hpos.2 (hhigh h1).2]
    have hstrip : c.chart z 1 < 1 → z ∈ H.regionSet c.stripRegion := fun h1 =>
      c.chart.left_inv hzs ▸ c.symm_mem_stripRegion ⟨hz0, h1⟩
    rcases lt_or_gt_of_ne hv.2.1 with h1 | h1
    · have hRs : R = c.stripRegion :=
        eq_of_mem_regionSet hyR (c.symm_mem_stripRegion ⟨h, h1⟩)
      exact .inl (hRs ▸ hstrip (hle.trans_lt (hmid ⟨h, h1⟩).2.1))
    · have hup : ∀ w : E2, 1 < w 1 → c.chart.symm w ∈ H.regionSet R := fun w hw =>
        mem_regionSet_of_convex c convex_upper
          (fun v (hv : 1 < v 1) => ⟨(one_pos.trans hv).ne', hv.ne'⟩) h1 hw hyR
      rcases lt_or_gt_of_ne hzc'.2 with h2 | h2
      exacts [.inr ⟨hstrip h2, hup⟩, .inl (c.chart.left_inv hzs ▸ hup _ h2)]
  · have hEy : E y = y := (hEid y hyc).self_of_nhds hys
    have hzy : φ z = z := hφ.apply_of_notMem z fun h => hyc (hEy ▸ hz ▸ hφ.mem_source z h)
    exact .inl ((hzy.symm.trans (hz.trans hEy)) ▸ hy)

variable [T2Space S] {G : H.CurveFrame o} {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame G H' i j u₁ u₂ v v')

/-- If near a point of a curve there are only two regions, then the second one is on the other side
of the curve from the first. -/
theorem sideMem_not {a : Bool} {i : Fin m} {u : ℝ} {v : Bool} (hu : u ∉ G.times a i)
    {R₀ R : H.Region} (hv : G.SideMem a i u v R₀)
    (hR : G.core a i u ∈ closure (H.regionSet R))
    (hnear : ∀ᶠ z in 𝓝 (G.core a i u), z ∈ H.complement →
      z ∈ H.regionSet R₀ ∨ z ∈ H.regionSet R) : G.SideMem a i u (!v) R := by
  obtain ⟨R', hR'⟩ := G.exists_sideMem hu (!v)
  have ht : Tendsto (fun w : ℝ => G.band a i (u, sgn (!v) * w)) (𝓝[>] 0) (𝓝 (G.core a i u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band a i).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  obtain ⟨w, hw, hw'⟩ := (hR'.and (ht.eventually hnear)).exists
  rcases hw' (regionSet_subset_complement R' hw) with h | h
  · obtain ⟨v₁, hv₁⟩ := G.exists_sideMem_of_mem_closure hu hR
    rcases Bool.eq_or_eq_not v₁ v with rfl | rfl
    · rwa [G.sideMem_unique hv₁ hv, ← eq_of_mem_regionSet hw h]
    · exact hv₁
  · exact eq_of_mem_regionSet hw h ▸ hR'

/-- **The regions in the place of old ones** come from these and, if they are beyond the crossed
line, from the region that the finger crosses. -/
theorem regionSet_old_subset_image (hf : c.IsFingered H') {φ : S ≃ₜ S} (hφ : IsRise c φ)
    (hdense : closure H.complement = univ) {X : Set S} (hX : IsClosed X) {d : H.Dart}
    (hd : H.regionSet (dartRegion G.isTransverse d) ⊆ X)
    (hfar : (∀ w : E2, 1 < w 1 → c.chart.symm w ∈ H.regionSet (dartRegion G.isTransverse d)) →
      H.regionSet c.stripRegion ⊆ X) :
    H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ⊆ φ '' X := by
  obtain ⟨E, hEs, hEt, hEid, hE⟩ :=
    hf.exists_regionsHomeomorph G.isOpen_complement FF.frame.isOpen_complement
  have hp : (d.1 : S) ∉ c.chart.source := fun h => by
    linarith [(c.alpha_iff _ h).1 d.1.2.1, (c.beta_iff _ h).1 d.1.2.2]
  have hC : IsClosed (c.chart.symm '' Metric.closedBall (0 : E2) 4) :=
    ((isCompact_closedBall _ _).image c.continuous_symm).isClosed
  have hpC : (d.1 : S) ∉ c.chart.symm '' Metric.closedBall (0 : E2) 4 := fun ⟨v, _, hv⟩ =>
    hp (hv ▸ c.symm_mem_source v)
  obtain ⟨z, ⟨hzR, hzR'⟩, ⟨-, hid⟩, hzC⟩ := ((FF.frequently_region d).and_eventually
    ((eventually_agree hf hEs hEt hEid hp).and (hC.isOpen_compl.mem_nhds hpC))).exists
  have hzc : z ∉ c.cut := fun h => hzC (cut_union_tip_subset c (Or.inl h))
  have hzt : z ∉ c.tip := fun h => hzC (cut_union_tip_subset c (Or.inr h))
  have hzs : z ∈ E.source := hEs ▸ ⟨regionSet_subset_complement _ hzR, hzc⟩
  have hR' : H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) =
      E '' connectedComponentIn (H.complement \ c.cut) z := by
    rw [regionSet_eq_component hf G FF.frame hzR' hzt, ← hEt, ← hEs,
      image_connectedComponentIn_source E hzs, hid hzs]
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hopen : IsOpen (φ ⁻¹' H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d))) := by
    rw [regionSet_eq_connectedComponentIn hzR']
    exact FF.frame.isOpen_complement.connectedComponentIn.preimage φ.continuous
  have hsub : φ ⁻¹' H'.regionSet (dartRegion FF.frame.isTransverse (FF.old d)) ∩ H.complement ⊆
      X := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨y, hy, hyx⟩ := hR'.subset hx
    have hyR := (component_cases c hzR hzc).1 hy
    rcases mem_regionSet_or_strip hφ hEs hEid hE hyR
      (hEs ▸ connectedComponentIn_subset _ _ hy) hyx.symm hxc with h | ⟨h, hup⟩
    exacts [hd h, hfar hup h]
  intro x hx
  refine ⟨φ.symm x, closure_minimal hsub hX ?_, φ.apply_symm_apply x⟩
  exact (dense_iff_closure_eq.2 hdense).open_subset_closure_inter hopen
    (show φ (φ.symm x) ∈ _ by rwa [φ.apply_symm_apply])

/-- **The tip of the finger** comes from the region behind it. -/
theorem regionSet_tip_subset_image (hf : c.IsFingered H') {φ : S ≃ₜ S} (hφ : IsRise c φ) {X : Set S}
    (hlow : ∀ w : E2, w 1 < 0 → c.chart.symm w ∈ X) (r : Bool) :
    H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, true, true))) ⊆ φ '' X := by
  obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip r
  intro x hx
  obtain ⟨w, ⟨-, hw⟩, rfl⟩ :=
    hf.regionSet_subset_tip G.isOpen_complement FF.frame.isOpen_complement hz hzt hx
  have hs : φ.symm (c.chart.symm w) ∈ c.chart.source :=
    hφ.mem_source_iff.1 (by rw [φ.apply_symm_apply]; exact c.symm_mem_source w)
  refine ⟨φ.symm (c.chart.symm w), c.chart.left_inv hs ▸ hlow _ ((hφ.neg_iff _ hs).2 ?_),
    φ.apply_symm_apply _⟩
  rwa [φ.apply_symm_apply, c.apply_symm]

/-- A part of the chart next to the strip lies in the region across the edge between them. -/
theorem symm_mem_flipDart {a : Bool} {l : Fin m} {u : ℝ} {w : Bool} {t : H.Dart}
    (ht : G.OnEdge a l u w t) (hs : dartRegion G.isTransverse t = c.stripRegion) {P : Set E2}
    (hP : Convex ℝ P) (hP01 : ∀ x ∈ P, x 1 ≠ 0 ∧ x 1 ≠ 1) {q : E2}
    (hq : c.chart.symm q = G.core a l u) (hqP : q ∈ closure P)
    (hnear : ∀ᶠ x in 𝓝 q, x 1 ≠ 0 → x 1 ≠ 1 → x 1 ∈ Ioo 0 1 ∨ x ∈ P) {x : E2} (hx : x ∈ P) :
    c.chart.symm x ∈ H.regionSet (dartRegion G.isTransverse (H.flipDart a t)) := by
  have hxc : c.chart.symm x ∈ H.complement :=
    (c.mem_complement_iff' (c.symm_mem_source x)).2 (by rw [c.apply_symm]; exact hP01 x hx)
  set R : H.Region := ConnectedComponents.mk ⟨_, hxc⟩
  have hxR : c.chart.symm x ∈ H.regionSet R := mem_regionSet.2 ⟨hxc, rfl⟩
  have hPR : ∀ y ∈ P, c.chart.symm y ∈ H.regionSet R := fun y hy =>
    mem_regionSet_of_convex c hP hP01 hx hy hxR
  have hqs := c.symm_mem_source q
  suffices h : G.SideMem a l u (!w) R by
    rwa [G.sideMem_unique ht.flip_side.dartRegion h]
  refine sideMem_not ht.1 (hs ▸ ht.dartRegion)
    (hq ▸ map_mem_closure c.continuous_symm hqP hPR) ?_
  rw [← hq]
  have hc : Tendsto c.chart (𝓝 (c.chart.symm q)) (𝓝 q) := by
    simpa [ContinuousAt, c.apply_symm] using c.chart.continuousAt hqs
  filter_upwards [hc.eventually hnear, c.chart.open_source.mem_nhds hqs] with z hz hzs hzc
  obtain ⟨h0, h1⟩ := (c.mem_complement_iff' hzs).1 hzc
  rw [← c.chart.left_inv hzs]
  exact (hz h0 h1).imp (fun h => c.symm_mem_stripRegion h) (hPR _)

/-- The region behind the pushed edge holds the lower half of the chart. -/
theorem symm_mem_behind {l : Fin m} {u : ℝ} {w : Bool} {t : H.Dart} (ht : G.OnEdge false l u w t)
    (hs : dartRegion G.isTransverse t = c.stripRegion)
    (hq : c.chart.symm !₂[0, 0] = G.core false l u) {x : E2} (hx : x 1 < 0) :
    c.chart.symm x ∈ H.regionSet (dartRegion G.isTransverse (H.flipDart false t)) := by
  have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio]
    exact self_mem_Iic
  refine symm_mem_flipDart ht hs convex_lower
    (fun y (hy : y 1 < 0) => ⟨hy.ne, (hy.trans one_pos).ne⟩) hq
    (map_mem_closure (f := fun r : ℝ => (!₂[0, r] : E2)) (by fun_prop) h0
      fun r hr => by simpa using hr) ?_ hx
  filter_upwards [((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).tendsto' !₂[0, 0] 0
    (by simp)).eventually_lt_const one_pos] with y hy h _
  exact (lt_or_gt_of_ne h).symm.imp (fun h => ⟨h, hy⟩) id

/-- The region beyond the crossed edge holds the part of the chart beyond the alpha line. -/
theorem symm_mem_beyond {l : Fin m} {u : ℝ} {w : Bool} {a : H.Dart} (ha : G.OnEdge true l u w a)
    (hs : dartRegion G.isTransverse a = c.stripRegion)
    (hq : c.chart.symm !₂[0, 1] = G.core true l u) {x : E2} (hx : 1 < x 1) :
    c.chart.symm x ∈ H.regionSet (dartRegion G.isTransverse (H.flipDart true a)) := by
  have h0 : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  refine symm_mem_flipDart ha hs convex_upper
    (fun y (hy : 1 < y 1) => ⟨(one_pos.trans hy).ne', hy.ne'⟩) hq
    (map_mem_closure (f := fun r : ℝ => (!₂[0, r] : E2)) (by fun_prop) h0
      fun r hr => by simpa using hr) ?_ hx
  filter_upwards [((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).tendsto' !₂[0, 1] 1
    (by simp)).eventually_const_lt one_pos] with y hy _ h
  exact (lt_or_gt_of_ne h).imp (fun h => ⟨hy, h⟩) id

end FurtherProofs.BorderedSlides
