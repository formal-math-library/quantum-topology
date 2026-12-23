/-
The bordered diagram of a stage of bigons and squares is nice.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.EndRectangle
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Bordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.CornerCount
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.UnmarkedFaces

/-!
# Niceness of the diagram of a stage

The regions of the bordered diagram of a based stage are the regions of the stage on the side of
the diagram, their corners the darts there off the collar.  A region that misses the direction of
the basepoint is unmarked, so a bigon or a square.  If it meets the shrunk chart, it has a sector
between consecutive ends and two corners on the collar at their directions, so no other sector
and two corners in the diagram, and it is a rectangle at the puncture.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isNiceBordered_bordered`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b : Fin H.genus → Circle → Capped C H}

/-- The ends have different directions. -/
theorem collar_end_injective :
    Injective fun q : Fin (4 * k) => collar C H (Circle.exp (H.angle q)) := by
  intro q q' h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    ((isSmoothEmbedding_collar C H).isEmbedding.injective h)
  obtain ⟨h1, h2⟩ := H.angle_spec.2 q
  obtain ⟨h3, h4⟩ := H.angle_spec.2 q'
  have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hm2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have hm' : m < 1 ∧ -1 < m := ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  obtain rfl : m = 0 := by omega
  exact H.angle_spec.1.injective (by simpa using hm)

/-- The direction of an end on the collar is a crossing of a lower circle with the collar. -/
theorem collar_end_mem_crossings (hγ : IsCapSystem C H γ) {m : ℕ} (w : Fin m → Capped C H)
    (q : Fin (4 * k)) :
    collar C H (Circle.exp (H.angle q)) ∈ (stageSystem γ b w).crossings :=
  ⟨(alphaUnion_stageSystem w).symm.subset (exists_collar_crossing C H q),
    (betaUnion_stageSystem w).symm.subset (.inl (hγ.range_collar_subset (mem_range_self _)))⟩

namespace IsBased

variable (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
include h

omit h in
/-- A crossing in the closure of a region is a corner of it. -/
theorem exists_dart_of_mem_closure {p : (stageSystem γ b (stageBase C H ρ w)).crossings}
    {R : (stageSystem γ b (stageBase C H ρ w)).Region}
    (hp : (p : Capped C H) ∈ closure ((stageSystem γ b (stageBase C H ρ w)).regionSet R)) :
    ∃ q, dartRegion G.isTransverse (p, q) = R := by
  set c := dartChart G.isTransverse p
  obtain ⟨z, hz, hzR⟩ := _root_.mem_closure_iff.1 hp c.chart.source c.chart.open_source c.mem_source
  have hzc := regionSet_subset_complement R hzR
  obtain ⟨q, hq⟩ := exists_mem_openQuadrant
    (fun h => ((mem_complement_iff false).1 hzc).1 ((c.beta_iff z hz).2 h))
    (fun h => ((mem_complement_iff true).1 hzc).1 ((c.alpha_iff z hz).2 h))
  exact ⟨q, eq_of_mem_regionSet (mem_regionSet_dartRegion G.isTransverse (p, q) hz hq) hzR⟩

/-- **The diagram of a polygonal based stage of bigons and squares is nice.** -/
theorem isNiceBordered_bordered (hp : IsPolygonal γ w b ρ)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) :
    IsNiceBordered h.isFreeSystem.bordered := by
  have hb := h.isFreeSystem
  have : NeZero k := ⟨hb.isCapSystem.pos.ne'⟩
  refine ⟨fun p hp => hb.bordered.exists_isCrossingChart hp, ?_⟩
  set D := hb.bordered
  intro x hx hbase
  set R' : Set H.Surface := connectedComponentIn (H.alphaSet ∪ ⋃ j, range (pulled b j))ᶜ x with hR'
  change x ∉ H.alphaSet ∪ ⋃ j, range (pulled b j) at hx
  change Disjoint R' D.baseRay at hbase
  obtain ⟨r₀, hr₀, hout₀⟩ := hb.exists_sideRadius
  set r := min r₀ ρ
  have hr : r ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_min hr₀.1 h.radius_mem.1, (min_le_left _ _).trans_lt hr₀.2⟩
  have hout : ∀ j t, pulled b j t ∉ H.endChart.symm '' closedBall 0 r := fun j t h' =>
    hout₀ j t (image_mono (closedBall_subset_closedBall (min_le_left _ _)) h')
  set f := sideMap C H hr
  have hA : ∀ y ∈ f.source,
      f y ∈ (stageSystem γ b (stageBase C H ρ w)).alphaUnion ↔ y ∈ H.alphaSet := fun y hy => by
    rw [alphaUnion_stageSystem]
    exact sideMap_mem_lower_iff C H hr hy
  have hB : ∀ y ∈ f.source,
      f y ∈ (stageSystem γ b (stageBase C H ρ w)).betaUnion ↔ y ∈ ⋃ j, range (pulled b j) :=
    fun y hy => hb.sideMap_mem_upper_iff hr hout _ hy
  have hxs : x ∈ f.source := fun e => hx (.inl (.inl (.inl e)))
  have hR's : R' ⊆ f.source := fun y hy e =>
    connectedComponentIn_subset _ _ hy (.inl (.inl (.inl e)))
  have hcompl : ∀ y ∈ f.source, f y ∈ (stageSystem γ b (stageBase C H ρ w)).complement ↔
      y ∈ (H.alphaSet ∪ ⋃ j, range (pulled b j))ᶜ := fun y hy =>
    not_congr (or_congr (hA y hy) (hB y hy))
  set R : (stageSystem γ b (stageBase C H ρ w)).Region :=
    ConnectedComponents.mk ⟨f x, (hcompl x hxs).2 hx⟩
  have hfx : f x ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := mem_regionSet.2 ⟨_, rfl⟩
  have hRo : (stageSystem γ b (stageBase C H ρ w)).regionSet R ⊆ f.target :=
    regionSet_subset_outer hb.isCapSystem hfx (f.map_source hxs)
  have himage : f '' R' = (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
    refine subset_antisymm (subset_regionSet_of_isPreconnected
      (isPreconnected_connectedComponentIn.image _ (f.continuousOn.mono hR's)) ?_
      (mem_image_of_mem f (mem_connectedComponentIn hx)) hfx) fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (hcompl y (hR's hy)).2 (connectedComponentIn_subset _ _ hy)
    · have hpre : IsPreconnected ((stageSystem γ b (stageBase C H ρ w)).regionSet R) := by
        rw [regionSet_eq_connectedComponentIn hfx]
        exact isPreconnected_connectedComponentIn
      refine ⟨f.symm z, ?_, f.right_inv (hRo hz)⟩
      refine (hpre.image f.symm (f.continuousOn_symm.mono hRo)).subset_connectedComponentIn
        ⟨f x, hfx, f.left_inv hxs⟩ ?_ (mem_image_of_mem _ hz)
      rintro _ ⟨y, hy, rfl⟩
      refine (hcompl _ (f.map_target (hRo hy))).1 ?_
      rw [f.right_inv (hRo hy)]
      exact regionSet_subset_complement R hy
  have hmem : ∀ y ∈ f.source, y ∈ R' ↔ f y ∈ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
    intro y hy
    rw [← himage]
    refine ⟨mem_image_of_mem f, fun ⟨y', hy', he⟩ => ?_⟩
    rwa [f.injOn (hR's hy') hy he] at hy'
  -- near the puncture the radius is moved beyond one half
  set κ := (r - 1 / 2) / r
  have hκ : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 + t / 2 * κ ∈ Ioo (1 / 2) ρ := fun t ht => by
    have hr0 : 0 < r := by linarith [hr.1]
    have hκ0 : 0 < κ := div_pos (by linarith [hr.1]) hr0
    have hκr : r * κ = r - 1 / 2 := by simp only [κ]; field_simp
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2, hr.1, min_le_right r₀ ρ]⟩
  have hpolar : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, f (chartPolar D t θ) =
      right C H (H.endChart.symm
        (((1 / 2 + t / 2 * κ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := fun t ht θ => by
    rw [← sideMap_polar C H hr (t := t / 2) ⟨by linarith [ht.1], by linarith [ht.2, hr.1]⟩
      (Complex.norm_exp_ofReal_mul_I θ)]
    refine congrArg f ((H.shrunkChart_symm_apply (r := 1 / 2) (by norm_num) _).trans
      (congrArg _ ?_))
    push_cast
    ring
  have hbaseR : ∀ t ∈ Ioo (0 : ℝ) 1, chartPolar D t 0 ∈ D.baseRay := fun t ht =>
    ⟨t, ht, by simp [chartPolar]⟩
  -- the region is unmarked
  have hR : ∀ l, stageBase C H ρ w l ∉ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
    intro l hl
    cases l using Fin.cases with
    | succ l => exact (h.isCapBase.mem l).1 (.inl (hRo hl))
    | zero =>
      have hhalf' : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have hseg := subset_regionSet_of_isPreconnected (isPreconnected_Ioc.image _
        ((continuousOn_segPoint C H h.radius_mem.2).mono Ioc_subset_Icc_self))
        (h.segment_subset_complement _) ⟨ρ, ⟨h.radius_mem.1, le_rfl⟩, rfl⟩ hl
        (show f (chartPolar D (1 / 2) 0) ∈ baseSegment C H ρ from
          ⟨_, ⟨(hκ _ hhalf').1, (hκ _ hhalf').2.le⟩, by
            rw [hpolar _ hhalf', Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
            rfl⟩)
      refine Set.disjoint_left.1 hbase ((hmem _ fun e => ?_).2 hseg) (hbaseR _ hhalf')
      have h0 := congrArg D.endChart (show chartPolar D (1 / 2) 0 = D.puncture from e)
      rw [D.endChart_spec.2.1, chartPolar,
        D.endChart.right_inv (mem_endChart_target D (by simp; norm_num))] at h0
      norm_num at h0
  obtain ⟨m, hm, hcount, hcol⟩ := h.unmarked_corners G hp hhalf hR
  have hAB : H.alphaSet ∩ (⋃ j, range (pulled b j)) ⊆ f.source := fun y hy e => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy.2
    exact (hb.pulled_spec j t).1
      (image_mono ball_subset_closedBall (e ▸ puncture_mem H (by norm_num)))
  have hcor : HasCorners H.alphaSet (⋃ j, range (pulled b j)) m R' :=
    hasCorners_of_darts G.isTransverse hA hB hAB hmem hcount
  have hdisc : Nonempty (R' ≃ₜ ball (0 : ℂ) 1) :=
    ⟨(f.homeomorphOfImageSubsetSource hR's himage).trans ((hp R hR).some.trans
      ((Homeomorph.unitBall.symm.trans
        Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans Homeomorph.unitBall))⟩
  by_cases hmeet : Disjoint R' D.endChart.source
  · refine Or.inl ⟨hmeet, hdisc, ?_⟩
    rcases hm with rfl | rfl
    exacts [.inl hcor, .inr hcor]
  obtain ⟨y, hyR, hys⟩ := Set.not_disjoint_iff.1 hmeet
  have hyb : D.endChart y ∈ ball (0 : ℂ) 1 := D.endChart_spec.2.2.1 ▸ D.endChart.map_source hys
  have hyR2 : D.endChart.symm (D.endChart y) ∈
      connectedComponentIn (D.alphaSet ∪ D.betaSet)ᶜ x := (D.endChart.left_inv hys).symm ▸ hyR
  obtain ⟨p, p', a, c, hgap, θ, hθ, hyr, heq⟩ :=
    exists_endSector hyb (connectedComponentIn_subset _ _ hyR2)
  -- a sector in the region is between consecutive ends, with two crossings on the collar
  have hsector : ∀ {p p' a c}, IsGap D p p' a c →
      endSector D a c ⊆ connectedComponentIn (D.alphaSet ∪ D.betaSet)ᶜ x →
      p.val = p'.val + 1 ∧ a = H.angle p ∧ c = H.angle p' ∧
      ∀ θ ∈ Icc a c, collar C H (Circle.exp θ) ∈
        closure ((stageSystem γ b (stageBase C H ρ w)).regionSet R) := by
    intro p p' a c hgap hsub
    have hhalf' : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨h1, ha, hc⟩ : p.val = p'.val + 1 ∧ a = H.angle p ∧ c = H.angle p' := by
      refine hgap.resolve_right fun ⟨_, _, ha, hc⟩ => ?_
      refine Set.disjoint_left.1 hbase (hsub ⟨(1 / 2, 0), ⟨hhalf', ?_, ?_⟩, rfl⟩) (hbaseR _ hhalf')
      · exact ha ▸ (D.angle_spec.2 p).2
      · rw [hc]; linarith [(D.angle_spec.2 p').1]
    refine ⟨h1, ha, hc, fun θ hθ => ?_⟩
    set g : ℝ × ℝ → Capped C H := fun v => right C H (H.endChart.symm
      (((1 / 2 + v.1 / 2 * κ : ℝ) : ℂ) * Complex.exp ((v.2 : ℂ) * Complex.I)))
    have hsub' : g '' (Ioo 0 1 ×ˢ Ioo a c) ⊆ (stageSystem γ b (stageBase C H ρ w)).regionSet R := by
      rintro _ ⟨v, hv, rfl⟩
      show right C H _ ∈ _
      rw [← hpolar v.1 hv.1 v.2]
      have hvR : chartPolar D v.1 v.2 ∈ R' := hsub (mem_image_of_mem _ hv)
      exact (hmem _ (hR's hvR)).1 hvR
    refine closure_mono hsub' ?_
    have hn : ‖((1 / 2 + (0 : ℝ) / 2 * κ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ =
        1 / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      norm_num
    have hcont : ContinuousAt g (0, θ) := by
      refine ContinuousAt.comp (g := right C H) ((right C H).continuousAt ?_)
        (ContinuousAt.comp (g := H.endChart.symm)
          (H.endChart.continuousAt_symm (mem_endChart_target H (hn.trans_lt (by norm_num))))
          (Continuous.continuousAt (by fun_prop)))
      rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 (hn.trans_lt (by norm_num))),
        hn]
      norm_num
    have hg : g (0, θ) = collar C H (Circle.exp θ) := by
      refine congrArg (fun z => right C H (H.endChart.symm z)) ?_
      rw [Circle.coe_exp]
      push_cast
      ring
    rw [← hg]
    refine hcont.continuousWithinAt.mem_closure_image ?_
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo]
    · exact ⟨⟨le_rfl, zero_le_one⟩, hθ⟩
    · rw [ha, hc]
      exact (H.angle_spec.1 (Fin.lt_def.2 (show p'.val < p.val by omega))).ne
  -- so its ends are corners on the collar
  have hends : ∀ {p p' a c}, IsGap D p p' a c →
      endSector D a c ⊆ connectedComponentIn (D.alphaSet ∪ D.betaSet)ᶜ x → ∀ q, q = p ∨ q = p' →
        ∃ d, dartRegion G.isTransverse d = R ∧
          (d.1 : Capped C H) = collar C H (Circle.exp (H.angle q)) := by
    intro p p' a c hgap hsub q hq
    obtain ⟨h1, ha, hc, hcl⟩ := hsector hgap hsub
    have hlt := H.angle_spec.1 (Fin.lt_def.2 (show p'.val < p.val by omega))
    have hqI : H.angle q ∈ Icc a c := by
      rw [ha, hc]
      rcases hq with rfl | rfl
      exacts [⟨le_rfl, hlt.le⟩, ⟨hlt.le, le_rfl⟩]
    obtain ⟨u, hu⟩ := exists_dart_of_mem_closure G
      (p := ⟨_, collar_end_mem_crossings hb.isCapSystem (stageBase C H ρ w) q⟩) (hcl _ hqI)
    exact ⟨_, hu, rfl⟩
  have hin : endSector D a c ⊆ connectedComponentIn (D.alphaSet ∪ D.betaSet)ᶜ x :=
    hgap.endSector_subset_region ⟨(_, θ), ⟨hyr, hθ⟩, rfl⟩
      (show chartPolar D ‖D.endChart y‖ θ ∈ _ from heq ▸ hyR2)
  have hcap : ∀ {z u}, z = collar C H u → z ∈ ⋃ l, range (γ l) := fun hz =>
    hb.isCapSystem.range_collar_subset ⟨_, hz.symm⟩
  obtain ⟨h1, ha, hc, -⟩ := hsector hgap hin
  obtain ⟨d, hd, hdp⟩ := hends hgap hin p (.inl rfl)
  obtain ⟨rfl, P, hP⟩ := hcol d hd (hcap hdp)
  obtain ⟨d', hd', hdp'⟩ := hends hgap hin p' (.inr rfl)
  refine Or.inr ⟨p', p, h1, ?_, hcor⟩
  refine isEndRectangle_of_endSector (H := D) hdisc h1
    (show endSector D (H.angle p) (H.angle p') ⊆ _ from ha ▸ hc ▸ hin) fun {q q' a' c'} hg hs => ?_
  obtain ⟨h2, -, -, -⟩ := hsector hg hs
  have hinj := collar_end_injective (C := C) (H := H)
  have hne : p ≠ p' := fun e => by rw [e] at h1; omega
  have hPp : (P : Capped C H) = collar C H (Circle.exp (H.angle p')) := by
    rcases hP d' hd' (hcap hdp') with e | e
    · exact absurd (hinj ((hdp.symm.trans (congrArg Subtype.val e).symm).trans hdp')) hne
    · rw [← e, hdp']
  have key : ∀ q₁, q₁ = q ∨ q₁ = q' → q₁ = p ∨ q₁ = p' := fun q₁ hq₁ => by
    obtain ⟨d₁, hd₁, hdq⟩ := hends hg hs q₁ hq₁
    rcases hP d₁ hd₁ (hcap hdq) with e | e
    · exact .inl (hinj (hdq.symm.trans ((congrArg Subtype.val e).trans hdp)))
    · exact .inr (hinj (hdq.symm.trans ((congrArg Subtype.val e).trans hPp)))
  have hq := key q (.inl rfl)
  have hq' := key q' (.inr rfl)
  rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;>
    first
      | exact ⟨rfl, rfl⟩
      | omega

end IsBased

end FurtherProofs.BorderedNice
