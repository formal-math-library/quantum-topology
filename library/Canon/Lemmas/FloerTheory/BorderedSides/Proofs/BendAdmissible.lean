/-
Provincial admissibility and placement under shrinking the chart and under stabilisation.
-/
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Index
import Canon.Lemmas.FloerTheory.BorderedMoves.Curves
import Canon.Lemmas.FloerTheory.BorderedSides.Placed
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Stabilisation and provincial admissibility

A bend is read off as a stabilisation once the chart at the puncture is shrunk, so that the region
of the basepoint has an open piece off the chart.  The shrunk diagram is one move away, stays
placed and stays provincially admissible.  A stabilisation in the region of the basepoint keeps
provincial admissibility: a periodic domain which vanishes next to the puncture pulls back.

## Main definitions

* `FloerTheory.BorderedSides.shrunk`: a diagram with half the chart at the puncture.

## Main results

* `FloerTheory.BorderedSides.isProvinciallyAdmissible_of_baseStabilisation`: stabilisations.
* `FloerTheory.BorderedSides.IsPlaced.shrunk`: the shrunk diagram is placed where the diagram is.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **A stabilisation in the region of the basepoint keeps provincial admissibility.** -/
theorem isProvinciallyAdmissible_of_baseStabilisation {H H' : AnalyticBorderedDiagram Z}
    (e : BaseStabilisation H H') (hH : H.IsProvinciallyAdmissible) :
    H'.IsProvinciallyAdmissible := by
  rintro n ⟨hreg, hbase, hcorner⟩ hend hpos
  have hn : ∀ a ∉ H'.alphaSet ∪ H'.betaSet,
      ∀ b ∈ connectedComponentIn (H'.alphaSet ∪ H'.betaSet)ᶜ a, n b = n a := fun a ha b hb =>
    hreg a ⟨mem_univ _, ha⟩ b (by rwa [← compl_eq_univ_sdiff])
  have h0 : ∀ b ∈ H'.baseRegion, n b = 0 := fun b hb => by
    obtain ⟨r, hr, hbr⟩ := mem_iUnion₂.1 hb
    have hr' : r ∉ H'.alphaSet ∪ H'.betaSet :=
      connectedComponentIn_nonempty_iff.1 ⟨b, hbr⟩
    exact (hn r hr' b hbr).trans (hbase r hr)
  set m := e.pullDomain n with hm
  have hconst := e.pullDomain_const hn h0
  have hperiodic : H.IsPeriodicDomain m := by
    refine ⟨fun a ha b hb => hconst a ha.2 b (by rwa [compl_eq_univ_sdiff]), fun b hb => ?_,
      fun p hp c hc q hq => ?_⟩
    · obtain ⟨hs, -⟩ := DomainFiniteness.baseRay_subset H hb
      rw [hm, e.pullDomain_apply n (e.source_endChart hs)]
      exact hbase _ (e.image_baseRay ▸ mem_image_of_mem e.map hb)
    · have hps : p ∈ e.map.source := e.mem_source_of_mem (Or.inl hp.1)
      set φ := (Homeomorph.Set.univ H.Surface).symm.toOpenPartialHomeomorph.trans c
      have hφt : φ.target = ball 0 1 := by simp [φ, hc.1]
      have hφs : ∀ z, φ.symm z = ((c.symm z : (univ : Set H.Surface)) : H.Surface) := fun z => rfl
      have h0t : (0 : ℂ) ∈ φ.target := hφt ▸ mem_ball_self one_pos
      have h00 : φ.symm 0 = p := (hφs 0).trans hc.2.1
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem
        ((φ.continuousAt_symm h0t).preimage_mem_nhds
          (e.map.open_source.mem_nhds (h00.symm ▸ hps)))
        (φ.open_target.mem_nhds h0t))
      set t := min ε 1
      have ht : 0 < t := lt_min hε one_pos
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      have hmul : ∀ z ∈ ball (0 : ℂ) 1, (t : ℂ) * z ∈ φ.target ∧
          φ.symm ((t : ℂ) * z) ∈ e.map.source := fun z hz => by
        have hlt : ‖(t : ℂ) * z‖ < ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact (mul_lt_of_lt_one_right ht (mem_ball_zero_iff.1 hz)).trans_le (min_le_left _ _)
        exact ⟨(hεs (mem_ball_zero_iff.2 hlt)).2, (hεs (mem_ball_zero_iff.2 hlt)).1⟩
      set χ : OpenPartialHomeomorph ℂ H'.Surface :=
        ((Homeomorph.mulLeft₀ (t : ℂ) ht').toOpenPartialHomeomorph.trans
          (φ.symm.trans e.map)).restrOpen (ball 0 1) isOpen_ball with hχ
      have hχs : χ.source = ball 0 1 := by
        ext z
        refine ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, (hmul z h).1, (hmul z h).2⟩, h⟩⟩
      have hχv : ∀ z, χ z = e.map (φ.symm ((t : ℂ) * z)) := fun z => rfl
      set c' := FloerAnalysis.CornerChart.onUniv χ.symm
      have hc's : ∀ z, ((c'.symm z : (univ : Set H'.Surface)) : H'.Surface) = χ z := fun z => rfl
      have hc' : Manifold3.IsCrossingChart univ H'.alphaSet H'.betaSet (e.map p) c' := by
        refine ⟨by simp [c', FloerAnalysis.CornerChart.onUniv, hχs], ?_, fun z hz => ?_⟩
        · rw [hc's, hχv, mul_zero, h00]
        · obtain ⟨hzt, hzs⟩ := hmul z hz
          have hax := hc.2.2 ((t : ℂ) * z) (hφt ▸ hzt)
          rw [hc's, hχv, e.map_mem_alphaSet_iff hzs, e.map_mem_betaSet_iff hzs, hφs]
          exact ⟨hax.1.trans (by simp [ht.ne']), hax.2.trans (by simp [ht.ne'])⟩
      choose w hw using fun j : ZMod 4 => Manifold3.sector_nonempty j
      have hsum := hcorner (e.map p)
        ⟨(e.map_mem_alphaSet_iff hps).2 hp.1, (e.map_mem_betaSet_iff hps).2 hp.2⟩ c' hc'
        (fun j => χ (w j)) fun j => ⟨w j, hw j, hc's _⟩
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
      have hwb := Manifold3.sector_subset_ball j (hw j)
      have hin : φ.symm ((t : ℂ) * w j) ∈ cornerSet c j :=
        ⟨_, Manifold3.smul_mem_sector (hw j) ht (min_le_right _ _), (hφs _).symm⟩
      have hcon := (hc.isPreconnected_cornerSet j).subset_connectedComponentIn hin
        ((hc.cornerSet_subset j).trans_eq (compl_eq_univ_sdiff _).symm) (hq j)
      rw [hm, hconst _ ((hc.cornerSet_subset j hin).2) _ hcon,
        e.pullDomain_apply n (hmul _ hwb).2, hχv]
  have hzero := hH m hperiodic (fun a ha => ?_) fun a ha => ?_
  · intro y hy
    obtain ⟨a, ⟨ha, has⟩, rfl⟩ := e.compl_curves_eq.subset hy
    rw [← e.pullDomain_apply n has]
    exact hzero a ha
  · have has := e.source_endChart ha.1
    rw [hm, e.pullDomain_apply n has]
    exact hend _ ⟨e.chart_image ▸ mem_image_of_mem e.map ha.1,
      fun h => ha.2 ((e.map_mem_alphaSet_iff has).1 h)⟩
  · by_cases has : a ∈ e.map.source
    · rw [hm, e.pullDomain_apply n has]
      exact hpos _ fun h =>
        ha (h.imp (e.map_mem_alphaSet_iff has).1 (e.map_mem_betaSet_iff has).1)
    · exact (if_neg has : m a = 0).ge

/-! ### Half the chart -/

open FloerTheory.BorderedMoves

variable (H : AnalyticBorderedDiagram Z)

/-- Half of the unit is an admissible radius. -/
theorem half_mem_Ioc : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 :=
  ⟨one_half_pos, half_le_self zero_le_one⟩

/-- The curves of the diagram in the half disc cross. -/
theorem crosses_shrink : ((AlphaCurves.self H).shrink one_half_pos half_mem_Ioc.2).Crosses
    ((BetaCurves.self H).shrink half_mem_Ioc.2) :=
  H.transverse

/-- A diagram with the chart at the puncture shrunk to half of the disc. -/
def shrunk : AnalyticBorderedDiagram Z :=
  ((AlphaCurves.self H).shrink one_half_pos half_mem_Ioc.2).diagram
    ((BetaCurves.self H).shrink half_mem_Ioc.2) half_mem_Ioc (crosses_shrink H)

/-- Shrinking the chart is a move. -/
theorem isStep_shrunk : IsStep H (shrunk H) :=
  Or.inl ⟨surfaceMatchOfSelf half_mem_Ioc (crosses_shrink H),
    ⟨Equiv.refl _, fun _ => image_id _⟩, fun _ => image_id _, univ, univ_mem,
    FloerAnalysis.Isotopy.AmbientIsotopy.refl, Equiv.refl _, fun _ => (image_id _).trans (image_id _)⟩

/-- A point of the chart off the α-curves is in the region of one of the half disc. -/
theorem exists_mem_endDisc {a : H.Surface} (ha : a ∈ H.endChart.source \ H.alphaSet) :
    ∃ b ∈ endDisc H (1 / 2) \ H.alphaSet, b ∉ H.betaSet ∧
      b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  set z := H.endChart a with hzdef
  have hz : z ∈ ball (0 : ℂ) 1 := htgt ▸ H.endChart.map_source ha.1
  set γ : ℝ → H.Surface := fun t => H.endChart.symm ((t : ℂ) * z)
  have hball : ∀ t ∈ Icc (1 / 2 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht =>
    AnalyticBorderedDiagram.mul_mem_ball ⟨one_half_pos.trans_le ht.1, ht.2⟩ hz
  have hγ1 : γ 1 = a := by
    simp only [γ, Complex.ofReal_one, one_mul]
    exact H.endChart.left_inv ha.1
  have hoff : γ '' Icc (1 / 2 : ℝ) 1 ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have hmemt : (t : ℂ) * z ∈ H.endChart.target := htgt ▸ hball t ht
    have hsrc := H.endChart.map_target hmemt
    have ht0 : (0 : ℝ) < t := one_half_pos.trans_le ht.1
    rcases hmem with ((h | h) | h) | h
    · have h' := congrArg H.endChart (mem_singleton_iff.1 h)
      rw [H.endChart.right_inv hmemt, hp0, mul_eq_zero,
        or_iff_right (Complex.ofReal_ne_zero.2 ht0.ne')] at h'
      exact ha.2 (Or.inl (Or.inl (H.endChart.injOn ha.1 hp (hzdef ▸ h'.trans hp0.symm))))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi hsrc
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      refine ha.2 (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
      rw [← H.endChart.left_inv ha.1, H.arc_rays i z hz]
      rcases (H.arc_rays i _ (hball t ht)).1 hi with h0 | ⟨q, hq, hq'⟩
      · exact Or.inl ((mul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 ht0.ne'))
      · exact Or.inr ⟨q, hq, (ray_iff_scaled ht0 z _).2 hq'⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
  have hγc : ContinuousOn γ (Icc (1 / 2 : ℝ) 1) :=
    H.endChart.continuousOn_symm.comp (by fun_prop) fun t ht => htgt ▸ hball t ht
  have h1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨half_mem_Ioc.2, le_rfl⟩
  have h2 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, half_mem_Ioc.2⟩
  have hb := hoff (mem_image_of_mem γ h2)
  refine ⟨γ (1 / 2), ⟨⟨_, ?_, rfl⟩, fun h => hb (Or.inl h)⟩, fun h => hb (Or.inr h),
    (isPreconnected_Icc.image γ hγc).subset_connectedComponentIn ⟨1, h1, hγ1⟩ hoff
      (mem_image_of_mem γ h2)⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg one_half_pos.le]
  exact mul_lt_of_lt_one_right one_half_pos (mem_ball_zero_iff.1 hz)

/-- **The shrunk diagram stays provincially admissible.** -/
theorem isProvinciallyAdmissible_shrunk (hH : H.IsProvinciallyAdmissible) :
    (shrunk H).IsProvinciallyAdmissible := by
  rintro n ⟨hreg, hbase, hcorner⟩ hend hpos
  have hnear : ∀ a ∈ H.endChart.source \ H.alphaSet, n a = 0 := fun a ha => by
    obtain ⟨b, hb, -, hba⟩ := exists_mem_endDisc H ha
    have haoff : a ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_nonempty_iff.1 ⟨b, hba⟩
    rw [← hreg a ⟨mem_univ _, haoff⟩ b (compl_eq_univ_sdiff (H.alphaSet ∪ H.betaSet) ▸ hba)]
    exact hend b ⟨(H.shrunkChart_source half_mem_Ioc).symm.subset hb.1, hb.2⟩
  exact hH n ⟨hreg, fun a ha => hnear a (DomainFiniteness.baseRay_subset H ha), hcorner⟩
    hnear hpos

variable {H} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y] {P : Type*}
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} {ι : P → Y} {U : Set P}
  {e : H.Surface → P}

omit [T2Space Y] in
/-- **The shrunk diagram is placed where the diagram is.** -/
theorem IsPlaced.shrunk (h : IsPlaced H o φ ι U e) :
    IsPlaced (BorderedSides.shrunk H) o φ ι U e := by
  refine ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq, h.oriented, h.beta_null,
    h.alpha_null, ?_⟩
  obtain ⟨τ, hτ0, hτ1, hτr, harc⟩ := h.arcs
  refine ⟨τ, hτ0, hτ1, hτr, fun q s hs => harc q s ⟨hs.1, ?_⟩⟩
  filter_upwards [hs.2] with u hu
  obtain ⟨r, hr, hru⟩ := hu
  refine ⟨1 / 2 * r, ⟨mul_pos one_half_pos hr.1, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_left hr.1.le half_mem_Ioc.2).trans_lt hr.2
  · refine hru.trans ((H.shrunkChart_symm_apply half_mem_Ioc.1.ne' _).trans ?_)
    simp only [Complex.ofReal_mul, mul_assoc]
    rfl

end FloerTheory.BorderedSides

end
