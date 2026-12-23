/-
A piece of a surface over a half disc at the edge of the strip that is one sheet.
-/
import Canon.Lemmas.RiemannSurface.StripChart.Basic
import Canon.Lemmas.RiemannSurface.UnbranchedSheets

/-!
# Sheets over half discs

Let a surface be mapped to the strip, and let a piece of it over a half disc at the left edge have
in its closure at most one point over each point of the edge.  Then the map is injective on the
piece: two points over one point could be followed to the edge along a horizontal line without
branch points.  So the piece with its edge is the domain of a chart with values in the half disc.

## Main results

* `StripCover.IsStripMap.exists_chart_of_subsingleton_edge`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric DiscBranchedCover BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace StripCover

/-- A small disc about a point of the left edge does not reach the right one. -/
theorem re_lt_one_of_mem_ball {t s : ℝ} (hs : s ≤ 1) {w : ℂ} (hw : w ∈ ball (t * Complex.I) s) :
    w.re < 1 := by
  have h := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hw)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at h
  exact ((le_abs_self _).trans_lt h).trans_le hs

namespace IsStripMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {P Q : Set X}

/-- **One sheet.**  A component over a half disc at the left edge with at most one point in its
closure over each point of the edge is, with its edge, the domain of a chart. -/
theorem exists_chart_of_subsingleton_edge (hv : IsStripMap v P Q) {t s : ℝ} (hs : s ≤ 1) {p₀ : X}
    (hp₀ : p₀ ∈ (𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s)
    (hone : ∀ y : ℝ, {q | q ∈ closure (connectedComponentIn
      ((𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s) p₀) ∧ q ∉ P ∪ Q ∧
        v q = y * Complex.I}.Subsingleton) :
    ∃ c : StripChart v, c.region = ball (t * Complex.I) s ∧ EqOn c.toFun v c.source ∧
      connectedComponentIn ((𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s) p₀ ⊆ c.source ∧
      ∀ q ∈ c.source, q ∉ P ∪ Q ∧ q ∈ closure (connectedComponentIn
        ((𝓡∂ 2).interior X ∩ v ⁻¹' ball (t * Complex.I) s) p₀) := by
  set D := ball (t * Complex.I) s
  set Ω := (𝓡∂ 2).interior X ∩ v ⁻¹' D
  set C := connectedComponentIn Ω p₀
  have hCΩ : C ⊆ Ω := connectedComponentIn_subset _ _
  have hPo : IsOpen (P ∪ Q)ᶜ := hv.finite.isClosed.isOpen_compl
  have hint : ∀ q ∉ P ∪ Q, (v q).re ∈ Ioo (0 : ℝ) 1 → q ∈ (𝓡∂ 2).interior X := fun q hq h => by
    rw [← (𝓡∂ 2).compl_boundary]
    exact fun hb => (hv.mem_boundary_iff_re hq).1 hb h
  have hnb : ∀ q ∈ (𝓡∂ 2).interior X, q ∉ (𝓡∂ 2).boundary X := fun q hq hb =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hq, hb⟩
  have hnotP : ∀ q ∈ (𝓡∂ 2).interior X, q ∉ P ∪ Q := fun q hq hP =>
    hnb q hq (hv.subset_boundary hP)
  have hcomp : ∀ {W : Set X} {r : X}, IsPreconnected W → W ⊆ Ω → r ∈ W → r ∈ C → W ⊆ C :=
    fun hW hWΩ hrW hrC => by
    rw [show C = connectedComponentIn Ω _ from connectedComponentIn_eq hrC]
    exact hW.subset_connectedComponentIn hrW hWΩ
  -- near a point of the closure the surface belongs to the piece
  have hloc : ∀ q ∈ closure C, q ∉ P ∪ Q → v q ∈ D → ∃ U, IsOpen U ∧ q ∈ U ∧
      U ⊆ (P ∪ Q)ᶜ ∩ v ⁻¹' D ∧ U ∩ (𝓡∂ 2).interior X ⊆ C ∧ U ⊆ closure C := by
    intro q hq hqP hqD
    obtain ⟨U, hUN, hUo, hqU, -, e, -, -, A, hA, -, hAc, -, hAU, hcl⟩ := exists_halfDisc
      (inter_mem (hPo.mem_nhds hqP)
        ((hv.continuousOn.continuousAt (hPo.mem_nhds hqP)).preimage_mem_nhds
          (isOpen_ball.mem_nhds hqD)))
    obtain ⟨r, hrU, hrC⟩ := mem_closure_iff.1 hq U hUo hqU
    have hUC : U ∩ (𝓡∂ 2).interior X ⊆ C := by
      refine hcomp ?_ (fun x hx => ⟨hx.2, (hUN hx.1).2⟩) ⟨hrU, (hCΩ hrC).1⟩ hrC
      rw [← hAU]
      exact hAc.isPreconnected.image _ fun z hz =>
        (continuousAt_insideParam (hA hz).2).continuousWithinAt
    exact ⟨U, hUo, hqU, hUN, hUC, hcl.trans (closure_mono (hAU ▸ hUC))⟩
  set U₀ := {q | q ∈ closure C ∧ q ∉ P ∪ Q ∧ v q ∈ D}
  have hUo : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨U, hUo, hqU, hUN, -, hUC⟩ := hloc q hq.1 hq.2.1 hq.2.2
    exact mem_of_superset (hUo.mem_nhds hqU) fun r hr => ⟨hUC hr, (hUN hr).1, (hUN hr).2⟩
  have hre : ∀ w ∈ D, w.re < 1 := fun w hw => re_lt_one_of_mem_ball hs hw
  have hin : ∀ q ∈ U₀, 0 < (v q).re → q ∈ C := fun q hq h => by
    obtain ⟨U, -, hqU, -, hUC, -⟩ := hloc q hq.1 hq.2.1 hq.2.2
    exact hUC ⟨hqU, hint q hq.2.1 ⟨h, hre _ hq.2.2⟩⟩
  have hCU : C ⊆ U₀ := fun q hq => ⟨subset_closure hq, hnotP q (hCΩ hq).1, (hCΩ hq).2⟩
  have hCo : IsOpen C := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨U, hUo, hqU, -, hUC, -⟩ := hloc q (subset_closure hq) (hnotP q (hCΩ hq).1) (hCΩ hq).2
    exact mem_of_superset ((hUo.inter BorderedRiemannSurface.isOpen_interior).mem_nhds
      ⟨hqU, (hCΩ hq).1⟩) hUC
  have hdisc : ∀ w ∈ closedStrip, ContinuousAt toDisc w := fun w hw =>
    ContinuousAt.div (by fun_prop) (by fun_prop) (exp_add_I_ne_zero hw)
  have hinj : InjOn v U₀ := by
    intro p hp q hq hpq
    by_contra hne
    by_cases h0 : (v p).re ≤ 0
    · have h1 : v p = (v p).im * Complex.I :=
        Complex.ext (by simpa using le_antisymm h0 (hv.strip p hp.2.1).1) (by simp)
      exact hne (hone (v p).im ⟨hp.1, hp.2.1, h1⟩ ⟨hq.1, hq.2.1, hpq ▸ h1⟩)
    rw [not_le] at h0
    have hpC := hin p hp h0
    have hqC := hin q hq (hpq ▸ h0)
    obtain ⟨N, N', hN, hN', hpN, hqN', hd⟩ := t2_separation hne
    -- two nearby points over one point at a height without branch points
    have hf := hv.isDiscMap
    have hnc := hv.isNowhereConstant
    have hbad := (hf.finite_not_isSimplePoint hnc).image fun q => (v q).im
    have hev : ∀ᶠ w in 𝓝 (v p), w ∈ D ∧ w ∈ openStrip ∧ (∃ p' ∈ N ∩ C, v p' = w) ∧
        ∃ q' ∈ N' ∩ C, v q' = w := by
      filter_upwards [isOpen_ball.mem_nhds hp.2.2,
        isOpen_openStrip.mem_nhds (hv.re_mem_Ioo (hnb p (hCΩ hpC).1)),
        hv.eventually_mem_image hp.2.1 ((hN.inter hCo).mem_nhds ⟨hpN, hpC⟩),
        hpq ▸ hv.eventually_mem_image hq.2.1 ((hN'.inter hCo).mem_nhds ⟨hqN', hqC⟩)]
        with w h1 h2 h3 h4
      obtain ⟨p', hp', -, hvp'⟩ := h3 (openStrip_subset_closedStrip h2)
      obtain ⟨q', hq', -, hvq'⟩ := h4 (openStrip_subset_closedStrip h2)
      exact ⟨h1, h2, ⟨p', hp', hvp'⟩, q', hq', hvq'⟩
    obtain ⟨w, ⟨hwD, hwS, ⟨p', hp', hvp'⟩, q', hq', hvq'⟩, hwb⟩ : ∃ w : ℂ, (w ∈ D ∧ w ∈ openStrip ∧
        (∃ p' ∈ N ∩ C, v p' = w) ∧ ∃ q' ∈ N' ∩ C, v q' = w) ∧
          w.im ∉ (fun q => (v q).im) '' {q | ¬IsSimplePoint (completion v P Q) q} := by
      have hline : Tendsto (fun ε : ℝ => v p + ε * Complex.I) (𝓝 0) (𝓝 (v p)) := by
        have : Continuous fun ε : ℝ => v p + ε * Complex.I := by fun_prop
        simpa using this.tendsto 0
      obtain ⟨ε, hε, hεb⟩ := (infinite_of_mem_nhds (0 : ℝ) (hline.eventually hev)
        ).exists_notMem_finite (hbad.preimage (f := fun ε : ℝ => (v p).im + ε)
          (add_right_injective _).injOn)
      exact ⟨_, hε, by simpa using hεb⟩
    -- the horizontal segment to the edge
    have hconv : ∀ {I : Set ℝ}, Convex ℝ I → Convex ℝ (I ×ℂ {w.im}) := fun hI =>
      (hI.linear_preimage Complex.reLm).inter ((convex_singleton w.im).linear_preimage Complex.imLm)
    set L := Icc 0 w.re ×ℂ {w.im}
    have hL : ∀ z ∈ L, z ∈ closedStrip ∧ z ∈ D := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      refine ⟨⟨h1, h2.trans hwS.2.le⟩, mem_ball.2 (lt_of_le_of_lt ?_ (mem_ball.1 hwD))⟩
      rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, show z.im = w.im from h3]
      refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
      simpa using pow_le_pow_left₀ h1 h2 2
    have hwL : w ∈ L := ⟨⟨hwS.1.le, le_rfl⟩, rfl⟩
    obtain ⟨d, hd'⟩ := hf.exists_degree hnc
    obtain ⟨S, hSc, hSv, hSi, hSall⟩ := hf.exists_sections hnc (fun w hw => (hd' w hw).1)
      (hconv (convex_Icc _ _)) ⟨w, hwL⟩ (g := toDisc)
      (fun z hz => (hdisc z (hL z hz).1).continuousWithinAt)
      (fun z hz => norm_toDisc_le (hL z hz).1) fun z hz =>
        (hd' _ (norm_toDisc_le (hL z hz).1)).2 fun r hr => by
          by_contra hrs
          exact hwb ⟨r, hrs, (congrArg Complex.im
            ((hv.completion_fibre (hL z hz).1).subset hr).2).trans hz.2⟩
    have hlift : ∀ i, ∀ z ∈ L, S i z ∉ P ∪ Q ∧ v (S i z) = z := fun i z hz =>
      (hv.completion_fibre (hL z hz).1).subset (hSv i z hz)
    have he : (w.im * Complex.I : ℂ) ∈ L := ⟨by simpa using hwS.1.le, by simp⟩
    have hfollow : ∀ i, S i w ∈ C → S i (w.im * Complex.I) ∈ closure C := fun i hi => by
      have hsub : Ioc 0 w.re ×ℂ {w.im} ⊆ L := fun z hz => ⟨Ioc_subset_Icc_self hz.1, hz.2⟩
      have himg : S i '' (Ioc 0 w.re ×ℂ {w.im}) ⊆ C := by
        refine hcomp ((hconv (convex_Ioc _ _)).isPreconnected.image _ ((hSc i).mono hsub)) ?_
          ⟨w, ⟨⟨hwS.1, le_rfl⟩, rfl⟩, rfl⟩ hi
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := hlift i z (hsub hz)
        exact ⟨hint _ h1 (by rw [h2]; exact ⟨hz.1.1, hz.1.2.trans_lt hwS.2⟩),
          by rw [mem_preimage, h2]; exact (hL z (hsub hz)).2⟩
      refine closure_mono himg (((hSc i _ he).mono hsub).mem_closure_image ?_)
      rw [Complex.closure_reProdIm, closure_Ioc hwS.1.ne, closure_singleton]
      exact he
    obtain ⟨i, hi⟩ := hSall w hwL p' (by rw [completion_of_notMem (hnotP _ (hCΩ hp'.2).1), hvp'])
    obtain ⟨j, hj⟩ := hSall w hwL q' (by rw [completion_of_notMem (hnotP _ (hCΩ hq'.2).1), hvq'])
    have hij : i = j := hSi _ he (hone w.im ⟨hfollow i (hi ▸ hp'.2), hlift i _ he⟩
      ⟨hfollow j (hj ▸ hq'.2), hlift j _ he⟩)
    exact disjoint_left.1 hd (hi ▸ hp'.1) (hij ▸ hj ▸ hq'.1)
  have hcl : ∀ w ∈ closure (v '' C), w ∈ D → w ∈ closedStrip → w ∈ v '' U₀ := fun w hw hwD hwS => by
    have hsub : toDisc '' (v '' C) ⊆ completion v P Q '' closure C := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, subset_closure hq, completion_of_notMem (hnotP q (hCΩ hq).1)⟩
    obtain ⟨q, hq, hqw⟩ := ((isClosed_closure.isCompact.image hv.continuous_completion).isClosed
      ).closure_subset_iff.2 hsub ((hdisc w hwS).continuousWithinAt.mem_closure_image hw)
    obtain ⟨hqP, rfl⟩ := (hv.completion_fibre hwS).subset hqw
    exact ⟨q, ⟨hq, hqP, hwD⟩, rfl⟩
  have himg : v '' U₀ = D ∩ closedStrip := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨hq.2.2, hv.strip q hq.2.1⟩
    have hVo : IsOpen (v '' C) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨q, hq, rfl⟩
      filter_upwards [hv.eventually_mem_image (hnotP q (hCΩ hq).1) (hCo.mem_nhds hq),
        isOpen_openStrip.mem_nhds (hv.re_mem_Ioo (hnb q (hCΩ hq).1))] with w hw hwS
      obtain ⟨p, hp, -, hpw⟩ := hw (openStrip_subset_closedStrip hwS)
      exact ⟨p, hp, hpw⟩
    have hsub : D ∩ {w | 0 < w.re} ⊆ v '' C := by
      refine ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).isPreconnected
        |>.subset_of_closure_inter_subset hVo ?_ ?_
      · exact ⟨v p₀, ⟨hp₀.2, (hv.re_mem_Ioo (hnb p₀ hp₀.1)).1⟩,
          mem_image_of_mem _ (mem_connectedComponentIn hp₀)⟩
      · rintro w ⟨hwc, hwD, hw0⟩
        obtain ⟨q, hq, rfl⟩ := hcl w hwc hwD ⟨le_of_lt hw0, (hre w hwD).le⟩
        exact ⟨q, hin q hq hw0, rfl⟩
    refine hcl w (closure_mono hsub (isOpen_ball.inter_closure ⟨hw.1, ?_⟩)) hw.1 hw.2
    rw [Complex.closure_setOfPred_lt_re]
    exact hw.2.1
  obtain ⟨c, hc, hcr, hcv⟩ := hv.exists_chart ⟨p₀, hCU (mem_connectedComponentIn hp₀)⟩ hUo
    (disjoint_left.2 fun q hq => hq.2.1) hinj isOpen_ball himg
  exact ⟨c, hcr, hc ▸ hcv, hc ▸ hCU, hc ▸ fun q hq => ⟨hq.2.1, hq.1⟩⟩

end IsStripMap

end StripCover
