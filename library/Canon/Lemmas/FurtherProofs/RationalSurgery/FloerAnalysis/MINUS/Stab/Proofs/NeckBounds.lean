/-
The bounds on the discs of a long neck hold on admissible diagrams.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckBounds
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.ModelBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsArea
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsLift

/-!
# The bounds on long necks

On an admissible diagram two ends and the multiplicities at the basepoints bound all
multiplicities of the classes with discs, hence the area.  The sum
in the torus has `∂`-bar of square integral at most `t` times a constant times the area, hence a
small lift, and the bumps of the logarithm on the two bands have Dirichlet integrals of the order
of `1 / log (1 / t)`, hence the few small squares.

## Main results

* `FloerAnalysis.Stab.StabSetup.hasNeckBounds`: the bounds.
-/

open MeasureTheory Set Metric Filter Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **The bounds of long necks** hold on admissible diagrams. -/
theorem StabSetup.hasNeckBounds (S : StabSetup D A J)
    (hadm : D.IsAdmissible) : S.HasNeckBounds := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨C, hC, hbump⟩ := exists_neck_bump (X := D.Surface)
  intro B K χ O _ _ _ x y k
  obtain ⟨M, hmult⟩ := exists_nonneg_multiplicity_bound hadm x y fun i => (k i : ℤ)
  refine ⟨M, fun δ hδ ε hε => ?_⟩
  set r : ℝ := min δ 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set N : ℝ := 4 * (2 * k S.index : ℕ) + 5 with hN
  set δ' : ℝ := r / N with hδ'
  have hN0 : 0 < N := by positivity
  have hδ'0 : 0 < δ' := div_pos hr0 hN0
  have hcos : 0 < 1 - Real.cos (1 / 4) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three] :
      (1 / 4 : ℝ) ≤ Real.pi) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  set bound : ℝ := min ε (min (r * (1 - Real.cos (1 / 4)) ^ 4 / 256) 1) with hbound
  have hbound0 : 0 < bound := by positivity
  have hsmallE : ∀ᶠ t : ℝ in 𝓝[>] 0, (K : ℝ) * t * (K * M) < bound := by
    have : Tendsto (fun t : ℝ => (K : ℝ) * t * (K * M)) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => (K : ℝ) * t * (K * M) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const hbound0
  have hsmallI : ∀ᶠ t : ℝ in 𝓝[>] 0,
      16 * ((D.d + 1 : ℕ) * k S.index * (C / -Real.log t)) < δ' := by
    have hlog : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have := (((tendsto_const_nhds (x := C)).div_atTop hlog).const_mul
      ((D.d + 1 : ℕ) * k S.index : ℝ)).const_mul 16
    rw [mul_zero, mul_zero] at this
    exact this.eventually_lt_const hδ'0
  filter_upwards [hsmallE, hsmallI] with t hEt hIt c hc hdis β A' J' Θ hM φ μ _ _ hk u hu
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A'.exists_isNearlySymmetric
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).1)
    (fun i => ((modelDiagram D c hc hdis).isClosed_circles i).2) A'.meetsEveryRegion hV hBV
    hM.isPath.2.1 hu
  obtain ⟨hMb', hMk'⟩ := hmult c hc hdis φ g hg hg0 fun i =>
    ((hg _ ((modelDiagram D c hc hdis).w_notMem i) _).1 (hk i)).symm
  have hMb : ∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper), ∀ n, IsClassMultiplicity
        (range ∘ (modelDiagram D c hc hdis).lower) (range ∘ (modelDiagram D c hc hdis).upper)
        q φ n → n ≤ (M : ℤ) := fun q hq n hn => (hg q hq n).1 hn ▸ hMb' q hq
  have hMk : ∀ p ∈ (oldMap c).source,
      p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) →
      IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c p) φ (k S.index) := fun p hp hpw => by
    refine (hg _ ?_ _).2 (hMk' S.index p hp hpw).symm
    by_cases hc' : p ∈ (c.coord 0).source
    · exact neckSet_subset_offCurves (hc := hc) (hdis := hdis) (oldMap_mem_neckSet hp hc')
    · exact (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis)
        (mem_oldPiece_source c hc hc')).2 (connectedComponentIn_subset _ _ hpw)
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have harea := lintegral_areaDensity_strip_le (D := modelDiagram D c hc hdis) (A := A')
    hM.isPath hM.area_le hu hMb
  refine ⟨harea, ?_⟩
  have h20 : ∀ m : ℕ, m ≤ 18 → 4 * t ^ 20 ≤ t ^ m := fun m hm => by
    refine le_trans ?_ (pow_le_pow_of_le_one ht.le ht1.le hm)
    have h2 : 4 * t ^ 2 ≤ 1 := by nlinarith [hM.lt_half]
    nlinarith [pow_pos ht 18, mul_le_mul_of_nonneg_left h2 (pow_pos ht 18).le]
  have hE0 : 0 ≤ (K : ℝ) * t * (K * M) := by positivity
  have hEval : ENNReal.ofReal ((K : ℝ) * t) * ((K : ℝ≥0∞) * M) =
      ENNReal.ofReal ((K : ℝ) * t * (K * M)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast M,
      ← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨F, E, hFc, hEf, hEO, -, hFs, hF, hF0, hF1, hFb, hdir, hdb⟩ :=
    exists_neck_lift hM.shrunk hM.cutoff (h20 5 (by norm_num)) S.disjoint A' hM.isPath
      (C := (K : ℝ) * t) (by positivity) hM.sum_dbar hu
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top M)) harea
  rw [hEval] at hdir hdb
  refine ⟨⟨F, E, hFc, hEf, hEO, hFs, hF, hF0, hF1, hFb,
    hdir.trans (ENNReal.ofReal_le_ofReal (hEt.le.trans (min_le_left _ _)))⟩, ?_⟩
  have hEle := hEt.trans_le (min_le_right _ _)
  refine hM.exists_squares hu hMk (I := C / -Real.log t) (E := (K : ℝ) * t * (K * M))
    (r := r) (δ' := δ') (div_nonneg hC (neg_nonneg.2 (Real.log_nonpos ht.le ht1.le)))
    (fun n hn => hbump c S.coord _ hM.shrunk t ht ht1 n (by omega) ?_) hr0 ?_ hδ'0 ?_ ?_ hIt
    hFc hEf hEO hFs hF hF0 hF1 hFb hE0 hdir hdb ?_ (hEle.trans_le (min_le_right _ _))
  · linarith [h20 (n + 1) (by omega), pow_pos ht 20]
  · linarith [min_le_right δ (1 : ℝ)]
  · rw [← hN, hδ', mul_div_cancel₀ _ hN0.ne']
  · linarith [min_le_left δ (1 : ℝ)]
  · linarith [hEle.trans_le (min_le_left _ _)]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
