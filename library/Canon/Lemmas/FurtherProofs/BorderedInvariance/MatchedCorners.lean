/-
The corners of domains of identified bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedCurves

/-!
# Corners under matches

An identification that is smooth off the punctures keeps the orientation, so it carries the positive
charts at the crossings, made smaller, to positive charts.  A function on the regions therefore has
the same corners at corresponding crossings.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.exists_isStraightening`: positive charts.
* `FurtherProofs.BorderedInvariance.EndMatch.hasCornerJumps`: corners.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer

noncomputable section

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : EndMatch H H')

/-- The domain of an identification in two charts. -/
def chartDomain (p : H.Surface) (q : H'.Surface) : Set ℂ :=
  (chartAt ℂ p).target ∩
    (chartAt ℂ p).symm ⁻¹' {x | x ≠ H.puncture ∧ e.map x ∈ (chartAt ℂ q).source}

/-- An identification is smooth in the charts. -/
theorem contDiffOn_charts (p : H.Surface) (q : H'.Surface) :
    ContDiffOn ℝ ∞ (chartAt ℂ q ∘ e.map ∘ (chartAt ℂ p).symm) (e.chartDomain p q) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiffOn_chart.comp
    (e.contMDiffOn.comp (contMDiffOn_chart_symm.mono inter_subset_left) fun _ hz => hz.2.1)
      fun _ hz => hz.2.2)

/-- **Positive charts are carried**, up to their size. -/
theorem exists_isStraightening {p : H.Surface} (hp : p ≠ H.puncture)
    {Ψ : OpenPartialHomeomorph H.Surface ℂ} (hΨ : IsStraightening 1 p Ψ) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ Ψ' : OpenPartialHomeomorph H'.Surface ℂ,
      IsStraightening 1 (e.map p) Ψ' ∧ ∀ z, Ψ'.symm z = e.map (Ψ.symm (δ * z)) := by
  set φ := chartAt ℂ p
  set ψ := chartAt ℂ (e.map p)
  have h0 : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ mem_ball_self one_pos
  have hp0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hV : ∀ᶠ x in 𝓝 p, x ≠ H.puncture ∧ e.map x ∈ ψ.source :=
    Eventually.and (isOpen_compl_singleton.mem_nhds hp)
      (e.map.continuous.continuousAt.preimage_mem_nhds
        (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    ((Ψ.continuousAt_symm h0).preimage_mem_nhds (hp0.symm ▸ hV))
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hball : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ ball (0 : ℂ) ε ∩ ball 0 1 := fun z hz => by
    have h1 : ‖(δ : ℂ) * z‖ < δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
    exact ⟨mem_ball_zero_iff.2 (h1.trans_le (min_le_left _ _)),
      mem_ball_zero_iff.2 (h1.trans_le (min_le_right _ _))⟩
  set Ψ' : OpenPartialHomeomorph H'.Surface ℂ :=
    ((((Homeomorph.mulLeft₀ (δ : ℂ) hδC).toOpenPartialHomeomorph.trans Ψ.symm).trans
      e.map.toOpenPartialHomeomorph).restrOpen (ball 0 1) isOpen_ball).symm with hΨ'
  have hs : ∀ z, Ψ'.symm z = e.map (Ψ.symm (δ * z)) := fun z => rfl
  have ht : Ψ'.target = ball 0 1 := by
    ext z
    simpa [hΨ', hΨ.target_eq] using fun hz => by simpa using (hball z (by simpa using hz)).2
  have h0' : (0 : ℂ) ∈ Ψ'.target := ht ▸ mem_ball_self one_pos
  have hzero : Ψ'.symm 0 = e.map p := by rw [hs, mul_zero, hp0]
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm (δ * z) ∈ Ψ.source ∧ Ψ.symm (δ * z) ≠ H.puncture ∧
      e.map (Ψ.symm (δ * z)) ∈ ψ.source := fun z hz =>
    ⟨Ψ.map_target (hΨ.target_eq ▸ (hball z hz).2), hsub (hball z hz).1⟩
  have hsrc : ∀ y ∈ Ψ'.source, ∃ z ∈ ball (0 : ℂ) 1, Ψ'.symm z = y := fun y hy =>
    ⟨Ψ' y, ht ▸ Ψ'.map_source hy, Ψ'.left_inv hy⟩
  have hφ : ∀ z ∈ ball (0 : ℂ) 1, φ.symm (φ (Ψ.symm (δ * z))) = Ψ.symm (δ * z) := fun z hz =>
    φ.left_inv (hΨ.source_subset (hmem z hz).1)
  -- the map in the charts
  set D := e.chartDomain p (e.map p)
  have hD : ∀ z ∈ ball (0 : ℂ) 1, φ (Ψ.symm (δ * z)) ∈ D := fun z hz =>
    ⟨φ.map_source (hΨ.source_subset (hmem z hz).1), by
      rw [mem_preimage, hφ z hz]
      exact (hmem z hz).2⟩
  set G := ψ ∘ e.map ∘ φ.symm
  have hG : ContDiffOn ℝ ∞ G D := e.contDiffOn_charts p (e.map p)
  have hDo : IsOpen D := φ.isOpen_inter_preimage_symm
    (isOpen_compl_singleton.inter (ψ.open_source.preimage e.map.continuous))
  have hGdet : ∀ z ∈ D, 0 < (fderiv ℝ G z).det := fun z hz => by
    have h1 := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p) hz.1
    have h2 := (e.contMDiffAt hz.2.1).mdifferentiableAt (by simp)
    have h3 := det_mfderiv_comp (g := ψ) (f := e.map ∘ φ.symm) (x := z)
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hz.2.2) (h2.comp z h1)
    rw [det_mfderiv_comp h2 h1, mfderiv_eq_fderiv] at h3
    exact h3 ▸ mul_pos (det_mfderiv_chartAt_pos hz.2.2)
      (mul_pos (e.positive _ hz.2.1) (det_mfderiv_chartAt_symm_pos hz.1))
  have hF : EqOn (ψ ∘ Ψ'.symm) (G ∘ (φ ∘ Ψ.symm) ∘ fun z => δ * z) (ball 0 1) := fun z hz => by
    simp only [Function.comp_apply, G, hs, hφ z hz]
  refine ⟨δ, ⟨hδ, min_le_right _ _⟩, Ψ', ⟨ht, ?_, ?_, fun y hy => ?_, ?_, ?_, fun w hw => ?_⟩, hs⟩
  · exact hzero ▸ Ψ'.map_target h0'
  · exact hzero ▸ Ψ'.right_inv h0'
  · obtain ⟨z, hz, rfl⟩ := hsrc y hy
    exact (hmem z hz).2.2
  · exact ((hG.of_le (by simp)).comp (hΨ.contDiffOn.comp (contDiffOn_const.mul contDiffOn_id)
      fun z hz => (hball z hz).2) hD).congr hF
  · have hl : ∀ z ∈ ball (0 : ℂ) 1, ψ.symm (ψ (Ψ'.symm z)) = e.map (Ψ.symm (δ * z)) := fun z hz =>
      ψ.left_inv (hmem z hz).2.2
    have hval : ∀ z ∈ ball (0 : ℂ) 1,
        (φ ∘ e.symm.map ∘ ψ.symm) (ψ (Ψ'.symm z)) = φ (Ψ.symm (δ * z)) := fun z hz => by
      simp only [Function.comp_apply, hl z hz]
      exact congrArg φ (e.map.symm_apply_apply _)
    refine (contDiffOn_const (c := (δ : ℂ)⁻¹) |>.mul (hΨ.contDiffOn_symm.comp
      (((e.symm.contDiffOn_charts (e.map p) p).of_le (by simp)).mono ?_) ?_)).congr ?_ <;>
        rintro _ ⟨y, hy, rfl⟩ <;> obtain ⟨z, hz, rfl⟩ := hsrc y hy
    · refine ⟨ψ.map_source (hmem z hz).2.2, ?_⟩
      rw [mem_preimage, hl z hz]
      refine ⟨mt e.map_eq_puncture_iff.1 (hmem z hz).2.1, ?_⟩
      rw [show e.symm.map (e.map _) = _ from e.map.symm_apply_apply _]
      exact hΨ.source_subset (hmem z hz).1
    · rw [hval z hz]
      exact mem_image_of_mem φ (hmem z hz).1
    · show Ψ' (ψ.symm (ψ (Ψ'.symm z))) =
        (δ : ℂ)⁻¹ * Ψ (φ.symm ((φ ∘ e.symm.map ∘ ψ.symm) (ψ (Ψ'.symm z))))
      rw [hval z hz, hφ z hz, hl z hz, ← hs, Ψ'.right_inv (ht ▸ hz),
        Ψ.right_inv (hΨ.target_eq ▸ (hball z hz).2), inv_mul_cancel_left₀ hδC]
  · have h1 : DifferentiableAt ℝ G (φ (Ψ.symm (δ * w))) :=
      (hG.contDiffAt (hDo.mem_nhds (hD w hw))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (φ ∘ Ψ.symm) (δ * w) :=
      (hΨ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hball w hw).2)).differentiableAt one_ne_zero
    have h3 : HasFDerivAt (fun z : ℂ => (δ : ℂ) * z) (δ • ContinuousLinearMap.id ℝ ℂ) w :=
      (δ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [Complex.real_smul])
    rw [(hF.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).fderiv_eq,
      (h1.hasFDerivAt.comp w (h2.hasFDerivAt.comp w h3)).fderiv, det_comp_clm, det_comp_clm]
    refine mul_pos (hGdet _ (hD w hw)) (mul_pos (hΨ.det_pos _ (hball w hw).2) ?_)
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
    positivity

/-- **Corners are carried.** -/
theorem hasCornerJumps {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) {x y : H.Generator}
    (h : IndexAdditivity.HasCornerJumps n x y) :
    IndexAdditivity.HasCornerJumps (fun b => n (e.map.symm b)) (e.generatorEquiv x)
      (e.generatorEquiv y) := by
  intro q hq
  obtain ⟨p, rfl⟩ := e.map.surjective q
  rw [mem_inter_iff, e.map_mem_alphaSet_iff, e.map_mem_betaSet_iff] at hq
  obtain ⟨Ψ, hΨ, hax, halt⟩ := h p hq
  have hp : p ≠ H.puncture := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq.2
    exact disjoint_left.1 (H.circle_spec.1 j).2 (h ▸ hj) H.endChart_spec.1
  obtain ⟨δ, hδ, Ψ', hΨ', hs⟩ := e.exists_isStraightening hp hΨ
  have hb : ∀ z ∈ ball (0 : ℂ) 1, (δ : ℂ) * z ∈ Ψ.target := fun z hz => by
    rw [hΨ.target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
    exact mul_lt_one_of_nonneg_of_lt_one_right hδ.2 (norm_nonneg z) (mem_ball_zero_iff.1 hz)
  refine ⟨Ψ', hΨ', fun y hy => ?_, ?_⟩
  · have hz := Ψ'.map_source hy
    rw [hΨ'.target_eq] at hz
    have hx := hax _ (Ψ.map_target (hb _ hz))
    rw [Ψ.right_inv (hb _ hz), Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_eq_zero,
      mul_eq_zero, or_iff_right hδ.1.ne', or_iff_right hδ.1.ne'] at hx
    rw [← Ψ'.left_inv hy, hs, e.map_mem_alphaSet_iff, e.map_mem_betaSet_iff, ← hs, Ψ'.left_inv hy]
    exact hx
  · have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hval : ∀ j, n (e.map.symm (quadrantPoint (CornerChart.onUniv Ψ') j)) =
        n (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => by
      rw [← CornerChart.apply_eq_quadrantPoint hn hc
        (Manifold3.smul_mem_sector (CornerChart.middle_mem_sector j) hδ.1 hδ.2)]
      exact congrArg n ((Homeomorph.symm_apply_eq _).2 (hs _))
    simp only [CornerChart.alternatingSum, hval] at halt ⊢
    rw [halt, generatorEquiv_coe, generatorEquiv_coe, indicator_image e.map.injective,
      indicator_image e.map.injective]
    rfl

end FurtherProofs.BorderedInvariance.EndMatch

end
