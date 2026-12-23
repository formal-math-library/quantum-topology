import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Smooth fields with compact support are dense

The measure of the strip without punctures is infinite near a puncture, but finite on the compact
subsets of the open strip.  So the smooth fields with compact support inside the strip are dense in
`L^p` of this measure.

## Main results

* `Published2.Links.HolomorphicPolygon.dense_contDiff_tsupport_subset`
* `Published2.Links.HolomorphicPolygon.dense_testFields`
-/

open FloerAnalysis HeegaardFloer MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace Published2.Links.HolomorphicPolygon

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
  {U : Set E} {p : ℝ≥0∞} {f : E → F}

/-- A function in `L^p`, cut off outside a compact subset of `U`, is near a smooth function with
compact support in `U`, when the measure is finite on the compact subsets of `U`. -/
theorem exists_contDiff_eLpNorm_indicator_sub_le (hU : IsOpen U)
    (hμ : ∀ K ⊆ U, IsCompact K → μ K < ⊤) (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (hf : MemLp f p μ)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      eLpNorm (K.indicator f - g) p μ ≤ ENNReal.ofReal ε := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
    hK.isClosed hKK'
  have : IsFiniteMeasure (μ.restrict K') :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ K' hK'U hK'⟩
  obtain ⟨g, -, hgs, hg⟩ := MemLp.exist_eLpNorm_sub_le hp hp1
    ((hf.indicator hK.measurableSet).restrict K') hε
  have hsupp : tsupport (fun x => χ x • g x) ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'.isClosed
    by_contra h
    exact hx (by simp [hχ0 x h])
  refine ⟨fun x => χ x • g x, hK'.of_isClosed_subset (isClosed_tsupport _) hsupp,
    (contMDiff_iff_contDiff.1 χ.contMDiff).smul hgs, hsupp.trans hK'U, le_trans ?_ hg⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK'.measurableSet]
  refine eLpNorm_mono fun x => ?_
  by_cases hx : x ∈ K'
  · rw [indicator_of_mem hx, Pi.sub_apply, Pi.sub_apply]
    by_cases hxK : x ∈ K
    · simp [hχ1.self_of_nhdsSet x hxK]
    · rw [indicator_of_notMem hxK, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul,
        Real.norm_of_nonneg (hχ x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ x).2
  · have : x ∉ K := fun h => hx (interior_subset (hKK' h))
    simp [hx, this, hχ0 x hx]

/-- **Smooth functions with compact support are dense.**  Let `μ` be a measure on the open set `U`
which is finite on the compact subsets of `U`.  The smooth functions with compact support in `U`
are dense in `L^p` for finite `p`. -/
theorem dense_contDiff_tsupport_subset [Fact (1 ≤ p)] (hU : IsOpen U) (hμU : ∀ᵐ x ∂μ, x ∈ U)
    (hμ : ∀ K ⊆ U, IsCompact K → μ K < ⊤) (hp : p ≠ ⊤) :
    Dense {f : Lp F p μ | ∃ g : E → F,
      f =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ U} := by
  have hp1 : 1 ≤ p := Fact.out
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hε3' : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.2 hε3).ne'
  obtain ⟨s, hs, hμs, hfs⟩ := (Lp.memLp f).exists_eLpNorm_indicator_compl_lt hp hε3'
  obtain ⟨δ, hδ, hfδ⟩ := (Lp.memLp f).eLpNorm_indicator_le hp1 hp hε3
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨K, hKs, hK, hμK⟩ := (hs.inter hU.measurableSet).exists_isCompact_sdiff_lt
    (μ := μ.restrict s) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨g, hgc, hgs, hgU, hg⟩ := exists_contDiff_eLpNorm_indicator_sub_le hU hμ hp1 hp
    (Lp.memLp f) hK (hKs.trans inter_subset_right) hε3
  have hsK : MeasurableSet ((s ∩ U) \ K) := (hs.inter hU.measurableSet).diff hK.measurableSet
  have hgm : MemLp g p μ := by
    have h := ((Lp.memLp f).indicator hK.measurableSet).sub
      (⟨((Lp.memLp f).indicator hK.measurableSet).1.sub hgs.continuous.aestronglyMeasurable,
        hg.trans_lt ENNReal.ofReal_lt_top⟩ : MemLp (K.indicator f - g) p μ)
    rwa [sub_sub_cancel] at h
  refine ⟨hgm.toLp, ⟨g, hgm.coeFn_toLp, hgc, hgs, hgU⟩, ?_⟩
  have hdecomp : (f - hgm.toLp : E → F) =ᵐ[μ]
      sᶜ.indicator f + (((s ∩ U) \ K).indicator f + (K.indicator f - g)) := by
    filter_upwards [hμU, hgm.coeFn_toLp] with x hxU hxg
    rw [Pi.sub_apply, hxg]
    by_cases hxK : x ∈ K
    · simp [hxK, (hKs hxK).1]
    · by_cases hxs : x ∈ s <;> simp [hxK, hxs, hxU, sub_eq_add_neg]
  have h2 : μ ((s ∩ U) \ K) ≤ ENNReal.ofReal δ := by
    rw [Measure.restrict_apply hsK, inter_eq_left.2 (sdiff_subset.trans inter_subset_left)] at hμK
    exact hμK.le
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  calc eLpNorm (f - hgm.toLp : E → F) p μ
      = eLpNorm (sᶜ.indicator f + (((s ∩ U) \ K).indicator f + (K.indicator f - g))) p μ :=
        eLpNorm_congr_ae hdecomp
    _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := by
        refine (eLpNorm_add_le ((Lp.memLp f).indicator hs.compl).1
          (((Lp.memLp f).indicator hsK).1.add (((Lp.memLp f).indicator hK.measurableSet).1.sub
            hgm.1)) hp1).trans (add_le_add hfs.le ((eLpNorm_add_le ((Lp.memLp f).indicator hsK).1
              (((Lp.memLp f).indicator hK.measurableSet).1.sub hgm.1) hp1).trans
                (add_le_add (hfδ _ hsK h2) hg)))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add hε3.le (by positivity)]
        congr 1
        ring

end General

/-- **Test fields are dense.**  The smooth fields with compact support inside the strip are dense
in `L^p` of the strip without punctures. -/
theorem dense_testFields {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (C : Finset ℝ) (hp : p ≠ ⊤) :
    Dense {f : Lp (Fin d → ℂ) p (puncturedMeasure C) | ∃ g : ℝ × ℝ → Fin d → ℂ,
      f =ᵐ[puncturedMeasure C] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
        tsupport g ⊆ openStrip} := by
  refine dense_contDiff_tsupport_subset isOpen_openStrip
    ((Punctured.ae_mem_interior C).mono fun x hx => Punctured.interior_strip_eq_openStrip ▸ hx)
    (fun K hKU hK => ?_) hp
  have hsub : K ⊆ Punctured.puncturedStrip C := fun x hx =>
    Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hKU hx)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (Punctured.continuousOn_puncturedDensity.mono hsub)
  rw [puncturedMeasure, withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono' hK.measurableSet fun x hx =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
    rw [Measure.restrict_apply_univ]
    exact (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)

end Published2.Links.HolomorphicPolygon
