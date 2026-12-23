/-
The new part of the surface of a stabilisation placed in the manifold.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.PlumbedSummand

/-!
# The new part of a placed stabilisation

The surface of a placed stabilisation consists of the old surface without the open disc at which the
sum is formed and of the torus without an open disc, which meet in the boundary circle of the disc.

## Main results

* `FurtherProofs.StabilisationBall.exists_newPart`.
-/

noncomputable section

open Set Metric Filter Function Topology FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The old surface and the new one agree also on the boundary circle of the disc. -/
theorem inclusion_oldPart (hp : K.IsPlacedBy ε D' J' h) {u : ℂ} (hu : ‖u‖ = 1) :
    D'.inclusion (h (K.oldPart ε (K.chart.symm u))) = D.inclusion (K.chart.symm u) := by
  obtain ⟨-, -, -, -, -, -, c, -, -, -, hold, -⟩ := hp
  have hmem : ∀ v ∈ closedBall (0 : ℂ) 1, v ∈ K.chart.target := fun v hv => K.closedBall_subset hv
  have hub : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  have hsrc : K.chart.symm u ∈ (K.oldPart ε).source := by
    rw [(K.isPlumbing ε).1]
    rintro ⟨v, hv, hvu⟩
    have hv1 : ‖v‖ ≤ 1 := (mem_closedBall_zero_iff.1 hv).trans (ε.2.2.le.trans (by norm_num))
    rw [K.chart.symm.injOn (hmem v (mem_closedBall_zero_iff.2 hv1)) (hmem u hub) hvu] at hv
    have := mem_closedBall_zero_iff.1 hv
    exact ε.2.2.not_ge ((le_of_le_of_eq (by norm_num) hu.symm).trans this)
  have hc := D.isDiagram.complexStructure.contMDiff.continuous
  have hc' := D'.isDiagram.complexStructure.contMDiff.continuous
  have hs : ContinuousAt K.chart.symm u := K.chart.symm.continuousAt (hmem u hub)
  have h1 : Tendsto (fun v => D.inclusion (K.chart.symm v)) (𝓝 u) (𝓝 (D.inclusion (K.chart.symm u))) :=
    hc.continuousAt.comp hs
  have h2 : Tendsto (fun v => D'.inclusion (h (K.oldPart ε (K.chart.symm v)))) (𝓝 u)
      (𝓝 (D'.inclusion (h (K.oldPart ε (K.chart.symm u))))) :=
    (hc'.comp h.continuous).continuousAt.comp (((K.oldPart ε).continuousAt hsrc).comp hs)
  -- the point is a limit of points outside the disc
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝[>] 1) (𝓝 u) := by
    have : Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * u)) :=
      (Complex.continuous_ofReal.mul continuous_const).tendsto 1
    rw [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (h2.comp hlim) (h1.comp hlim) ?_
  have htar : ∀ᶠ t : ℝ in 𝓝[>] 1, (t : ℂ) * u ∈ K.chart.target :=
    hlim.eventually (K.chart.open_target.mem_nhds (hmem u hub))
  filter_upwards [self_mem_nhdsWithin, htar] with t (ht : 1 < t) htt
  refine hold _ ?_
  rintro ⟨v, hv, hvt⟩
  rw [K.chart.symm.injOn (hmem v hv) htt hvt, mem_closedBall_zero_iff, norm_mul, hu, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_le_one.trans_lt ht)] at hv
  exact ht.not_ge hv

/-- **The new part** of the surface of a placed stabilisation is the torus without an open disc. -/
theorem exists_newPart (hp : K.IsPlacedBy ε D' J' h) :
    ∃ e : K.Torus → X.carrier, ContinuousOn e (K.torusChart.symm '' ball 0 ε)ᶜ ∧
      InjOn e (K.torusChart.symm '' ball 0 ε)ᶜ ∧
      e '' (K.torusChart.symm '' ball 0 ε)ᶜ =
        range D'.inclusion \ D.inclusion '' (K.chart.symm '' closedBall 0 1)ᶜ ∧
      ∀ ζ : ℂ, ‖ζ‖ = ε → e (K.torusChart.symm ζ) = D.inclusion (K.chart.symm (ε / ζ)) := by
  obtain ⟨ν, hν, hνi, him, hcirc⟩ := exists_closedSummand (K.isPlumbing ε) K.closedBall_subset
    K.closedBall_subset_torusChart ε.2.1 (by linarith [ε.2.2])
  have hold := hp.2.2.2.2.2.2.choose_spec.2.2.2.1
  have hc' := D'.isDiagram.complexStructure.contMDiff.continuous
  have hinj : Injective fun q => D'.inclusion (h q) :=
    D'.isDiagram.complexStructure.isEmbedding.injective.comp h.injective
  refine ⟨fun t => D'.inclusion (h (ν t)), (hc'.comp h.continuous).comp_continuousOn hν,
    fun t ht t' ht' heq => hνi ht ht' (hinj heq), ?_, fun ζ hζ => ?_⟩
  · rw [← image_image (g := fun q => D'.inclusion (h q)) (f := ν), him, image_compl_eq_range_sdiff_image hinj,
      image_image]
    congr 1
    · rw [show (fun q => D'.inclusion (h q)) = D'.inclusion ∘ h from rfl, h.surjective.range_comp]
    · exact image_congr fun x hx => hold x hx
  · simp only [hcirc ζ hζ]
    refine inclusion_oldPart hp ?_
    rw [norm_div, hζ, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, div_self ε.2.1.ne']

end FurtherProofs.StabilisationBall

end
