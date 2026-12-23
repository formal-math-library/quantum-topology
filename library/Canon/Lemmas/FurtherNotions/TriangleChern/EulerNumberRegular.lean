/-
Regular values of maps between surfaces and turns round their preimages.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberField
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberPiece

/-!
# Regular values of maps between surfaces

The regular values on a compact set of a differentiable map between Riemann surfaces are dense,
and the preimages of each of them are finitely many.

## Main results

* `FurtherNotions.TriangleChern.dense_regular_values`: regular values are dense.
* `FurtherNotions.TriangleChern.finite_preimage`: they have finitely many preimages.
* `FurtherNotions.TriangleChern.eventually_winds_comp`: turns of a field round a preimage.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Metric MeasureTheory FloerAnalysis FloerAnalysis.TransverseField
  FloerAnalysis.SpinClass PoleDegree
open scoped Manifold ContDiff Real

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- **The theorem of Sard for surfaces.**  The regular values on a compact set of a differentiable
map are dense. -/
theorem dense_regular_values {F : Set T} (hF : IsCompact F) {Φ : T → S}
    (hΦ : ∀ x ∈ F, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x) :
    Dense {p | ∀ x ∈ F, Φ x = p → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0} := by
  refine dense_iff_inter_open.2 fun V hV ⟨p₀, hp₀⟩ => ?_
  set ψ := chartAt ℂ p₀
  obtain ⟨t, -, ht⟩ := hF.elim_nhds_subcover (fun x => (chartAt ℂ x).source) fun x _ =>
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)
  set crit : T → Set ℂ := fun c => {z | z ∈ (chartAt ℂ c).target ∧ (chartAt ℂ c).symm z ∈ F ∧
    Φ ((chartAt ℂ c).symm z) ∈ ψ.source ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ ((chartAt ℂ c).symm z) : ℂ →L[ℝ] ℂ).det = 0}
  have hnull : ∀ c, volume ((ψ ∘ Φ ∘ (chartAt ℂ c).symm) '' crit c) = 0 := fun c => by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ Φ ∘ (chartAt ℂ c).symm) z)
      (fun z hz => ?_) fun z hz => ?_
    all_goals
      have h1 := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ c) hz.1
      have h2 := (hΦ _ hz.2.1).comp z h1
      have h3 := mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p₀) hz.2.2.1
    · have h := (h3.comp z h2).differentiableAt.hasFDerivAt.hasFDerivWithinAt (s := crit c)
      rwa [← mfderiv_eq_fderiv] at h
    · exact (det_mfderiv_comp (g := ψ) (f := Φ ∘ (chartAt ℂ c).symm) h3 h2).trans (by
        rw [det_mfderiv_comp (hΦ _ hz.2.1) h1, hz.2.2.2, zero_mul, mul_zero])
  have hopen : IsOpen (ψ '' (ψ.source ∩ V)) := ψ.isOpen_image_source_inter hV
  obtain ⟨_, ⟨p, ⟨hps, hpV⟩, rfl⟩, hp⟩ : ∃ w ∈ ψ '' (ψ.source ∩ V),
      w ∉ ⋃ c ∈ t, (ψ ∘ Φ ∘ (chartAt ℂ c).symm) '' crit c := by
    by_contra h
    push Not at h
    exact (hopen.measure_pos volume ⟨_, p₀, ⟨mem_chart_source ℂ p₀, hp₀⟩, rfl⟩).ne'
      (measure_mono_null h ((measure_biUnion_null_iff t.countable_toSet).2 fun c _ => hnull c))
  refine ⟨p, hpV, fun x hx hxp hdet => hp ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht hx)
  have hinv := (chartAt ℂ c).left_inv hxc
  refine mem_biUnion hc ⟨chartAt ℂ c x, ⟨(chartAt ℂ c).map_source hxc, ?_⟩, ?_⟩
  · rw [hinv, hxp]
    exact ⟨hx, hps, hdet⟩
  · simp only [Function.comp_apply, hinv, hxp]

omit [RiemannSurface S] [RiemannSurface T] in
/-- The derivative of a map is that of its expression in the charts at the points. -/
theorem hasFDerivAt_mfderiv {Φ : T → S} {x : T} (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x) :
    HasFDerivAt (fun z => chartAt ℂ (Φ x) (Φ ((chartAt ℂ x).symm z)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ) (chartAt ℂ x x) := by
  have := hd.hasMFDerivAt.2
  exact hasFDerivWithinAt_univ.1 (by simpa [writtenInExtChartAt, Function.comp_def] using this)

omit [RiemannSurface S] in
/-- **Finitely many preimages.**  On a compact set a finite set of regular values has finitely many
preimages. -/
theorem finite_preimage [T2Space S] {F : Set T} (hF : IsCompact F) {Φ : T → S}
    (hΦ : ∀ x ∈ F, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x) {Q : Set S} (hQ : Q.Finite)
    (hreg : ∀ x ∈ F, Φ x ∈ Q → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det ≠ 0) :
    (F ∩ Φ ⁻¹' Q).Finite := by
  have hK : IsCompact (F ∩ Φ ⁻¹' Q) := hF.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (fun x hx => (hΦ x hx).continuousAt.continuousWithinAt) hF.isClosed hQ.isClosed)
    inter_subset_left
  refine hK.finite ⟨discreteTopology_subtype_iff.2 fun x hx => ?_⟩
  rw [inf_principal_eq_bot]
  show ∀ᶠ y in 𝓝[≠] x, y ∉ F ∩ Φ ⁻¹' Q
  -- the map is injective near the point
  set φ := chartAt ℂ x
  have hA := hasFDerivAt_mfderiv (hΦ x hx.1)
  obtain ⟨A, hAe⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x := ⟨_, rfl⟩
  have hne := (hAe ▸ hA : HasFDerivAt _ A _).eventually_ne (c := chartAt ℂ (Φ x) (Φ x))
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero (hAe ▸ hreg x hx.1 hx.2)).antilipschitz⟩
  have hxφ := mem_chart_source ℂ x
  have hs : φ.source ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hxφ)
  have ht : Tendsto φ (𝓝[≠] x) (𝓝[≠] (φ x)) := tendsto_nhdsWithin_iff.2
    ⟨(φ.continuousAt hxφ).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin, hs] with y hy hys e using hy (φ.injOn hys hxφ e)⟩
  filter_upwards [ht.eventually hne, hs, ((hΦ x hx.1).continuousAt.mono_left
    nhdsWithin_le_nhds).eventually ((hQ.sdiff (t := {Φ x})).isClosed.isOpen_compl.eventually_mem
      fun h => h.2 rfl)] with y h1 h2 h3 h4
  rw [φ.left_inv h2] at h1
  exact h3 ⟨h4.2, fun e => h1 (congrArg _ e)⟩

omit [RiemannSurface T] in
/-- **Turns round a preimage.**  Where the derivative of a map is invertible, a field read along
the map turns round the point as often as round its image, up to the sign of the determinant. -/
theorem eventually_winds_comp {Φ : T → S} {x : T} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt Φ y)
    {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt (fun z => chartAt ℂ (Φ x) (Φ ((chartAt ℂ x).symm z))) A
      (chartAt ℂ x x)) (hdet : A.det ≠ 0) {W : S → ℂ}
    (hW : IsContinuousField W) (hfin : {p | W p = 0}.Finite) {k : ℤ}
    (hk : ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component W (chartAt ℂ (Φ x))
      ((chartAt ℂ (Φ x)).symm (chartAt ℂ (Φ x) (Φ x) + r * rim θ))) k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component W (chartAt ℂ (Φ x))
      (Φ ((chartAt ℂ x).symm (chartAt ℂ x x + r * rim θ)))) (SignType.sign A.det * k) := by
  set φ := chartAt ℂ x
  set ψ := chartAt ℂ (Φ x)
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Φ x)
  have hx := mem_chart_source ℂ x
  have hq := mem_chart_source ℂ (Φ x)
  -- the field near the image
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((ψ.symm.isOpen_inter_preimage (hfin.sdiff (t := {Φ x})).isClosed.isOpen_compl).mem_nhds
      (x := ψ (Φ x)) ⟨ψ.map_source hq, by simp [ψ, (chartAt ℂ (Φ x)).left_inv hq]⟩)
  set g : ℂ → ℂ := fun ζ => component W ψ (ψ.symm (ψ (Φ x) + ζ)) with hg
  have hin : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ψ (Φ x) + ζ ∈ closedBall (ψ (Φ x)) ρ := fun ζ hζ => by
    simpa [mem_closedBall, dist_eq_norm] using hζ
  have hgc : ContinuousOn g (closedBall 0 ρ) :=
    (continuousOn_component_symm hW hat).comp (by fun_prop) fun ζ hζ => (hball (hin ζ hζ)).1
  have hg0 : ∀ ζ ∈ closedBall (0 : ℂ) ρ \ {0}, g ζ ≠ 0 := fun ζ hζ e => by
    have h := hball (hin ζ hζ.1)
    refine h.2 ⟨(component_eq_zero_iff hat W (ψ.map_target h.1)).1 e, fun e' => hζ.2 ?_⟩
    have := congrArg ψ (show ψ.symm (ψ (Φ x) + ζ) = Φ x from e')
    rwa [ψ.right_inv h.1, add_eq_left] at this
  obtain ⟨r, hr, hrw⟩ :=
    (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 ρ) (Ioc_mem_nhdsGT hρ) hk).exists
  -- the map in the charts
  set G : ℂ → ℂ := fun z => ψ (Φ (φ.symm z)) with hG
  have hGx : G (φ x) = ψ (Φ x) := by simp only [hG, φ, (chartAt ℂ x).left_inv hx]
  have hU : ∀ᶠ z in 𝓝 (φ x), z ∈ φ.target ∧ ContinuousAt Φ (φ.symm z) ∧
      Φ (φ.symm z) ∈ ψ.source := by
    have h1 := φ.continuousAt_symm (φ.map_source hx)
    rw [ContinuousAt, φ.left_inv hx] at h1
    exact (φ.open_target.eventually_mem (φ.map_source hx)).and ((h1.eventually hc).and
      (h1.eventually (hc.self_of_nhds.eventually (ψ.open_source.eventually_mem hq))))
  have hGc : ContinuousOn G {z | z ∈ φ.target ∧ ContinuousAt Φ (φ.symm z) ∧
      Φ (φ.symm z) ∈ ψ.source} := fun z hz =>
    (ContinuousAt.comp (f := fun z => Φ (φ.symm z)) (ψ.continuousAt hz.2.2)
      (ContinuousAt.comp hz.2.1 (φ.continuousAt_symm hz.1))).continuousWithinAt
  obtain ⟨σ, hσ, hσe, hσd⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (SignType.sign A.det : ℤ) = σ ∧
      0 < (σ : ℝ) * A.det := by
    rcases hdet.lt_or_gt with h | h
    exacts [⟨-1, Or.inr rfl, by simp [sign_neg h], by simpa using h⟩,
      ⟨1, Or.inl rfl, by simp [sign_pos h], by simpa using h⟩]
  have hnear : ∀ᶠ z in 𝓝 (φ x), ‖G z - G (φ x)‖ < ρ :=
    ((hA.continuousAt.sub (continuousAt_const (y := G (φ x)))).norm).eventually_lt_const
      (by simpa using hρ)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (hU.and hnear)
  rw [hσe, mul_comm]
  filter_upwards [eventually_winds_fderiv hU hGc hA hσ (by rwa [← det_eq_im]),
    Ioo_mem_nhdsGT hδ] with t ht htδ
  have hz : ∀ θ, dist (φ x + t * rim θ) (φ x) < δ := fun θ => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul_rim htδ.1.le]
    exact htδ.2
  refine (congrArg (Winds · (k * σ)) (funext fun θ => ?_)).mp (winds_comp_punctured
    (hgc.mono sdiff_subset) hg0 hr.1 hr.2 hrw (η := fun θ => G (φ x + t * rim θ) - G (φ x))
    (fun θ => by simp only [periodic_rim θ]) (fun θ => (hδs (hz θ)).2.le) ht.2)
  simp only [hg, hGx, add_sub_cancel]
  rw [hG, ψ.left_inv (hδs (hz θ)).1.2.2]

end FurtherNotions.TriangleChern
