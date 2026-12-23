import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler

/-!
# Tangent vectors of a Kähler submanifold from the ambient space

## Main results

* `SeidelSmith.exists_mem_tangentVectors_of_curve`: the velocities of curves are tangent vectors.
* `SeidelSmith.contMDiffOn_mk_of_differentialAt`: tangent vectors depend smoothly on a parameter if
  their images in the ambient space do.
* `SeidelSmith.hasDerivAt_comp_chart_line`: derivatives along a line in a chart.
-/

open EmbeddedKahler Filter Function HeegaardFloer FloerAnalysis.Orientation Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {L : Set E} {x : M}

/-- The velocities of curves in the image are tangent vectors. -/
theorem exists_mem_tangentVectors_of_curve (hι : IsKahlerEmbedding (d := d) ι) (hL : L ⊆ range ι)
    {c : ℝ → E} (hc : ContDiff ℝ ∞ c) (hcL : ∀ t, c t ∈ L) (h0 : c 0 = ι x) {w : E}
    (hw : HasDerivAt c w 0) :
    ∃ v ∈ tangentVectors (d := d) (ι ⁻¹' L) x, differentialAt (d := d) ι x v = w := by
  choose γ hγ using fun t => hL (hcL t)
  have h1 : ι ∘ γ = c := funext hγ
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (ι ∘ γ) := h1 ▸ hc.contMDiff
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ :=
    (ContMDiff.iff_comp_isImmersion hι.1.isImmersion).2
      ⟨hι.1.isEmbedding.continuous_iff.2 h2.continuous, h2⟩
  obtain rfl : γ 0 = x := hι.1.isEmbedding.injective ((hγ 0).trans h0)
  refine ⟨_, ⟨γ, h3, ?_, rfl, rfl⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [mem_preimage, hγ]
    exact hcL t
  · have h4 := ((hι.1.contMDiff (γ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (h3.mdifferentiable (by simp) 0).hasMFDerivAt
    rw [h1] at h4
    exact DFunLike.congr_fun (hasMFDerivAt_unique h4 hw.hasFDerivAt.hasMFDerivAt) (1 : ℝ) |>.trans
      (one_smul ℝ w)

/-- The derivative of a map along a line in a chart. -/
theorem hasDerivAt_comp_chart_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    {f' : (Fin d → ℂ) →L[ℝ] W} (hf : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) f x f')
    (v : Fin d → ℂ) : HasDerivAt (fun t : ℝ => f ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x x + t • v))) (f' v) 0 := by
  have h1 : HasFDerivWithinAt (f ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm) f'
      (range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) x x) := hf.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
  have h2 : HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm) f'
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x x + (0 : ℝ) • v) := by rwa [zero_smul, add_zero]
  simpa [comp_def] using
    h2.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add _)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- Tangent vectors depend smoothly on a parameter if their images in the ambient space do. -/
theorem contMDiffOn_mk_of_differentialAt [FiniteDimensional ℝ E] (hι : IsKahlerEmbedding (d := d) ι)
    {F H A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace A] [ChartedSpace H A] {S : Set A} {j : A → M}
    {v : A → Fin d → ℂ} (hj : ContMDiffOn I 𝓘(ℝ, Fin d → ℂ) ∞ j S)
    (hv : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun a => differentialAt (d := d) ι (j a) (v a)) S) :
    ContMDiffOn I 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨j a, v a⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)) S := by
  intro a ha
  refine Bundle.contMDiffWithinAt_totalSpace.2 ⟨hj a ha, ?_⟩
  obtain ⟨ρ, W, hW, haW, hρ, hρι⟩ := exists_chart_leftInverse hι.1.contMDiff
    (injective_mfderiv_of_isKahlerEmbedding hι) (j a)
  -- the tangent vectors in the chart at the point
  have h1 : ∀ᶠ x in 𝓝 (j a), ∀ u : Fin d → ℂ,
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) (j a)
        (⟨x, u⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M)).2 =
          fderiv ℝ ρ (ι x) (differentialAt (d := d) ι x u) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (j a)).mem_nhds
      (mem_extChartAt_source (j a)), eventually_eventually_nhds.2 hρι] with x hx hx' u
    have h2 : HasFDerivAt ρ (fderiv ℝ ρ (ι x)) (ι x) :=
      ((hρ.contDiffAt (hW.mem_nhds hx'.self_of_nhds.1)).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.hasMFDerivAt.comp x ((hι.1.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (h3.congr_of_eventuallyEq (hx'.mono fun y hy => hy.2.symm)).mfderiv
    exact (trivializationAt_snd_eq hx u).trans (DFunLike.congr_fun h4 u)
  have h2 : ContMDiffWithinAt I 𝓘(ℝ, Fin d → ℂ) ∞
      (fun b => fderiv ℝ ρ (ι (j b)) (differentialAt (d := d) ι (j b) (v b))) S a := by
    have h3 : ContDiffAt ℝ ∞ (fderiv ℝ ρ) (ι (j a)) :=
      (hρ.contDiffAt (hW.mem_nhds haW)).fderiv_right (by simp)
    have h4 := h3.contMDiffAt.comp_contMDiffWithinAt a
      ((hι.1.contMDiff (j a)).comp_contMDiffWithinAt a (hj a ha))
    exact h4.clm_apply (hv a ha)
  have h3 := ((hj a ha).continuousWithinAt.eventually h1)
  exact h2.congr_of_eventuallyEq (h3.mono fun b hb => hb (v b)) (h1.self_of_nhds (v a))

end SeidelSmith
