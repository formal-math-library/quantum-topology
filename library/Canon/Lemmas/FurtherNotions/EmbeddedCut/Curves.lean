import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.FurtherNotions.EmbeddedCut.SmallMoves

/-!
# Transverse levels of embedded manifolds

A manifold `M`, embedded in `V × ℝ` by `f`, meets the level `V × {c}` transversely at an interior
point if and only if the differential of the height does not vanish there. Through such a point
there are curves in both directions.

## Main results

* `FurtherNotions.EmbeddedCut.mfderiv_height_ne_zero`: the differential of the height.
* `FurtherNotions.EmbeddedCut.exists_curve_of_mfderiv_height_ne_zero`: the curves.
-/

open Set Function Topology Filter Manifold Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

variable {V F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → V × ℝ} {x : M}

/-- The differential at an interior point, read in the chart. -/
theorem hasFDerivAt_comp_extChartAt_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : M → E} (hg : MDifferentiableAt I 𝓘(ℝ, E) g x) (hx : I.IsInteriorPoint x) :
    HasFDerivAt (g ∘ (extChartAt I x).symm) (mfderiv I 𝓘(ℝ, E) g x : F →L[ℝ] E)
      (extChartAt I x x) :=
  hg.hasMFDerivAt.2.hasFDerivAt
    (mem_of_superset (target_mem_nhds hx) (extChartAt_target_subset_range x))

/-- At a transverse level the height has no critical point in the interior. -/
theorem mfderiv_height_ne_zero [FiniteDimensional ℝ F] [IsManifold I ∞ M]
    (hf : IsSmoothEmbedding I 𝓘(ℝ, V × ℝ) ∞ f) (hx : I.IsInteriorPoint x)
    (h : IsTransverseAt V (range f) (f x).2) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => (f y).2) x ≠ 0 := by
  intro h0
  obtain ⟨γ, hγ, hγ0, hγf, hne⟩ := h (f x) (mem_range_self x) rfl
  set φ := extChartAt I x
  have hfx : MDifferentiableAt I 𝓘(ℝ, V × ℝ) f x := hf.contMDiff.mdifferentiableAt (by simp)
  have hsx : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (f y).2) x :=
    (contDiff_snd.contMDiff.comp hf.contMDiff).mdifferentiableAt (by simp)
  let A : F →L[ℝ] V × ℝ := mfderiv I 𝓘(ℝ, V × ℝ) f x
  have hx' : φ.symm (φ x) = x := extChartAt_to_inv x
  -- the height changes less than the point
  have h1 : (fun y => (f y).2 - (f x).2) =o[𝓝 x] fun y => f y - f x := by
    have h2 : HasFDerivAt ((fun y => (f y).2) ∘ φ.symm) (0 : F →L[ℝ] ℝ) (φ x) := by
      have := hasFDerivAt_comp_extChartAt_symm hsx hx
      rwa [h0] at this
    have h3 : HasFDerivAt (f ∘ φ.symm) A (φ x) := hasFDerivAt_comp_extChartAt_symm hfx hx
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
      (LinearMap.ker_eq_bot.2 ((hf.isImmersion.isImmersionAt x).mfderiv_injective (by simp)))
    have h4 := (h2.isLittleO.trans_isTheta
      (h3.isTheta_sub (hK.isInducing (map_continuous _))).symm).comp_tendsto
      (show Tendsto φ (𝓝 x) (𝓝 (φ x)) from continuousAt_extChartAt x)
    refine h4.congr' ?_ ?_ <;> filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
    · simp only [Function.comp_apply, zero_apply, sub_zero, hx', φ.left_inv hy]
    · simp only [Function.comp_apply, hx', φ.left_inv hy]
  have h5 : (fun s => (γ s).2 - (γ 0).2) =o[𝓝[≥] 0] fun s => γ s - γ 0 := by
    refine isLittleO_iff.2 fun ε hε => ?_
    have h6 := isLittleO_iff.1 h1 hε
    rw [hf.isEmbedding.isInducing.nhds_eq_comap, eventually_comap, ← hγ0] at h6
    filter_upwards [(hγ.continuous.continuousAt.mono_left nhdsWithin_le_nhds).eventually h6, hγf]
      with s hs ⟨y, hy⟩
    have := hs y hy
    rwa [hy] at this
  have hd : HasDerivAt γ (deriv γ 0) 0 := (hγ.differentiable (by simp) 0).hasDerivAt
  have h7 : HasDerivWithinAt (fun s => (γ s).2) 0 (Ici 0) 0 := by
    refine .of_isLittleO ?_
    simpa using h5.trans_isBigO (hd.hasDerivWithinAt (s := Ici 0)).hasFDerivWithinAt.isBigO_sub
  exact hne ((uniqueDiffWithinAt_Ici 0).eq_deriv _
    ((ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).hasDerivWithinAt h7)

/-- Through an interior point at which the differential of the height does not vanish there is a
curve in the manifold that rises. -/
theorem exists_curve_of_mfderiv_height_ne_zero [IsManifold I ∞ M]
    (hf : ContMDiff I 𝓘(ℝ, V × ℝ) ∞ f) (hx : I.IsInteriorPoint x)
    (h : mfderiv I 𝓘(ℝ, ℝ) (fun y => (f y).2) x ≠ 0) :
    ∃ γ : ℝ → V × ℝ, ContDiff ℝ ∞ γ ∧ γ 0 = f x ∧ (∀ s, γ s ∈ range f) ∧ 0 < (deriv γ 0).2 := by
  set φ := extChartAt I x
  have hs : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => (f y).2) x :=
    (contDiff_snd.contMDiff.comp hf).mdifferentiableAt (by simp)
  let B : F →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => (f y).2) x
  have hB : HasFDerivAt ((fun y => (f y).2) ∘ φ.symm) B (φ x) :=
    hasFDerivAt_comp_extChartAt_symm hs hx
  obtain ⟨w, hw⟩ : ∃ w, 0 < B w := by
    obtain ⟨w, hw⟩ : ∃ w, B w ≠ 0 := by
      by_contra! h'
      exact h (ContinuousLinearMap.ext h')
    rcases hw.lt_or_gt with hw | hw
    exacts [⟨-w, by simpa using hw⟩, ⟨w, hw⟩]
  -- a segment in the chart, run through periodically
  have hc : Tendsto (fun t : ℝ => φ x + t • w) (𝓝 0) (𝓝 (φ x)) :=
    (by fun_prop : Continuous fun t : ℝ => φ x + t • w).tendsto' 0 _ (by simp)
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1
    (hc.eventually (eventually_mem_nhds_iff.2 (target_mem_nhds hx)))
  let σ : ℝ → F := fun s => φ x + (ε / 2 * Real.sin s) • w
  have hσ : ContDiff ℝ ∞ σ := by
    have := Real.contDiff_sin (n := ∞)
    fun_prop
  have hσt (s : ℝ) : φ.target ∈ 𝓝 (σ s) := by
    refine hεt ?_
    rw [dist_zero_right, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    nlinarith [Real.abs_sin_le_one s]
  have hσ0 : σ 0 = φ x := by simp [σ]
  have hσ' : HasDerivAt σ ((ε / 2) • w) 0 :=
    ((((Real.hasDerivAt_sin 0).const_mul (ε / 2)).smul_const w).const_add (φ x)).congr_deriv
      (by simp)
  have hγ : ContDiff ℝ ∞ (f ∘ φ.symm ∘ σ) := contDiff_iff_contDiffAt.2 fun s =>
    (contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp (σ s)
      ((contMDiffOn_extChartAt_symm x).contMDiffAt (hσt s)))).comp s hσ.contDiffAt
  refine ⟨f ∘ φ.symm ∘ σ, hγ, ?_, fun s => mem_range_self _, ?_⟩
  · simp only [Function.comp_apply, hσ0, φ, extChartAt_to_inv]
  · have h1 := (ContinuousLinearMap.snd ℝ V ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hγ.differentiable (by simp) 0).hasDerivAt
    have h2 := (hσ0.symm ▸ hB).comp_hasDerivAt 0 hσ'
    rw [show (deriv (f ∘ φ.symm ∘ σ) 0).2 = B ((ε / 2) • w) from h1.unique h2, map_smul]
    exact mul_pos (half_pos hε) hw

end FurtherNotions.EmbeddedCut
