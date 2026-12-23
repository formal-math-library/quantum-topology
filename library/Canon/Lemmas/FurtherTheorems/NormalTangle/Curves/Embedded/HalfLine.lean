/-
Smooth functions near an end of a curve.
-/
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth functions near a boundary point of a curve

## Main results

* `FloerAnalysis.OneManifold.tendsto_slope`: near a boundary point the chords of a curve have the
  direction of its inward velocity.
* `FloerAnalysis.OneManifold.exists_injOn`: a function that grows inwards from a boundary point is
  injective near it and takes all values slightly above the one at that point.
-/

open Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace FloerAnalysis.OneManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 1) N]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : N → E} {p : N}

theorem extChartAt_symm_single (p : N) (t : ℝ) :
    (extChartAt (𝓡∂ 1) p).symm (EuclideanSpace.single 0 t) = param p t := by
  refine congrArg (chartAt (EuclideanHalfSpace 1) p).symm (Subtype.ext ?_)
  ext i
  rw [Subsingleton.elim i 0]
  simp [halfLinePoint, modelWithCornersEuclideanHalfSpace]

theorem extChartAt_eq_single (p q : N) :
    extChartAt (𝓡∂ 1) p q = EuclideanSpace.single 0 (coord p q) := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [coord]

private theorem single_eq (t : ℝ) :
    EuclideanSpace.single (0 : Fin 1) t = t • EuclideanSpace.single 0 1 := by
  ext i
  simp [Subsingleton.elim i 0]

/-- A map of the space acts on the velocities of curves. -/
theorem mfderiv_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : E → F}
    (hθ : Differentiable ℝ θ) (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E) f p)
    (v : TangentSpace (𝓡∂ 1) p) : mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun w => θ (f w)) p v =
      fderiv ℝ θ (f p) (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f p v) := by
  have := mfderiv_comp p (hθ (f p)).mdifferentiableAt hf
  rw [mfderiv_eq_fderiv] at this
  exact congrArg (· v) this

/-- The velocity at a boundary point. -/
theorem hasDerivWithinAt_param (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E) f p)
    (hp : (𝓡∂ 1).IsBoundaryPoint p) : HasDerivWithinAt (fun t => f (param p t))
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 1)) (Ici 0) 0 := by
  have h := hf.hasMFDerivAt.2
  rw [extChartAt_eq_single, isBoundaryPoint_iff_coord.1 hp] at h
  have hl : HasDerivWithinAt (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t)
      (EuclideanSpace.single 0 1) (Ici 0) 0 := by
    simpa [funext single_eq] using (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  refine (h.comp_hasDerivWithinAt (0 : ℝ) hl fun t ht => ?_).congr
    (fun t _ => (congrArg f (extChartAt_symm_single p t)).symm)
    (congrArg f (extChartAt_symm_single p 0)).symm
  rw [range_modelWithCornersEuclideanHalfSpace]
  simpa using ht

/-- Near a boundary point the chords of a curve have the direction of its inward velocity. -/
theorem tendsto_slope (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E) f p)
    (hp : (𝓡∂ 1).IsBoundaryPoint p) : Tendsto (fun q => (coord p q)⁻¹ • (f q - f p)) (𝓝[≠] p)
      (𝓝 (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 1))) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_param hf hp)
  have h0 := isBoundaryPoint_iff_coord.1 hp
  have hs := (chartAt (EuclideanHalfSpace 1) p).open_source.mem_nhds (mem_chart_source _ p)
  have hc : Tendsto (coord p) (𝓝[≠] p) (𝓝[Ici 0 \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuousOn_coord p).continuousAt hs
      rw [ContinuousAt, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with q hq hqs
      exact ⟨coord_nonneg p q, fun h => hq <|
        injOn_coord p hqs (mem_chart_source _ p) (h.trans h0.symm)⟩
  refine (h.comp hc).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hs] with q hqs
  have h1 : param p 0 = p := h0 ▸ param_coord (mem_chart_source _ p)
  simp [slope, param_coord hqs, h1]

/-- Where a linear function on a curve is minimal at an end, the inward velocity does not lower
it. -/
theorem inner_mfderiv_nonneg (hf : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, E) f p)
    (hp : (𝓡∂ 1).IsBoundaryPoint p) {y : E} (h : ∀ q, ⟪y, f p⟫ ≤ ⟪y, f q⟫) :
    0 ≤ ⟪y, mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 1)⟫ := by
  have h1 := (innerSL ℝ y).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
    ((hasDerivWithinAt_param hf hp).mono Ioi_subset_Ici_self)
  refine ge_of_tendsto (x := 𝓝[>] 0) ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h1) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h0 : param p 0 = p := isBoundaryPoint_iff_coord.1 hp ▸ param_coord (mem_chart_source _ p)
  simpa [slope, h0] using mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (sub_nonneg.2 (h (param p t)))

/-- A smooth function that grows inwards from a boundary point is injective near it, and takes there
all values slightly above the one at that point. -/
theorem exists_injOn [IsManifold (𝓡∂ 1) ∞ N] {g : N → ℝ} (hg : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ g)
    (hp : (𝓡∂ 1).IsBoundaryPoint p) {c : ℝ} (hc : 0 < c)
    (hd : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) g p (EuclideanSpace.single 0 1) = c) {O : Set N} (hO : O ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ O ∧ InjOn g U ∧ ∃ δ > 0, Icc (g p) (g p + δ) ⊆ g '' U := by
  have h0 := isBoundaryPoint_iff_coord.1 hp
  have h1 : param p 0 = p := h0 ▸ param_coord (mem_chart_source _ p)
  obtain ⟨R, hR, hR'⟩ := exists_coordRange_ball (mem_chart_source (EuclideanHalfSpace 1) p)
  have hsub : Icc 0 (R / 2) ⊆ coordRange p := fun t ht =>
    hR' t ht.1 (by rw [h0, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  have hl := left_mem_Icc.2 (half_pos hR).le
  have hγ : ContDiffOn ℝ ∞ (fun t => g (param p t)) (Icc 0 (R / 2)) := by
    have h := contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hs : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t := by
      rw [funext single_eq]
      fun_prop
    refine (h.comp hs.contDiffOn fun t ht => ?_).congr
      fun t _ => (congrArg g (extChartAt_symm_single p t)).symm
    rw [← coord_param (hsub ht), ← extChartAt_eq_single]
    exact (extChartAt (𝓡∂ 1) p).map_source (by simpa using param_mem_source (hsub ht))
  have hc' := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc (half_pos hR)) (by simp)
  have hd0 : derivWithin (fun t => g (param p t)) (Icc 0 (R / 2)) 0 = c :=
    hd ▸ ((hasDerivWithinAt_param ((hg p).mdifferentiableAt (by simp)) hp).mono
      Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc (half_pos hR) 0 hl)
  have hev : ∀ᶠ t in 𝓝[Icc 0 (R / 2)] 0, 0 < derivWithin (fun t => g (param p t))
      (Icc 0 (R / 2)) t ∧ param p t ∈ O := by
    refine ((hc' 0 hl).eventually_const_lt (hd0 ▸ hc)).and ?_
    exact ((continuousOn_param p).mono hsub 0 hl) (h1.symm ▸ hO)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hρ : 0 < min (r / 2) (R / 2) := lt_min (half_pos hr) (half_pos hR)
  have hI : Icc 0 (min (r / 2) (R / 2)) ⊆ Icc 0 (R / 2) := Icc_subset_Icc_right (min_le_right _ _)
  have hgood : ∀ t ∈ Icc 0 (min (r / 2) (R / 2)), 0 < derivWithin (fun t => g (param p t))
      (Icc 0 (R / 2)) t ∧ param p t ∈ O := fun t ht => hr' ⟨by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)], hI ht⟩
  have hm : StrictMonoOn (fun t => g (param p t)) (Icc 0 (min (r / 2) (R / 2))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hγ.continuousOn.mono hI) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le (min_le_right _ _)))]
    exact (hgood t (Ioo_subset_Icc_self ht)).1
  refine ⟨param p '' Icc 0 (min (r / 2) (R / 2)), ?_, image_subset_iff.2 fun t ht => (hgood t ht).2,
    ?_, g (param p (min (r / 2) (R / 2))) - g (param p 0),
    sub_pos.2 (hm (left_mem_Icc.2 hρ.le) (right_mem_Icc.2 hρ.le) hρ), ?_⟩
  · refine mem_of_superset ((isOpen_chart_inter p isOpen_Iio).mem_nhds
      ⟨mem_chart_source _ p, h0.trans_lt hρ⟩) fun q hq =>
        ⟨coord p q, ⟨coord_nonneg p q, hq.2.le⟩, param_coord hq.1⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hm.injOn hs ht hst]
  · rw [h1, add_sub_cancel, image_image]
    simpa only [h1] using intermediate_value_Icc hρ.le (hγ.continuousOn.mono hI)

end FloerAnalysis.OneManifold
