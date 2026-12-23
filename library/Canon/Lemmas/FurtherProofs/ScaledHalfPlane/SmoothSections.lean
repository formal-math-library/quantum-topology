/-
Smooth maps with integrable scaled jets are sections of the half plane with marked points.
-/
import Canon.Lemmas.FloerAnalysis.LP.PlaneDensity
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Area
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TestMaps
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth sections

Functions of the logarithm of the scale exhaust the half plane without the marked points, and
their scaled derivatives are as small as one likes.  So a smooth map with its scaled jet in `L⁴` is
a limit of test maps.

## Main results

* `ScaledHalfPlane.exists_cutoff`: the cut-off functions.
* `ScaledHalfPlane.exists_section`: smooth maps with scaled jets in `L⁴` are sections.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- Off the marked points the half plane without them is a neighbourhood in the half plane. -/
theorem nhdsWithin_sdiff {z : ℂ} (hz : z ∉ (X : Set ℂ)) :
    𝓝[upperHalf \ X] z = 𝓝[upperHalf] z :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
    (X.finite_toSet.isClosed.isOpen_compl.mem_nhds hz))

/-- A map that is continuous off the marked points is measurable. -/
theorem aestronglyMeasurable_of_continuousOn {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {f : ℂ → E}
    (hf : ContinuousOn f (upperHalf \ X)) : AEStronglyMeasurable f (volume.restrict upperHalf) := by
  rw [← restrict_upperHalf_diff X]
  exact hf.aestronglyMeasurable (measurableSet_upperHalf.diff X.finite_toSet.measurableSet)

theorem continuousOn_scale (hX : IsMarking X) : ContinuousOn (scale X) (upperHalf \ X) :=
  fun _ hz => (contDiffAt_scale hX.1 hz.2).continuousAt.continuousWithinAt

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}

/-- A map that is smooth off the marked points is smooth within the half plane there. -/
theorem contDiffWithinAt_of_sdiff {z : ℂ} (hf : ContDiffOn ℝ ∞ f (upperHalf \ X))
    (hz : z ∈ upperHalf \ X) : ContDiffWithinAt ℝ ∞ f upperHalf z :=
  (hf z hz).mono_of_mem_nhdsWithin (nhdsWithin_sdiff hz.2 ▸ self_mem_nhdsWithin)

theorem continuousOn_fderivWithin (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) :
    ContinuousOn (fderivWithin ℝ f upperHalf) (upperHalf \ X) := by
  refine (hf.continuousOn_fderivWithin (uniqueDiffOn_upperHalf.inter
    X.finite_toSet.isClosed.isOpen_compl) (by simp)).congr fun z hz => ?_
  exact fderivWithin_congr_set
    (nhdsWithin_eq_iff_eventuallyEq.1 (nhdsWithin_sdiff hz.2).symm)

end Smooth

/-- The scaled jet of a map that is smooth off the marked points is continuous there. -/
theorem continuousOn_jet (hX : IsMarking X) {v : ℂ → Fin d → ℂ}
    (hv : ContDiffOn ℝ ∞ v (upperHalf \ X)) : ContinuousOn (jet X v) (upperHalf \ X) := by
  have hs := continuousOn_scale hX
  have hd := continuousOn_fderivWithin hv
  exact hv.continuousOn.prodMk ((hs.smul (hd.clm_apply continuousOn_const)).prodMk
    (hs.smul (hd.clm_apply continuousOn_const)))

/-- The scaled jet of a map multiplied by a real function. -/
theorem jet_fun_smul {χ : ℂ → ℝ} {v : ℂ → Fin d → ℂ} {z : ℂ} (hz : z ∈ upperHalf)
    (hχ : DifferentiableWithinAt ℝ χ upperHalf z) (hv : DifferentiableWithinAt ℝ v upperHalf z) :
    jet X (fun z => χ z • v z) z = χ z • jet X v z +
      (0, (scale X z * fderivWithin ℝ χ upperHalf z 1) • v z,
        (scale X z * fderivWithin ℝ χ upperHalf z Complex.I) • v z) := by
  have h := fderivWithin_fun_smul (uniqueDiffOn_upperHalf z hz) hχ hv
  ext1
  · simp [jet]
  · ext1 <;> simp [jet, h, smul_add, smul_smul, mul_comm]

/-- Cut-off functions that exhaust the half plane without the marked points, with scaled derivatives
that tend to zero. -/
theorem exists_cutoff (hX : IsMarking X) : ∃ (χ : ℕ → ℂ → ℝ) (D : ℝ), 0 ≤ D ∧
    (∀ n, ∀ z ∉ X, ContDiffAt ℝ ∞ (χ n) z) ∧ (∀ n z, χ n z ∈ Icc (0 : ℝ) 1) ∧
    (∀ n, ∀ z ∉ X, scale X z * ‖fderiv ℝ (χ n) z‖ ≤ D / (n + 1)) ∧
    (∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1)) ∧
    ∀ n, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upperHalf \ X ∧
      ∀ z ∈ upperHalf \ X, z ∉ K → χ n z = 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := φ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((φ.contDiff (n := 1)).continuous_deriv le_rfl)
  have hn (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun n z => φ (Real.log (scale X z) / (n + 1)), D, (norm_nonneg _).trans (hD 0),
    fun n z hz => ?_, fun n z => ⟨φ.nonneg, φ.le_one⟩, fun n z hz => ?_, fun z => ?_, fun n => ?_⟩
  · exact φ.contDiff.contDiffAt.comp z
      (((contDiffAt_scale hX.1 hz).log (scale_pos hX.1 hz).ne').div_const _)
  · have hr := scale_pos hX.1 hz
    have h := ((φ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt z
      ((((contDiffAt_scale hX.1 hz).differentiableAt (by simp)).hasFDerivAt.log hr.ne').mul_const
        ((n : ℝ) + 1)⁻¹)
    change _ * ‖fderiv ℝ (φ ∘ fun z => Real.log (scale X z) * ((n : ℝ) + 1)⁻¹) z‖ ≤ _
    rw [h.fderiv, norm_smul, norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (hn n).le]
    calc _ = ‖deriv φ (Real.log (scale X z) * ((n : ℝ) + 1)⁻¹)‖ * ‖fderiv ℝ (scale X) z‖ /
        (n + 1) := by field_simp
      _ ≤ D * 1 / (n + 1) := by
        have := norm_fderiv_scale_le hX.1 hz
        gcongr
        · exact (norm_nonneg _).trans (hD 0)
        · exact hD _
      _ = _ := by rw [mul_one]
  · have h := φ.continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Real.log (scale X z))).div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    rwa [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h
  · refine ⟨_, isCompact_scale hX (Real.exp_pos (-(2 * (n + 1)))) (Real.exp (2 * (n + 1))),
      fun z hz => hz.1, fun z hz hzK => φ.zero_of_le_dist ?_⟩
    have hr := scale_pos hX.1 hz.2
    rw [dist_zero_right, norm_div, Real.norm_of_nonneg (hn n).le, Real.norm_eq_abs,
      le_div_iff₀ (hn n), le_abs]
    by_contra! h
    refine hzK ⟨hz, ?_, ?_⟩
    · rw [← Real.le_log_iff_exp_le hr]
      linarith [h.2]
    · rw [← Real.log_le_iff_le_exp hr]
      exact h.1.le

/-- A map that is smooth off the marked points, with the boundary values asked for and its scaled
jet in `L⁴`, is a section. -/
theorem exists_section (hX : IsMarking X) {v : ℂ → Fin d → ℂ}
    (hv : ContDiffOn ℝ ∞ v (upperHalf \ X)) (hF : ∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ F s)
    (hm : MemLp (jet X v) 4 (area X w)) :
    ∃ ξ : sections X w F, (ξ.1 : ℂ → _) =ᵐ[area X w] jet X v := by
  classical
  obtain ⟨χ, D, hD, hχ, hχ01, hχd, hχ1, hχK⟩ := exists_cutoff hX
  let u (n : ℕ) (z : ℂ) : Fin d → ℂ := if z ∈ X then 0 else χ n z • v z
  have hue (n : ℕ) (z : ℂ) (hz : z ∉ X) : u n =ᶠ[𝓝 z] fun z => χ n z • v z := by
    filter_upwards [X.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with y hy using if_neg hy
  have hu (n : ℕ) : IsTest X F (u n) := by
    obtain ⟨K, hK, hKX, hK0⟩ := hχK n
    have h0 (z : ℂ) (hz : z ∈ upperHalf) (hzK : z ∉ K) : u n z = 0 := by
      by_cases h : z ∈ X
      · exact if_pos h
      · exact (if_neg h).trans (by rw [hK0 z ⟨hz, h⟩ hzK, zero_smul])
    refine ⟨fun z hz => ?_, fun s => ?_, K, hK, hKX, h0⟩
    · by_cases h : z ∈ X
      · have hz0 : u n =ᶠ[𝓝[upperHalf] z] fun _ => 0 := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (hK.isClosed.isOpen_compl.mem_nhds fun hz => (hKX hz).2 h)] with y hy hyK
          exact h0 y hy hyK
        exact contDiffWithinAt_const.congr_of_eventuallyEq hz0 (if_pos h)
      · exact ((hχ n z h).contDiffWithinAt.smul (contDiffWithinAt_of_sdiff hv
          ⟨hz, h⟩)).congr_of_eventuallyEq ((hue n z h).filter_mono nhdsWithin_le_nhds) (if_neg h)
    · by_cases h : (s : ℂ) ∈ X
      · rw [show u n s = 0 from if_pos h]
        exact zero_mem _
      · rw [show u n s = χ n s • v s from if_neg h]
        exact (F s).smul_mem _ (hF s h)
  have hjet (n : ℕ) : ∀ z ∈ upperHalf \ X, jet X (u n) z - jet X v z =
      (χ n z - 1) • jet X v z + (0, (scale X z * fderivWithin ℝ (χ n) upperHalf z 1) • v z,
        (scale X z * fderivWithin ℝ (χ n) upperHalf z Complex.I) • v z) := fun z hz => by
    have h := jet_fun_smul (X := X) hz.1
      ((hχ n z hz.2).differentiableAt (by simp)).differentiableWithinAt
      ((contDiffWithinAt_of_sdiff hv hz).differentiableWithinAt (by simp))
    rw [sub_smul, one_smul, sub_add_eq_add_sub, ← h]
    simp only [jet, ((hue n z hz.2).filter_mono nhdsWithin_le_nhds).fderivWithin_eq
      (hue n z hz.2).eq_of_nhds, (hue n z hz.2).eq_of_nhds]
  have hle (n : ℕ) : ∀ z ∈ upperHalf \ X,
      ‖jet X (u n) z - jet X v z‖ ≤ (|χ n z - 1| + D / (n + 1)) * ‖jet X v z‖ := fun z hz => by
    have hb (e : ℂ) (he : ‖e‖ = 1) :
        ‖(scale X z * fderivWithin ℝ (χ n) upperHalf z e) • v z‖ ≤ D / (n + 1) * ‖jet X v z‖ := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (scale_pos hX.1 hz.2).le,
        ((hχ n z hz.2).differentiableAt (by simp)).fderivWithin (uniqueDiffOn_upperHalf z hz.1)]
      have h1 := (fderiv ℝ (χ n) z).le_opNorm e
      rw [he, mul_one] at h1
      exact mul_le_mul ((mul_le_mul_of_nonneg_left h1 (scale_pos hX.1 hz.2).le).trans
        (hχd n z hz.2)) (norm_fst_le (jet X v z)) (norm_nonneg _) (by positivity)
    rw [hjet n z hz, add_mul, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_add_le_of_le le_rfl (max_le (by simpa using by positivity)
      (max_le (hb 1 (by simp)) (hb Complex.I (by simp))))
  have hdm (n : ℕ) : AEStronglyMeasurable (fun z => jet X (u n) z - jet X v z) (area X w) :=
    ((aestronglyMeasurable_of_continuousOn (continuousOn_jet hX
      ((hu n).contDiffOn.mono sdiff_subset))).mono_ac (area_absolutelyContinuous X w)).sub hm.1
  have hdom (n : ℕ) : ∀ᵐ z ∂area X w,
      ‖jet X (u n) z - jet X v z‖ ≤ ‖((1 + D) • jet X v) z‖ := by
    filter_upwards [ae_mem_area X w] with z hz
    refine (hle n z hz).trans ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    · rw [abs_le]
      constructor <;> linarith [(hχ01 n z).1, (hχ01 n z).2]
    · exact div_le_self hD (by simp)
  have hlim := FloerAnalysis.LP.tendsto_eLpNorm_zero_of_dominated (p := 4) (by simp) (by simp) hdm
    (hm.const_smul (1 + D)) hdom (by
      filter_upwards [ae_mem_area X w] with z hz
      refine squeeze_zero_norm (fun n => hle n z hz) ?_
      have h1 := ((hχ1 z).sub_const 1).abs.add ((tendsto_const_nhds (x := D)).div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      simpa using h1.mul_const ‖jet X v z‖)
  have hun (n : ℕ) : MemLp (jet X (u n)) 4 (area X w) := by
    simpa [Pi.add_def] using ((hm.const_smul (1 + D)).of_le (hdm n) (hdom n)).add hm
  exact ⟨⟨hm.toLp _, mem_closure_of_tendsto (b := atTop)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hun _ hm).2 hlim)
    (.of_forall fun n => Submodule.subset_span ⟨u n, hu n, (hun n).coeFn_toLp⟩)⟩, hm.coeFn_toLp⟩

end ScaledHalfPlane

end
