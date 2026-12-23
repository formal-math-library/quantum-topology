/-
Smooth positive densities in two charts.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The transformation law of a density

Two functions that present the same smooth positive density in two charts differ on the overlap by
the absolute value of the Jacobian determinant; on a second countable manifold the functions
determine the measure.

## Main results

* `FurtherTheory.BV.chartDensity_eq_mul_abs_det`
* `FurtherTheory.BV.measure_eq_of_chartDensity`
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set

noncomputable section

namespace FurtherTheory.BV

/-- Two continuous nonnegative functions with the same integral over every open part of an open set
agree on it. -/
theorem eq_of_forall_setLIntegral_eq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hf0 : ∀ z ∈ U, 0 ≤ f z) (hg0 : ∀ z ∈ U, 0 ≤ g z)
    (h : ∀ V, IsOpen V → V ⊆ U →
      ∫⁻ z in V, ENNReal.ofReal (f z) = ∫⁻ z in V, ENNReal.ofReal (g z))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ U) : f y = g y := by
  by_contra hne
  wlog hlt : f y < g y generalizing f g
  · exact this hg hf hg0 hf0 (fun V hV hVU => (h V hV hVU).symm) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨a, hfa, hag⟩ := exists_between hlt
  obtain ⟨b, hab, hbg⟩ := exists_between hag
  have ha0 : 0 ≤ a := (hf0 y hy).trans hfa.le
  have hnhds : ∀ᶠ z in 𝓝 y, z ∈ U ∧ f z ≤ a ∧ b ≤ g z :=
    (hU.eventually_mem hy).and
      (((hf.continuousAt (hU.mem_nhds hy)).eventually_le_const hfa).and
        ((hg.continuousAt (hU.mem_nhds hy)).eventually_const_le hbg))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ne_of_lt ?_ (h (Metric.ball y r) Metric.isOpen_ball fun z hz => (hball hz).1)
  calc ∫⁻ z in Metric.ball y r, ENNReal.ofReal (f z)
      ≤ ∫⁻ _ in Metric.ball y r, ENNReal.ofReal a := setLIntegral_mono measurable_const
        fun z hz => ENNReal.ofReal_le_ofReal (hball hz).2.1
    _ < ∫⁻ _ in Metric.ball y r, ENNReal.ofReal b := by
      rw [setLIntegral_const, setLIntegral_const]
      exact (ENNReal.mul_lt_mul_iff_left (Metric.measure_ball_pos volume y hr).ne'
        measure_ball_lt_top.ne).2 ((ENNReal.ofReal_lt_ofReal_iff (ha0.trans_lt hab)).2 hab)
    _ ≤ ∫⁻ z in Metric.ball y r, ENNReal.ofReal (g z) := setLIntegral_mono'
        measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal (hball hz).2.2

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {μ ν : Measure M}

/-- `ρ` presents `μ` in the chart at `x₀`. -/
def IsChartDensity (μ : Measure M) (x₀ : M) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ρ (extChartAt (𝓡 n) x₀).target ∧
    (∀ y ∈ (extChartAt (𝓡 n) x₀).target, 0 < ρ y) ∧
      μ.restrict (extChartAt (𝓡 n) x₀).source =
        Measure.map (extChartAt (𝓡 n) x₀).symm
          ((volume.restrict (extChartAt (𝓡 n) x₀).target).withDensity
            fun y => ENNReal.ofReal (ρ y))

/-- The measure of the part of an open set inside the source, in the chart. -/
theorem IsChartDensity.measure_image [BorelSpace M] {x₀ : M}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsChartDensity μ x₀ ρ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hst : s ⊆ (extChartAt (𝓡 n) x₀).target) :
    μ ((extChartAt (𝓡 n) x₀).symm '' s) = ∫⁻ y in s, ENNReal.ofReal (ρ y) := by
  set φ := extChartAt (𝓡 n) x₀ with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have himg : φ.symm '' s = φ.source ∩ φ ⁻¹' s := φ.symm_image_eq_source_inter_preimage hst
  have ho : IsOpen (φ.symm '' s) := himg ▸ isOpen_extChartAt_preimage' x₀ hs
  have hsub : φ.symm '' s ⊆ φ.source := himg ▸ inter_subset_left
  rw [← Measure.restrict_eq_self μ hsub, h.2.2, Measure.map_apply_of_aemeasurable
    (((continuousOn_extChartAt_symm x₀).aemeasurable hT.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)) ho.measurableSet]
  have hpre : (φ.symm ⁻¹' (φ.symm '' s) : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[(volume.restrict
      φ.target).withDensity fun y => ENNReal.ofReal (ρ y)] s := by
    refine Filter.eventuallyEq_set.2 ((ae_restrict_mem hT.measurableSet).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun y hy => ?_)
    constructor
    · rintro ⟨z, hz, hzy⟩
      rwa [← φ.right_inv hy, ← hzy, φ.right_inv (hst hz)]
    · exact fun hy' => ⟨y, hy', rfl⟩
  rw [measure_congr hpre, withDensity_apply _ hs.measurableSet, Measure.restrict_restrict
    hs.measurableSet, inter_eq_self_of_subset_left hst]

/-- **The change of coordinates multiplies a density by the absolute value of the Jacobian
determinant.** -/
theorem chartDensity_eq_mul_abs_det [BorelSpace M] [IsManifold (𝓡 n) ∞ M] {x₀ x₁ : M}
    {ρ₀ ρ₁ : EuclideanSpace ℝ (Fin n) → ℝ} (h₀ : IsChartDensity μ x₀ ρ₀)
    (h₁ : IsChartDensity μ x₁ ρ₁) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) x₁).target)
    (hy' : (extChartAt (𝓡 n) x₁).symm y ∈ (extChartAt (𝓡 n) x₀).source) :
    ρ₁ y = ρ₀ (extChartAt (𝓡 n) x₀ ((extChartAt (𝓡 n) x₁).symm y)) *
      |(fderiv ℝ (extChartAt (𝓡 n) x₀ ∘ (extChartAt (𝓡 n) x₁).symm) y).det| := by
  set φ₀ := extChartAt (𝓡 n) x₀ with hφ₀
  set φ₁ := extChartAt (𝓡 n) x₁ with hφ₁
  set τ := φ₀ ∘ φ₁.symm with hτ
  set U := φ₁.target ∩ φ₁.symm ⁻¹' φ₀.source with hUdef
  have hT : IsOpen φ₁.target := isOpen_extChartAt_target x₁
  have hU : IsOpen U := (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage hT
    (isOpen_extChartAt_source x₀)
  have hτs : ContDiffOn ℝ ∞ τ U :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp
      ((contMDiffOn_extChartAt_symm x₁).mono inter_subset_left) fun z hz => by
        rw [mem_preimage, ← extChartAt_source (𝓡 n) x₀]; exact hz.2)
  have hτd : ∀ z ∈ U, HasFDerivAt τ (fderiv ℝ τ z) z := fun z hz =>
    ((hτs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hτT : ∀ z ∈ U, τ z ∈ φ₀.target := fun z hz => φ₀.map_source hz.2
  have hτinj : InjOn τ U := fun a ha b hb hab => by
    rw [← φ₁.right_inv ha.1, ← φ₁.right_inv hb.1]
    exact congrArg φ₁ (φ₀.injOn ha.2 hb.2 hab)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z => |(fderiv ℝ τ z).det| * ρ₀ (τ z)
  have hg : ContinuousOn g U := by
    refine (continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hτs.continuousOn_fderiv_of_isOpen hU (by simp)))).mul ?_
    exact h₀.1.continuousOn.comp hτs.continuousOn hτT
  have hρ : ContinuousOn ρ₁ U := h₁.1.continuousOn.mono inter_subset_left
  have key : ∀ V, IsOpen V → V ⊆ U →
      ∫⁻ z in V, ENNReal.ofReal (ρ₁ z) = ∫⁻ z in V, ENNReal.ofReal (g z) := fun V hV hVU => by
    have e₁ := h₁.measure_image hV (hVU.trans inter_subset_left)
    have himg : φ₁.symm '' V = φ₀.symm '' (τ '' V) := by
      rw [image_image]
      exact image_congr fun z hz => (φ₀.left_inv (hVU hz).2).symm
    have hopen : IsOpen (τ '' V) := by
      have : τ '' V = φ₀.target ∩ φ₀.symm ⁻¹' (φ₁.symm '' V) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨hτT z (hVU hz), z, hz, (φ₀.left_inv (hVU hz).2).symm⟩
        · rintro w ⟨hw, z, hz, hzw⟩
          exact ⟨z, hz, (congrArg φ₀ hzw).trans (φ₀.right_inv hw)⟩
      rw [this]
      refine (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
        (isOpen_extChartAt_target x₀) ?_
      rw [φ₁.symm_image_eq_source_inter_preimage (hVU.trans inter_subset_left)]
      exact isOpen_extChartAt_preimage' x₁ hV
    rw [← e₁, himg, h₀.measure_image hopen (image_subset_iff.2 fun z hz => hτT z (hVU hz)),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hV.measurableSet
        (fun z hz => (hτd z (hVU hz)).hasFDerivWithinAt) (hτinj.mono hVU)]
    exact setLIntegral_congr_fun hV.measurableSet fun z _ =>
      (ENNReal.ofReal_mul (abs_nonneg _)).symm
  exact (eq_of_forall_setLIntegral_eq hU hρ hg (fun z hz => (h₁.2.1 z hz.1).le)
    (fun z hz => mul_nonneg (abs_nonneg _) (h₀.2.1 _ (hτT z hz)).le) key ⟨hy, hy'⟩).trans
      (mul_comm _ _)

/-- **The functions in the charts determine the measure.** -/
theorem measure_eq_of_chartDensity [SecondCountableTopology M]
    (ρ : M → EuclideanSpace ℝ (Fin n) → ℝ) (hμ : ∀ x, IsChartDensity μ x (ρ x))
    (hν : ∀ x, IsChartDensity ν x (ρ x)) : μ = ν := by
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : M => (extChartAt (𝓡 n) x).source) fun x => extChartAt_source_mem_nhds x
  rw [← Measure.restrict_univ (μ := μ), ← Measure.restrict_univ (μ := ν), ← hcover,
    Measure.restrict_biUnion_congr hT]
  exact fun x _ => (hμ x).2.2.trans (hν x).2.2.symm

end FurtherTheory.BV
