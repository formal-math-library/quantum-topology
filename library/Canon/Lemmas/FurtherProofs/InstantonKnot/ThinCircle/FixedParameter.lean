/-
Families of connections with moving holonomies in the direction of a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.GaugeHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.NearHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily

/-!
# The parameter does not move

Consider a family of connections on a closed manifold whose holonomies around the circles of a flat
tube move at a non-zero speed.  A connection which is changed in the direction of a gauge
transformation keeps its holonomies to first order.  So if the changed connections stay near the
family at the parameters `s + h l`, then `l = 0`.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.parameter_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function whose absolute value does not change to first order in the direction `l` has the
derivative zero, or `l = 0`. -/
private theorem eq_zero_of_eventually_abs_le {c : ℝ → ℝ} {c' s l C K : ℝ} (hc : HasDerivAt c c' s)
    (hc' : c' ≠ 0) (h : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ e, |(|c (s + h * l)| - |c s|)| ≤ e + K * h ^ 2 ∧
      e ^ 2 ≤ C * h ^ 3) : l = 0 := by
  have h1 : HasDerivAt (fun h => c (s + h * l)) (c' * l) 0 := by
    have h2 : HasDerivAt (fun h : ℝ => s + h * l) l 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const l).const_add s
    exact HasDerivAt.comp (0 : ℝ) (h₂ := c) (by simpa using hc) h2
  have h2 : Tendsto (fun h => c (s + h * l)) (𝓝[>] 0) (𝓝 (c s)) := by
    simpa using h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ h : ℝ in 𝓝[>] 0, |c (s + h * l) - c s| = |(|c (s + h * l)| - |c s|)| := by
    rcases lt_trichotomy (c s) 0 with h0 | h0 | h0
    · filter_upwards [h2.eventually_lt_const h0] with h hh
      rw [abs_of_neg hh, abs_of_neg h0, neg_sub_neg, abs_sub_comm]
    · simp [h0]
    · filter_upwards [h2.eventually_const_lt h0] with h hh
      rw [abs_of_pos hh, abs_of_pos h0]
  have h4 : Tendsto (fun h : ℝ => |h⁻¹ * (c (s + h * l) - c s)|) (𝓝[>] 0) (𝓝 |c' * l|) := by
    have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun h hh => ne_of_gt hh)
    simpa using h5.abs
  have h5 : Tendsto (fun h : ℝ => √(|C| * h) + |K| * h) (𝓝[>] 0) (𝓝 0) := by
    have h6 : Continuous fun h : ℝ => √(|C| * h) + |K| * h := by fun_prop
    simpa using (h6.tendsto 0).mono_left nhdsWithin_le_nhds
  have h6 : |c' * l| ≤ 0 := by
    refine le_of_tendsto_of_tendsto h4 h5 ?_
    filter_upwards [h, h3, self_mem_nhdsWithin] with h ⟨e, he, he'⟩ h3 hh
    have hh : 0 < h := hh
    have h6 : h⁻¹ * e ≤ √(|C| * h) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ C * h ^ 3 := he'
        _ ≤ |C| * h ^ 3 := by gcongr; exact le_abs_self C
        _ = _ := by ring
    rw [abs_mul, abs_of_pos (inv_pos.2 hh), h3]
    calc _ ≤ h⁻¹ * (e + K * h ^ 2) := by gcongr
      _ = h⁻¹ * e + K * h := by field_simp
      _ ≤ _ := by gcongr; exact le_abs_self K
  exact (mul_eq_zero.1 (abs_eq_zero.1 (h6.antisymm (abs_nonneg _)))).resolve_left hc'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The parameter does not move.** -/
theorem FlatTube.parameter_eq_zero {T : ℝ → MetricFrame I M 4} {F : ∀ s, QuaternionBundle (T s)}
    {ℓ ρ : ℝ} {U : ∀ s, FlatTube (T s) ℓ 1 (-1) ρ} {B : ℝ → M → FormSpace} {c : ℝ → ℝ}
    {c' s l r r' K : ℝ} {η : M → ℍ[ℝ]} (hℓ : 0 < ℓ) (hr : 0 ≤ r) (hr' : r < r') (hρ : r' < ρ)
    (hB : ∀ s, (F s).IsConnection (B s)) (hη : (F s).IsSmooth η) (hη' : ∀ x, (η x).re = 0)
    (hBc : ∀ s, ∀ v ∈ tubeDomain r r', |((U s).holonomy (F s) (B s) ((U s).map v)).re| = |c s|)
    (hc : HasDerivAt c c' s) (hc' : c' ≠ 0)
    (h : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ X, (F (s + h * l)).IsConnection X ∧
      (∀ v ∈ tubeDomain r r',
        |((U (s + h * l)).holonomy (F (s + h * l)) X ((U (s + h * l)).map v)).re| =
          |((U s).holonomy (F s) (B s + h • (F s).covForm (B s) η) ((U s).map v)).re|) ∧
      ∃ g ∈ (F (s + h * l)).gaugeGroup,
        ∫ x in (U (s + h * l)).core r' \ (U (s + h * l)).core r,
          ‖(F (s + h * l)).gaugeTransform g X x - B (s + h * l) x‖ ^ 2 ∂(T (s + h * l)).volume ≤
            K * h ^ 3) : l = 0 := by
  obtain ⟨K', hK'⟩ := (U s).exists_abs_re_holonomy_sub_le (F := F s) (r := r) hℓ one_pos hρ (hB s)
    hη hη'
  set V := volume.real {y : EuclideanSpace ℝ (Fin 3) | r < ‖y‖ ∧ ‖y‖ < r'}
  have hV : 0 < V := by
    refine ENNReal.toReal_pos (IsOpen.measure_pos volume ((isOpen_lt continuous_const
      continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) ?_).ne' ?_
    · have h1 : ‖EuclideanSpace.single (0 : Fin 3) ((r + r') / 2)‖ = (r + r') / 2 := by
        rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      exact ⟨_, by rw [mem_ofPred_eq, h1]; linarith, by rw [mem_ofPred_eq, h1]; linarith⟩
    · exact ((measure_mono fun y hy => mem_closedBall_zero_iff.2 hy.2.le).trans_lt
        (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := r'))).ne
  refine eq_zero_of_eventually_abs_le (C := ℓ * K / V) (K := K') hc hc' ?_
  filter_upwards [h, Ioc_mem_nhdsGT one_pos] with h ⟨X, hX, hXB, g, hg, hle⟩ hh
  obtain ⟨v, hv, hv', h1⟩ := (U (s + h * l)).exists_norm_holonomy_sub_le hℓ one_pos hr hr' hρ
    (hX.gaugeTransform hg) (hB _) hle
  have hvr : v ∈ tubeDomain r r' := ⟨hv, hv'⟩
  have h2 := re_holonomy_eq_of_isGaugeEquivalentOn (U := U (s + h * l)) hr hρ.le
    (fun w _ => hX.1.isSmoothAt _) (QuaternionBundle.IsGaugeEquivalent.isGaugeEquivalentOn
      ⟨g, hg, rfl⟩ _) hvr
  have h3 := hK' _ ⟨QuaternionBundle.isSmooth_covForm (hB s).1 hη, fun x =>
    QuaternionBundle.re_covForm (B s) (hη.isDiffAt x) hη'⟩ (fun _ _ _ => rfl) h ⟨hh.1.le, hh.2⟩ v
      hv.le hv'.le
  refine ⟨‖(U (s + h * l)).holonomy (F (s + h * l)) ((F (s + h * l)).gaugeTransform g X)
    ((U (s + h * l)).map v) - (U (s + h * l)).holonomy (F (s + h * l)) (B (s + h * l))
      ((U (s + h * l)).map v)‖, ?_, ?_⟩
  · rw [← hBc _ v hvr, ← hBc s v hvr]
    have h4 := hXB v hvr
    rw [h2] at h4
    refine (abs_sub_le _ _ _).trans (add_le_add ((abs_abs_sub_abs_le _ _).trans ?_) (h4 ▸
      (abs_abs_sub_abs_le _ _).trans h3))
    rw [abs_sub_comm, ← Quaternion.re_sub]
    exact PropertyP.abs_re_le_norm _
  · rw [one_pow, one_mul] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hV, mul_comm]
    exact h1.trans_eq (by ring)

end FurtherProofs.InstantonKnot
