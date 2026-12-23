/-
Holonomies of near connections around the circles of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellCurvature

/-!
# Near connections have near holonomies

Connections which are near in the square mean on a flat tube have near holonomies around one of the
circles parallel to the axis.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_norm_holonomy_sub_le`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The inequality of Cauchy and Schwarz on an interval. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ s in (0 : ℝ)..ℓ, f s) ^ 2 ≤ ℓ * ∫ s in (0 : ℝ)..ℓ, f s ^ 2 := by
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..ℓ, (ℓ * f s - ∫ s in (0 : ℝ)..ℓ, f s) ^ 2 :=
    intervalIntegral.integral_nonneg hℓ.le fun s _ => sq_nonneg _
  set m := ∫ s in (0 : ℝ)..ℓ, f s
  have h2 : ∫ s in (0 : ℝ)..ℓ, (ℓ * f s - m) ^ 2 =
      ℓ ^ 2 * (∫ s in (0 : ℝ)..ℓ, f s ^ 2) - ℓ * m ^ 2 := by
    have h3 (s : ℝ) : (ℓ * f s - m) ^ 2 = ℓ ^ 2 * f s ^ 2 - (2 * ℓ * m * f s - m ^ 2) := by ring
    simp only [h3]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h4 : 0 ≤ ℓ * (ℓ * (∫ s in (0 : ℝ)..ℓ, f s ^ 2) - m ^ 2) := by
    rw [h2] at h1
    linarith
  linarith [nonneg_of_mul_nonneg_right h4 hℓ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Near connections have near holonomies** around one of the circles of a flat tube. -/
theorem FlatTube.exists_norm_holonomy_sub_le {T : MetricFrame I M 4} {ℓ c ρ r r₀ ε : ℝ}
    (U : FlatTube T ℓ c (-1) ρ) {F : QuaternionBundle T} {A B : M → PropertyP.FormSpace}
    (hℓ : 0 < ℓ) (hc : 0 < c) (hr : 0 ≤ r) (hr₀ : r < r₀) (hρ : r₀ < ρ) (hA : F.IsConnection A)
    (hB : F.IsConnection B)
    (h : ∫ x in U.core r₀ \ U.core r, ‖A x - B x‖ ^ 2 ∂T.volume ≤ ε) :
    ∃ v : ℝ × EuclideanSpace ℝ (Fin 3), r < ‖v.2‖ ∧ ‖v.2‖ < r₀ ∧
      c ^ 2 * volume.real {y : EuclideanSpace ℝ (Fin 3) | r < ‖y‖ ∧ ‖y‖ < r₀} *
        ‖U.holonomy F A (U.map v) - U.holonomy F B (U.map v)‖ ^ 2 ≤ ℓ * ε := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) := {y | r < ‖y‖ ∧ ‖y‖ < r₀}
  have hf : Continuous fun x => ‖A x - B x‖ := (hA.1.sub hB.1).continuous_norm
  obtain ⟨g, -, -, -, hg, hi⟩ := U.exists_integral_slices (r := r) (R := r₀) hℓ hc (by linarith) hρ
    (hf.pow 2) fun x => sq_nonneg _
  obtain ⟨hi, h1⟩ := hi 0 ℓ hℓ.le
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSn : S.Nonempty := by
    have h2 : ‖EuclideanSpace.single (0 : Fin 3) ((r + r₀) / 2)‖ = (r + r₀) / 2 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    exact ⟨_, by rw [h2]; linarith, by rw [h2]; linarith⟩
  have hS : volume S ≠ ⊤ := ((measure_mono fun y hy => by simpa using hy.2.le).trans_lt
    (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := r₀))).ne
  have hS0 : volume S ≠ 0 := (hSo.measure_pos volume hSn).ne'
  have hv0 : 0 < volume.real S := ENNReal.toReal_pos hS0 hS
  -- one of the circles has at most the mean of the integrals
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  obtain ⟨y, hy, h2⟩ := exists_le_setAverage hS0 hS hi.integral_prod_right
  rw [setAverage_eq, ← integral_prod_symm _ hi, h1, hg, smul_eq_mul, ← div_eq_inv_mul,
    le_div_iff₀ hv0, integral_const_mul, ← intervalIntegral.integral_of_le hℓ.le] at h2
  have hv : ((0 : ℝ), y) ∈ tubeDomain (-1) ρ := ⟨by linarith [hy.1], hy.2.trans hρ⟩
  have h3 : ∫ x in U.map '' tubeDomain r r₀, ‖A x - B x‖ ^ 2 ∂T.volume ≤ ε := by
    refine (setIntegral_mono_set ((hf.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn (.of_forall fun x => sq_nonneg _)
      (LE.le.eventuallyLE ?_)).trans h
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem _ hv.2.le, fun ⟨w, hw, h⟩ => hv.1.not_ge ?_⟩
    have hw' : ‖w.2‖ ≤ r := hw
    rw [← ((U.map_eq_iff ⟨by linarith [norm_nonneg w.2], by linarith⟩
      ⟨by linarith [hv.1], hv.2.trans hρ⟩).1 h).1]
    exact hw
  -- the holonomies around this circle
  have h4 := U.norm_read_mul_holonomy_sub_le hc.le hℓ.le hv hA hB
    (QuaternionBundle.isSmooth_one (Q := F))
  have h5 (x : M) : F.defect A B (fun _ => 1) x = A x - B x := PiLp.ext fun i => by
    have h6 : F.deriv i (fun _ => 1) x = 0 := QuaternionBundle.deriv_one
    simp [QuaternionBundle.defect_apply, h6]
  have h6 : F.read U.gauge (fun _ => 1) (U.map (0, y)) = 1 := F.turn_one _ _
  simp only [h5, h6, one_mul, mul_one, zero_add] at h4
  let q (s : ℝ) : ℝ := ‖A (U.map (s, y)) - B (U.map (s, y))‖
  have hq : Continuous q := hf.comp (by simpa using (U.contMDiff_circle hv).continuous)
  refine ⟨(0, y), hy.1, hy.2, ?_⟩
  rw [norm_sub_rev]
  calc _ ≤ c ^ 2 * volume.real S * (c * ∫ s in (0 : ℝ)..ℓ, q s) ^ 2 := by gcongr
    _ ≤ c ^ 2 * volume.real S * (c ^ 2 * (ℓ * ∫ s in (0 : ℝ)..ℓ, q s ^ 2)) := by
      rw [mul_pow]
      gcongr
      exact sq_intervalIntegral_le hq hℓ
    _ = ℓ * (c ^ 4 * (∫ s in (0 : ℝ)..ℓ, q s ^ 2) * volume.real S) := by ring
    _ ≤ ℓ * ε := mul_le_mul_of_nonneg_left (h2.trans h3) hℓ.le

end FurtherProofs.InstantonKnot
