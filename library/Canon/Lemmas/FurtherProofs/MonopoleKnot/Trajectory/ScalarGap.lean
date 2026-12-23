/-
The gap of families of potentials on a closed framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Poincare
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GapEquation

/-!
# The gap of a family of potentials

On a closed connected manifold the square integral of a function is bounded by its energy, the
integral of `|df|² + ρ f²`, uniformly for bounded potentials `ρ ≥ 0` whose integrals are bounded
below.

## Main results

* `FurtherProofs.MonopoleKnot.exists_integral_sq_le_of_integral_eq_zero`: the inequality of
  Poincaré.
* `FurtherProofs.MonopoleKnot.exists_integral_sq_le_energy`: the gap.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (MetricBundle MetricFrame)
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {n : ℕ} {e : Fin n → (x : Y) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
include he

/-- **The inequality of Poincaré** for functions with mean value zero. -/
theorem exists_integral_sq_le_of_integral_eq_zero :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ f : Y → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∫ y, f y ∂frameVolume e = 0 →
      ∫ y, f y ^ 2 ∂frameVolume e ≤ P * ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set T := MetricFrame.ofFrame he
  set F := MetricBundle.trivial T ℝ
  have h1 : IsBoundedCutoff T.frame fun _ : Y => (1 : ℝ) :=
    MetricBundle.isBoundedCutoff_of_hasCompactSupport T contMDiff_const
      (HasCompactSupport.of_compactSpace _)
  have hone : MemLp (fun _ : Y => (1 : ℝ)) 2 T.volume := memLp_const 1
  set B : F.jets →L[ℝ] ℝ := innerSL ℝ hone.toLp ∘L F.jetValue
  have hB {J : F.jets} {f : Y → ℝ} (hJ : F.jetValue J =ᵐ[T.volume] f) :
      B J = ∫ y, f y ∂frameVolume e := by
    refine (inner_eq_integral_mul hone.coeFn_toLp hJ).2.trans ?_
    simp only [one_mul]
    rfl
  have hd (f : Y → ℝ) (y : Y) : ‖F.gradient f y‖ ^ 2 = ∑ i, frameDeriv e i f y ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2) (MetricBundle.deriv_trivial i f y)
  obtain ⟨C, hC⟩ := F.exists_norm_le h1 (HasCompactSupport.of_compactSpace _) B (fun J => by
    rw [MetricBundle.jetSmul_eq_self h1 (S := univ) (fun _ _ => .of_forall fun _ => rfl)
      (MetricBundle.mem_supportedJets.2 (ae_of_all _ fun x hx => absurd (mem_univ x) hx))]
    exact le_add_of_nonneg_right (norm_nonneg _)) fun J w hw hw0 hJ => by
      have := isOpenPosMeasure_frameVolume he
      obtain ⟨x⟩ := (inferInstance : Nonempty Y)
      have hc : F.IsSmooth fun _ => w x := MetricBundle.isSmooth_trivial.2 contMDiff_const
      have h2 : F.gradient (fun y => w y - w x) = 0 := by
        funext y
        ext i
        refine (MetricBundle.deriv_sub (hw.isSmooth.isDiffAt y) (hc.isDiffAt y)).trans ?_
        have h3 : F.deriv i w y = 0 := congrArg (fun a => a i) (congrFun hw0 y)
        have h4 : F.deriv i (fun _ => w x) y = 0 :=
          (MetricBundle.deriv_trivial i _ y).trans (frameDeriv_fun_const _ _ _ _)
        rw [h3, h4, sub_zero]
        rfl
      have h3 := ((hw.isSmooth.sub hc).isClopen_norm_sq_eq h2 0).eq_univ ⟨x, by simp⟩
      have h4 (y : Y) : w y = w x := by
        have h5 : y ∈ {y | ‖w y - w x‖ ^ 2 = 0} := h3 ▸ mem_univ y
        simpa [sub_eq_zero] using h5
      have h5 := hB hw.fst_ae_eq
      simp only [h4, integral_const, hJ, smul_eq_mul] at h5
      have h6 : (frameVolume e).real univ ≠ 0 :=
        (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
      funext y
      exact (h4 y).trans ((mul_eq_zero.1 h5.symm).resolve_left h6)
  refine ⟨C ^ 2, sq_nonneg _, fun f hf h0 => ?_⟩
  obtain ⟨J, hJ⟩ := (MetricBundle.isSmooth_trivial.2 hf : F.IsSmooth f).exists_isJet
    (HasCompactSupport.of_compactSpace f)
  have h2 := hC J
  rw [hB hJ.fst_ae_eq, h0, norm_zero, add_zero] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, norm_sq_eq_integral (f := F.jetValue J) hJ.fst_ae_eq,
    norm_sq_eq_integral (f := F.jetGradient J) hJ.snd_ae_eq] at h3
  simp only [Real.norm_eq_abs (f _), sq_abs] at h3
  exact h3.trans_eq (congrArg _ (integral_congr_ae (ae_of_all _ (hd f))))

/-- **The gap of a family of potentials.**  If the potentials are bounded and do not become small in
the mean, the functions are bounded by the energy. -/
theorem exists_integral_sq_le_energy (c C : ℝ) (hc : 0 < c) : ∃ K : ℝ, ∀ ρ : Y → ℝ, Continuous ρ →
    (∀ y, 0 ≤ ρ y ∧ ρ y ≤ C) → c ≤ ∫ y, ρ y ∂frameVolume e → ∀ f : Y → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∫ y, f y ^ 2 ∂frameVolume e ≤
        K * ∫ y, ∑ i, frameDeriv e i f y ^ 2 + ρ y * f y ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨P, hP, hle⟩ := exists_integral_sq_le_of_integral_eq_zero he
  set V := (frameVolume e).real univ
  have hV : 0 < V :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  refine ⟨2 * V / c + 2 * V * |C| * P / c + P, fun ρ hρ hρC hcρ f hf => ?_⟩
  set a := (∫ y, f y ∂frameVolume e) / V
  have hu : ContMDiff I 𝓘(ℝ) ∞ fun y => f y - a := hf.sub contMDiff_const
  have h0 : ∫ y, f y - a ∂frameVolume e = 0 := by
    rw [integral_sub (hi hf.continuous) (integrable_const a), integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hV.ne', sub_self]
  have hd (i : Fin n) : frameDeriv e i (fun y => f y - a) = frameDeriv e i f := funext fun y => by
    simp only [sub_eq_add_neg]
    rw [frameDeriv_fun_add e i (hf.mdifferentiable (by simp) y) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  have hfd : Continuous fun y => ∑ i, frameDeriv e i f y ^ 2 := continuous_finsetSum _ fun i _ =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous.pow 2
  have hρf : Continuous fun y => ρ y * f y ^ 2 := hρ.mul (hf.continuous.pow 2)
  have hu2 : Continuous fun y => (f y - a) ^ 2 := hu.continuous.pow 2
  have h1 := hle _ hu h0
  simp only [hd] at h1
  have h2 : ∫ y, f y ^ 2 ∂frameVolume e = V * a ^ 2 + ∫ y, (f y - a) ^ 2 ∂frameVolume e := by
    have h3 : ∫ y, f y ^ 2 ∂frameVolume e =
        ∫ y, (a ^ 2 + (f y - a) ^ 2 + 2 * a * (f y - a)) ∂frameVolume e :=
      integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [h3, integral_add ((integrable_const _).fun_add (hi hu2)) ((hi hu.continuous).const_mul _),
      integral_add (integrable_const _) (hi hu2), integral_const, integral_const_mul, h0,
      mul_zero, add_zero, smul_eq_mul]
  have h3 : c * a ^ 2 ≤ 2 * ∫ y, ρ y * f y ^ 2 ∂frameVolume e +
      2 * |C| * ∫ y, (f y - a) ^ 2 ∂frameVolume e := by
    refine (mul_le_mul_of_nonneg_right hcρ (sq_nonneg a)).trans ?_
    rw [← integral_mul_const, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi hρf).const_mul _) ((hi hu2).const_mul _)]
    refine integral_mono (hi (hρ.mul continuous_const)) (((hi hρf).const_mul _).add
      ((hi hu2).const_mul _)) fun y => ?_
    have h4 : ρ y * (f y - a) ^ 2 ≤ |C| * (f y - a) ^ 2 :=
      mul_le_mul_of_nonneg_right ((hρC y).2.trans (le_abs_self C)) (sq_nonneg _)
    have h5 : 0 ≤ ρ y * (2 * f y - a) ^ 2 := mul_nonneg (hρC y).1 (sq_nonneg _)
    show ρ y * a ^ 2 ≤ 2 * (ρ y * f y ^ 2) + 2 * |C| * (f y - a) ^ 2
    linarith
  rw [integral_add (hi hfd) (hi hρf), h2]
  set D := ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e
  set R := ∫ y, ρ y * f y ^ 2 ∂frameVolume e
  have hD : 0 ≤ D := integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR : 0 ≤ R := integral_nonneg fun y => mul_nonneg (hρC y).1 (sq_nonneg _)
  have h4 : a ^ 2 ≤ (2 * R + 2 * |C| * (P * D)) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    refine h3.trans (by gcongr)
  calc V * a ^ 2 + ∫ y, (f y - a) ^ 2 ∂frameVolume e
      ≤ V * ((2 * R + 2 * |C| * (P * D)) / c) + P * D := by gcongr
    _ = 2 * V / c * R + (2 * V * |C| * P / c + P) * D := by ring
    _ ≤ (2 * V / c + 2 * V * |C| * P / c + P) * (D + R) := by
      have h5 : 0 ≤ 2 * V / c * D := by positivity
      have h6 : 0 ≤ (2 * V * |C| * P / c + P) * R := by positivity
      linarith

end FurtherProofs.MonopoleKnot
