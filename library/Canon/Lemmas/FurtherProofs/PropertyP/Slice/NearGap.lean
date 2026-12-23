/-
The covariant derivative of connections which are close in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap

/-!
# The gap at nearby connections

If the covariant derivative of a connection bounds twisted test functions in `L²`, then so do those
of the connections which are close to it in `L⁴`.

## Main results

* `FurtherProofs.PropertyP.norm_covForm_sub_le`: the difference of the covariant derivatives.
* `FurtherProofs.PropertyP.HasGap.of_near`: the gap at nearby connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A B : Fin 4 → M → ℍ[ℝ]} {C S δ : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The difference of two covariant derivatives. -/
theorem norm_covForm_sub_le (e : Fin 4 → (x : M) → TangentSpace I x) (A B : Fin 4 → M → ℍ[ℝ])
    (f : M → ℍ[ℝ]) (x : M) :
    ‖covForm e B f x - covForm e A f x‖ ≤ 2 * (‖toForm (B - A) x‖ * ‖f x‖) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h : ∀ i, (covForm e B f x - covForm e A f x) i = ⁅toForm (B - A) x i, f x⁆ := fun i => by
    rw [PiLp.sub_apply, covForm_apply, covForm_apply, add_sub_add_left_eq_sub]
    simp only [toForm_apply, Pi.sub_apply, Ring.lie_def, sub_mul, mul_sub]
    abel
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_lie_le _ _) 2).trans_eq ?_
  ring

/-- **The gap at nearby connections.** -/
theorem HasGap.of_near [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (h : HasGap (I := I) e q A C)
    (hS : IsSobolevPiece I e univ S) (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hδ : eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ δ)
    (hsmall : 4 * (δ * ((S + 1) * (C ^ 2 + 1))) ≤ 1) : HasGap (I := I) e q B (2 * C) :=
  fun f hf => by
  set μ := frameVolume e
  set β := toForm (B - A)
  set D := eLpNorm (covForm e A f) 2 μ
  have hβ : Continuous β :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((hB.sub hA) i).1.continuous)
  have hf' := hf.contMDiff.continuous
  have hA' := memLp_covForm he (fun i => (hA i).1.continuous) hf.contMDiff hf.hasCompactSupport 2
  have hB' := memLp_covForm he (fun i => (hB i).1.continuous) hf.contMDiff hf.hasCompactSupport 2
  have h1 : eLpNorm (covForm e B f - covForm e A f) 2 μ ≤ 2⁻¹ * D := by
    have h3 : eLpNorm (covForm e B f - covForm e A f) 2 μ ≤
        ENNReal.ofReal 2 * eLpNorm (fun x => ‖β x‖ * ‖f x‖) 2 μ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_covForm_sub_le e A B f x
    have h4 := eLpNorm_mul_le_two (μ := μ) hβ.enorm.measurable.aemeasurable
      hf'.enorm.measurable.aemeasurable
    rw [eLpNorm_enorm, eLpNorm_enorm] at h4
    have h5 : eLpNorm (fun x => ‖β x‖ * ‖f x‖) 2 μ = eLpNorm (fun x => ‖β x‖ₑ * ‖f x‖ₑ) 2 μ :=
      eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by simp)
    rw [h5, ENNReal.ofReal_ofNat] at h3
    refine h3.trans ((mul_le_mul' le_rfl (h4.trans
      (mul_le_mul' hδ (h.eLpNorm_four_le hS hA hf)))).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul' (ENNReal.le_inv_iff_mul_le.2 ?_) le_rfl
    have h6 : 2 * δ * ((S + 1) * (C ^ 2 + 1)) * 2 ≤ 1 := by
      refine le_of_eq_of_le ?_ hsmall
      ring
    have h7 := ENNReal.coe_le_coe.2 h6
    push_cast at h7 ⊢
    exact h7
  have h2 : D ≤ 2 * eLpNorm (covForm e B f) 2 μ := by
    have h3 := eLpNorm_sub_le hB'.1 (hB'.1.sub hA'.1) one_le_two
    rw [sub_sub_cancel] at h3
    have h4 : 2⁻¹ * D + 2⁻¹ * D ≤ eLpNorm (covForm e B f) 2 μ + 2⁻¹ * D := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h3.trans (add_le_add le_rfl h1)
    have h5 := (ENNReal.add_le_add_iff_right (by finiteness [hA'.2])).1 h4
    calc D = 2 * (2⁻¹ * D) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h5
  refine (h f hf).trans ((mul_le_mul' le_rfl h2).trans_eq ?_)
  push_cast
  ring

end FurtherProofs.PropertyP
