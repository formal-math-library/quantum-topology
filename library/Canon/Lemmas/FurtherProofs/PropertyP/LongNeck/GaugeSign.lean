/-
Gauge transformations with the values one and minus one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignPatterns
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection

/-!
# Signs as gauge transformations

Locally constant signs are gauge transformations which preserve all connections.  A connection whose
covariant derivative has a gap is preserved by no others.

## Main results

* `FurtherProofs.PropertyP.gaugeTransform_sign_smul`: signs preserve all connections.
* `FurtherProofs.PropertyP.HasGap.exists_signFunction`: nothing else preserves a connection with a
  gap.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : M → ℤˣ} {u : M → ℍ[ℝ]}

/-- Near each point the sign is constant. -/
private theorem eventuallyEq_sign_smul (hγ : Continuous γ) (u : M → ℍ[ℝ]) (x : M) :
    (fun y => ((γ y : ℤ) : ℝ) • u y) =ᶠ[𝓝 x] fun y => ((γ x : ℤ) : ℝ) • u y := by
  filter_upwards [hγ.continuousAt.preimage_mem_nhds ((isOpen_discrete {γ x}).mem_nhds rfl)]
    with y hy
  rw [show γ y = γ x from hy]

/-- **Signs preserve all connections.** -/
theorem gaugeTransform_sign_smul {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    (hγ : Continuous γ) (u : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) :
    gaugeTransform e (fun x => ((γ x : ℤ) : ℝ) • u x) A = gaugeTransform e u A := by
  funext i x
  rw [gaugeTransform_congr (eventuallyEq_sign_smul hγ u x)]
  rcases Int.units_eq_one_or (γ x) with h | h
  · simp [h]
  · have h1 : frameDeriv e i (fun y => -u y) x = -frameDeriv e i u x :=
      congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L (e i x)) (mfderiv_neg (f := u) (x := x))
    simp [h, gaugeTransform, h1]

variable [MulAction (Fin 2 → ℤˣ) M]

/-- Products of gauge transformations with signs. -/
theorem sign_smul_mem_gaugeGroup (hγ : γ ∈ signFunctions M) (hu : u ∈ gaugeGroup I pairTwist) :
    (fun x => ((γ x : ℤ) : ℝ) • u x) ∈ gaugeGroup I pairTwist := by
  refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
  · exact ((contDiff_const_smul ((γ x : ℤ) : ℝ)).comp_contMDiff hu.1 x).congr_of_eventuallyEq
      (eventuallyEq_sign_smul hγ.1 u x)
  · rw [norm_smul, hu.2.1, mul_one]
    rcases Int.units_eq_one_or (γ x) with h | h <;> simp [h]
  · show (((γ (g • x) : ℤ) : ℝ) • u (g • x)) * pairTwist g = _
    rw [hγ.2, smul_mul_assoc, hu.2.2, mul_smul_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A : Fin 4 → M → ℍ[ℝ]}

/-- **Gauge transformations which preserve a connection with a gap** are signs. -/
theorem HasGap.exists_signFunction {C : ℝ≥0} (h : HasGap (I := I) e pairTwist A C)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e pairTwist) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e (Fin 2 → ℤˣ) χ) (hu : u ∈ gaugeGroup I pairTwist)
    (huA : gaugeTransform e u A = A) :
    ∃ γ ∈ signFunctions M, ∀ x, u x = (((γ x : ℤ) : ℝ) : ℍ[ℝ]) := by
  have hut := isTwisted_of_mem_gaugeGroup ht hu
  have hd : ∀ i x, frameDeriv e i u x = u x * A i x - A i x * u x := fun i x => by
    have h1 := congrArg (u x * ·) (congrFun (congrFun huA i) x)
    simp only [gaugeTransform, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul] at h1
    exact eq_sub_of_add_eq' h1
  set φ : M → ℍ[ℝ] := fun x => (u x).im
  have hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ := imaginaryPart.contDiff.comp_contMDiff hu.1
  have hcov : covForm e A φ = 0 := funext fun x => by
    ext i : 1
    have h1 : frameDeriv e i φ x = (frameDeriv e i u x).im :=
      frameDeriv_clm_apply e i imaginaryPart (hu.1.mdifferentiableAt (by simp))
    have h2 : (u x * A i x - A i x * u x).re = 0 := by
      rw [Quaternion.re_sub, re_mul_comm, sub_self]
    have h3 : φ x = u x - ((u x).re : ℍ[ℝ]) := eq_sub_of_add_eq' (Quaternion.re_add_im (u x))
    rw [covForm_apply, h1, hd, eq_im h2, h3, Ring.lie_def, mul_sub, sub_mul,
      Quaternion.coe_commutes]
    show _ = (0 : ℍ[ℝ])
    abel
  have h0 := hχ.eLpNorm_le (f := φ) ⟨hφ, fun x => (norm_im_le _).trans (hu.2.1 x).le,
    fun x => rfl, hut.im ht.ne_zero, hcov ▸ MemLp.zero⟩ he h
  have := isOpenPosMeasure_frameVolume he
  rw [hcov, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff hφ.continuous.aestronglyMeasurable two_ne_zero] at h0
  have hφ0 := (hφ.continuous.ae_eq_iff_eq _ continuous_zero).1 h0
  have hre : ∀ x, u x = ((u x).re : ℍ[ℝ]) := fun x => by
    conv_lhs => rw [← Quaternion.re_add_im (u x), show (u x).im = 0 from congrFun hφ0 x, add_zero]
  have h1 : ∀ x, (u x).re = 1 ∨ (u x).re = -1 := fun x => by
    have h2 := sq_re_add_sq_norm_im (u x)
    rw [show (u x).im = 0 from congrFun hφ0 x, hu.2.1, norm_zero] at h2
    exact mul_self_eq_one_iff.1 (by linarith)
  have hc : Continuous fun x => (u x).re := realPart.continuous.comp hu.1.continuous
  refine ⟨fun x => if 0 < (u x).re then 1 else -1, ⟨?_, fun g x => ?_⟩, fun x => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 (fun x => ?_) |>.continuous
    rcases h1 x with hx | hx
    · filter_upwards [hc.continuousAt.eventually_const_lt (show 0 < (u x).re by simp [hx])]
        with y hy
      simp [hy, hx]
    · filter_upwards [hc.continuousAt.eventually_lt_const (show (u x).re < 0 by simp [hx])]
        with y hy
      simp [hy.not_gt, hx]
  · simp only [hut.re_smul ht.ne_zero g x]
  · rw [hre x]
    rcases h1 x with hx | hx
    · simp [hx]
    · simp [hx, one_pos.not_gt]

/-- **Gauge transformations between the same connections** differ by signs. -/
theorem HasGap.exists_sign_smul_eq {C : ℝ≥0} (h : HasGap (I := I) e pairTwist A C)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e pairTwist) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e (Fin 2 → ℤˣ) χ) (hu : u ∈ gaugeGroup I pairTwist) {v g : M → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup I pairTwist) (hg : g ∈ gaugeGroup I pairTwist)
    (hA : gaugeTransform e g (gaugeTransform e u A) = gaugeTransform e v A) :
    ∃ γ ∈ signFunctions M, ∀ x, u x * g x = ((γ x : ℤ) : ℝ) • v x := by
  have hug := mul_mem hu hg
  have hv' := inv_mem_gaugeGroup hv
  have h0 := ne_zero_of_mem_gaugeGroup hv
  obtain ⟨γ, hγ, h1⟩ := h.exists_signFunction he ht hχ (mul_mem hug hv') (by
    rw [gaugeTransform_mul (hug.1.mdifferentiable (by simp)) (hv'.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hug), gaugeTransform_mul (hu.1.mdifferentiable (by simp))
      (hg.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hu), hA,
      ← gaugeTransform_mul (hv.1.mdifferentiable (by simp)) (hv'.1.mdifferentiable (by simp)) h0,
      show (v * fun x => (v x)⁻¹) = 1 from funext fun x => mul_inv_cancel₀ (h0 x),
      gaugeTransform_one])
  refine ⟨γ, hγ, fun x => ?_⟩
  have h2 : u x * g x * (v x)⁻¹ = (((γ x : ℤ) : ℝ) : ℍ[ℝ]) := h1 x
  rw [← Quaternion.coe_mul_eq_smul, ← h2, inv_mul_cancel_right₀ (h0 x)]

end FurtherProofs.PropertyP
