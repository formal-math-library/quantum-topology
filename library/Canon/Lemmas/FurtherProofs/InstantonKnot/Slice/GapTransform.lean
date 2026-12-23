/-
The gap of transforms and of nearby connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Transforms and nearby connections

The bound of test sections by the covariant derivative is the same for a connection and for its
transforms, and it holds for all connections which are uniformly close to one for which it does.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covForm_gaugeTransform`: the covariant derivative
  of a conjugate.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.gaugeTransform`: transforms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasGap.of_norm_sub_le`: nearby connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u φ : M → ℍ[ℝ]} {x : M}

/-- The covariant derivative of a conjugate. -/
theorem covForm_gaugeTransform (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) (hφ : F.IsDiffAt φ x)
    (i : Fin n) : F.covForm (F.gaugeTransform u A) (fun y => (u y)⁻¹ * φ y * u y) x i =
      (u x)⁻¹ * F.covForm A φ x i * u x := by
  have h1 := (isSmoothAt_inv hu h0).isDiffAt
  have h2 : ∀ a : ℍ[ℝ], u x * ((u x)⁻¹ * a) = a := mul_inv_cancel_left₀ h0
  rw [covForm_apply, covForm_apply, deriv_mul (isDiffAt_mul h1 hφ) hu.isDiffAt, deriv_mul h1 hφ,
    deriv_inv hu h0]
  simp only [gaugeTransform_apply, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h2,
    neg_mul]
  abel

/-- Conjugates of test sections are test sections. -/
theorem IsTest.conj (hφ : F.IsTest φ) (hu : u ∈ F.gaugeGroup) :
    F.IsTest fun x => (u x)⁻¹ * φ x * u x where
  isSmooth := isSmooth_mul (isSmooth_mul (inv_mem_gaugeGroup hu).1 hφ.isSmooth) hu.1
  hasCompactSupport := hφ.hasCompactSupport.mono fun x hx hx0 => hx (by simp [hx0])
  re_eq_zero x := by
    have h1 (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
      simp only [Quaternion.re_mul]
      ring
    rw [h1, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x), hφ.re_eq_zero]

/-- The difference of two covariant derivatives. -/
theorem norm_covForm_sub_le (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (φ : M → ℍ[ℝ]) (x : M) :
    ‖F.covForm B φ x - F.covForm A φ x‖ ≤ 2 * (‖B x - A x‖ * ‖φ x‖) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h (i : Fin n) : (F.covForm B φ x - F.covForm A φ x) i = ⁅(B x - A x) i, φ x⁆ := by
    rw [PiLp.sub_apply, covForm_apply, covForm_apply, add_sub_add_left_eq_sub, PiLp.sub_apply]
    simp only [Ring.lie_def, sub_mul, mul_sub]
    abel
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (PropertyP.Local.norm_lie_le _ _) 2).trans_eq ?_
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {C δ : ℝ≥0}

theorem HasGap.mono (h : F.HasGap A C) (hC : C ≤ δ) : F.HasGap A δ := fun φ hφ =>
  (h φ hφ).trans (mul_le_mul' (ENNReal.coe_le_coe.2 hC) le_rfl)

/-- **Transforms have the same gap.** -/
theorem HasGap.gaugeTransform (h : F.HasGap A C) (hu : u ∈ F.gaugeGroup) :
    F.HasGap (F.gaugeTransform u A) C := fun φ hφ => by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hψ := hφ.conj (inv_mem_gaugeGroup hu)
  set ψ : M → ℍ[ℝ] := fun x => ((u x)⁻¹)⁻¹ * φ x * (u x)⁻¹ with hψ'
  have h1 : (fun x => (u x)⁻¹ * ψ x * u x) = φ := funext fun x => by
    simp only [hψ', inv_inv, mul_assoc, inv_mul_cancel₀ (h0 x), mul_one,
      inv_mul_cancel_left₀ (h0 x)]
  have h2 (x : M) : ‖F.covForm (F.gaugeTransform u A) φ x‖ = ‖F.covForm A ψ x‖ := by
    rw [← h1, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [covForm_gaugeTransform (hu.1.isSmoothAt x) (h0 x) (hψ.isSmooth.isDiffAt x), norm_mul,
      norm_inv, hu.2, inv_one, one_mul, mul_one]
  have h3 (x : M) : ‖φ x‖ = ‖ψ x‖ := by
    simp only [hψ', norm_mul, norm_inv, hu.2, inv_one, one_mul, mul_one]
  rw [eLpNorm_congr_norm_ae (ae_of_all _ h2), eLpNorm_congr_norm_ae (ae_of_all _ h3)]
  exact h ψ hψ

variable [T2Space M] [BoundarylessManifold I M]

/-- Small changes of the covariant derivative do not close the gap. -/
theorem HasGap.of_eLpNorm_sub_le (h : F.HasGap A C)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hB : ∀ K : Set M, IsCompact K → MemLp B ∞ (T.volume.restrict K))
    (hAB : ∀ φ, F.IsTest φ → eLpNorm (F.covForm B φ - F.covForm A φ) 2 T.volume ≤
      2⁻¹ * eLpNorm (F.covForm A φ) 2 T.volume) : F.HasGap B (2 * C) := fun φ hφ => by
  have hA' := hφ.memLp_covForm hA 2
  have hB' := hφ.memLp_covForm hB 2
  set D := eLpNorm (F.covForm A φ) 2 T.volume
  have h1 : D ≤ 2 * eLpNorm (F.covForm B φ) 2 T.volume := by
    have h2 := eLpNorm_sub_le hB'.1 (hB'.1.sub hA'.1) one_le_two
    rw [sub_sub_cancel] at h2
    have h3 : 2⁻¹ * D + 2⁻¹ * D ≤ eLpNorm (F.covForm B φ) 2 T.volume + 2⁻¹ * D := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h2.trans (add_le_add le_rfl (hAB φ hφ))
    calc D = 2 * (2⁻¹ * D) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl ((ENNReal.add_le_add_iff_right (by finiteness [hA'.2])).1 h3)
  refine (h φ hφ).trans ((mul_le_mul' le_rfl h1).trans_eq ?_)
  push_cast
  ring

/-- **Nearby connections have a gap.** -/
theorem HasGap.of_norm_sub_le (h : F.HasGap A C)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hB : AEStronglyMeasurable B T.volume) (hδ : ∀ x, ‖B x - A x‖ ≤ δ) (hC : 4 * (C * δ) ≤ 1) :
    F.HasGap B (2 * C) := by
  refine h.of_eLpNorm_sub_le hA (fun K hK => ?_) fun φ hφ => ?_
  · have h1 : MemLp (B - A) ∞ (T.volume.restrict K) :=
      memLp_top_of_bound (hB.restrict.sub (hA K hK).1) δ (ae_of_all _ hδ)
    simpa using h1.add (hA K hK)
  · have h1 : eLpNorm (F.covForm B φ - F.covForm A φ) 2 T.volume ≤
        ENNReal.ofReal (2 * δ) * eLpNorm φ 2 T.volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
        rw [Pi.sub_apply, mul_assoc]
        exact (norm_covForm_sub_le A B φ x).trans (by gcongr; exact hδ x)) 2
    refine h1.trans ((mul_le_mul' le_rfl (h φ hφ)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul' (ENNReal.le_inv_iff_mul_le.2 ?_) le_rfl
    have h2 := ENNReal.coe_le_coe.2 (le_of_eq_of_le (by ring : 2 * δ * C * 2 = _) hC)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    simpa using h2

end FurtherProofs.InstantonKnot.QuaternionBundle
