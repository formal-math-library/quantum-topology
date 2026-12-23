/-
Extension of gauge transformations which fix a connection over an open set.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between

/-!
# Stabilisers

Parallel sections have constant norm on connected open sets.  So a gauge transformation over a
connected open set which fixes a connection extends to the whole manifold if it commutes at one
point with a parallel unit section of imaginary quaternions.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero`: the norm of a parallel
  section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gaugeTransform_eq_self`: the extension.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {O : Set M} {x y : M}

/-- **Parallel sections have constant norm** on connected open sets. -/
theorem MetricBundle.norm_eq_of_deriv_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : M → V}
    (hO : IsOpen O) (hOc : IsPreconnected O) (hf : ∀ x ∈ O, F.IsDiffAt f x)
    (h : ∀ x ∈ O, ∀ i, F.deriv i f x = 0) (hx : x ∈ O) (hy : y ∈ O) : ‖f x‖ = ‖f y‖ := by
  have h1 (z : M) (hz : z ∈ O) : mfderiv I 𝓘(ℝ) (fun z => ⟪f z, f z⟫) z = 0 := by
    refine ContinuousLinearMap.coe_injective
      (((T.isLocalFrameOn _).toBasisAt (T.mem_source_index z)).ext fun i => ?_)
    rw [IsLocalFrameOn.toBasisAt_coe, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 := frameDeriv_inner (i := j) (hf z hz) (hf z hz)
    rw [h z hz j, inner_zero_left, inner_zero_right, add_zero] at h2
    rw [map_smul]
    exact (congrArg (fun r : ℝ => T.turn (T.index z) z i j • r) h2).trans (smul_zero _)
  have h2 : ⟪f x, f x⟫ = ⟪f y, f y⟫ := eq_of_mfderiv_eq_zero_of_isPreconnected hO hOc
    (fun z hz => isDiffAt_trivial.1 (F.isParallelPairing_inner.isDiffAt (hf z hz) (hf z hz))) h1
    hx hy
  simp only [real_inner_self_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

private theorem norm_smul_add_smul_sq (a b : ℝ) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h0 : q.re = 0) :
    ‖a • 1 + b • q‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h1 : ⟪(1 : ℍ[ℝ]), q⟫ = 0 := by simp [Quaternion.inner_def, h0]
  rw [norm_add_sq_real, norm_smul, norm_smul, hq, inner_smul_left, inner_smul_right, h1]
  simp

/-- A quaternion which commutes with one that is not real is a combination of it and `1`. -/
theorem exists_eq_smul_add_smul {p q : ℍ[ℝ]} (hq : q.im ≠ 0) (h : p * q = q * p) :
    ∃ a b : ℝ, p = a • 1 + b • q := by
  have h1 : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 ≠ 0 := by
    simpa [Quaternion.normSq_def'] using Quaternion.normSq_ne_zero.2 hq
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h2 h3 h4
  set b := (p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK) / (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2)
    with hb
  rw [eq_div_iff h1] at hb
  refine ⟨p.re - b * q.re, b, ?_⟩
  ext
  · simp
  · refine mul_right_cancel₀ h1 ?_
    simp only [Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one, smul_eq_mul]
    linear_combination q.imJ / 2 * h4 - q.imK / 2 * h3 - q.imI * hb
  · refine mul_right_cancel₀ h1 ?_
    simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_one, smul_eq_mul]
    linear_combination q.imK / 2 * h2 - q.imI / 2 * h4 - q.imJ * hb
  · refine mul_right_cancel₀ h1 ?_
    simp only [Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_one, smul_eq_mul]
    linear_combination q.imI / 2 * h3 - q.imJ / 2 * h2 - q.imK * hb

namespace QuaternionBundle

variable [FiniteDimensional ℝ E] {F : QuaternionBundle T} {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {ξ w : M → ℍ[ℝ]}

/-- **The extension of a gauge transformation which fixes a connection** over a connected open
set. -/
theorem exists_gaugeTransform_eq_self (hB : F.IsConnection B) (hξ : F.IsSmooth ξ)
    (hξ1 : ∀ x, ‖ξ x‖ = 1) (hξ0 : ∀ x, (ξ x).re = 0) (hBξ : F.defect B B ξ = 0) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hw : ∀ x ∈ O, F.IsSmoothAt w x) (hw1 : ∀ x ∈ O, ‖w x‖ = 1)
    (hBw : ∀ x ∈ O, F.gaugeTransform w B x = B x) (hx : x ∈ O) (h : w x * ξ x = ξ x * w x) :
    ∃ g ∈ F.gaugeGroup, EqOn g w O ∧ F.gaugeTransform g B = B := by
  have h0 : (ξ x).im ≠ 0 := fun h0 => by
    have h1 := (ξ x).re_add_im
    rw [hξ0, h0, Quaternion.coe_zero, add_zero] at h1
    simpa [← h1] using hξ1 x
  obtain ⟨a, b, h1⟩ := exists_eq_smul_add_smul h0 h
  obtain ⟨g, hg⟩ : ∃ g : M → ℍ[ℝ], g = fun y => a • 1 + b • ξ y := ⟨_, rfl⟩
  have hs : F.IsSmooth g := hg ▸ (isSmooth_one.const_smul a).add (hξ.const_smul b)
  have hu : g ∈ F.gaugeGroup := by
    refine ⟨hs, fun y => (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_⟩
    rw [← hw1 x hx, h1, hg, norm_smul_add_smul_sq a b (hξ1 y) (hξ0 y),
      norm_smul_add_smul_sq a b (hξ1 x) (hξ0 x)]
  have hd (y : M) (i : Fin n) : (F.between hB hB).deriv i g y = 0 := by
    have h2 : (F.between hB hB).deriv i (fun _ => 1) y = 0 := by
      rw [deriv_between, defect_apply, deriv_one]
      simp
    have h3 : (F.between hB hB).deriv i ξ y = 0 := by rw [deriv_between, hBξ]; rfl
    have h4 : (F.between hB hB).IsDiffAt (fun _ => 1) y := (isSmooth_one (Q := F)).isDiffAt y
    have h5 : (F.between hB hB).IsDiffAt ξ y := hξ.isDiffAt y
    rw [hg, MetricBundle.deriv_add (h4.smul (mdifferentiableAt_const (c := a)))
      (h5.smul (mdifferentiableAt_const (c := b))), MetricBundle.deriv_const_smul h4,
      MetricBundle.deriv_const_smul h5, h2, h3, smul_zero, smul_zero, add_zero]
  refine ⟨g, hu, fun y hy => ?_, funext fun y => PiLp.ext fun i => ?_⟩
  · have h2 := MetricBundle.norm_eq_of_deriv_eq_zero (F := F.between hB hB)
      (f := fun y => w y - g y) hO hOc (fun z hz => (hw z hz).isDiffAt.sub (hs.isDiffAt z))
      (fun z hz i => ?_) hy hx
    · rw [hg, h1, sub_self, norm_zero, norm_eq_zero] at h2
      rw [hg]
      exact (sub_eq_zero.1 h2).symm
    · have h3 : (F.between hB hB).IsDiffAt w z := (hw z hz).isDiffAt
      have h4 : (F.between hB hB).IsDiffAt g z := hs.isDiffAt z
      have h5 : w z ≠ 0 := norm_ne_zero_iff.1 (by simp [hw1 z hz])
      have h6 := gaugeTransform_sub_apply (F := F) (A := B) (B := B) h5 i
      rw [hBw z hz, sub_self, eq_comm, mul_eq_zero, ← deriv_between hB hB] at h6
      rw [MetricBundle.deriv_sub h3 h4, h6.resolve_left (inv_ne_zero h5), hd, sub_zero]
  · rw [← sub_eq_zero, gaugeTransform_sub_apply (ne_zero_of_mem_gaugeGroup hu y),
      ← deriv_between hB hB, hd, mul_zero]

end QuaternionBundle

end FurtherProofs.InstantonKnot
