/-
The perturbed functional on a slice against the gradient and the curvature.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Function
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy

/-!
# The functional on a slice

The perturbed functional of a pair differs from the Chern-Simons functional of the connection by
half of the scalar product of the spinor with the gradient, up to a small multiple of the square of
the curvature.

## Main results

* `FurtherProofs.MonopoleKnot.isGradientOf_spinorPart`: half of the square of the spinor has the
  spinor as gradient.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_functional_sub_chernSimons_le`: the
  functional.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_curvature_le`: the curvature.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The spinor of a pair, as a pair. -/
def spinorPart {Y : Type*} (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y := (0, x.2)

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {x : MonopoleFloer.Field Y}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothMap_spinorPart : IsSmoothMap (spinorPart (Y := Y)) :=
  fun _ _ hz => ⟨contMDiff_const, hz.2⟩

variable [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (e x) in
/-- The square of a field is not negative. -/
theorem fieldInner_self_nonneg : 0 ≤ fieldInner e x x := integral_nonneg fun y => by
  simp only [← sq, real_inner_self_eq_norm_sq]
  positivity

variable [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- **The gradient of the square of the spinor.** -/
theorem isGradientOf_spinorPart :
    IsGradientOf e (fun x => (1 / 2) * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) spinorPart := by
  intro x h hx hh
  have h1 : Integrable (fun y => ‖x.2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hx.2.continuous.norm.pow 2)
  have h2 : Integrable (fun y => ‖h.2 y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hh.2.continuous.norm.pow 2)
  have h3 : Integrable (fun y => ⟪x.2 y, h.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hx.2.continuous.inner hh.2.continuous)
  have h4 (s : ℝ) : (1 / 2) * ∫ y, ‖(x + s • h).2 y‖ ^ 2 ∂frameVolume e =
      (1 / 2) * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e + s * ∫ y, ⟪x.2 y, h.2 y⟫ ∂frameVolume e +
        s ^ 2 * ((1 / 2) * ∫ y, ‖h.2 y‖ ^ 2 ∂frameVolume e) := by
    have h5 (y : Y) : ‖(x + s • h).2 y‖ ^ 2 =
        ‖x.2 y‖ ^ 2 + 2 * s * ⟪x.2 y, h.2 y⟫ + s ^ 2 * ‖h.2 y‖ ^ 2 := by
      show ‖x.2 y + s • h.2 y‖ ^ 2 = _
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h6 : Integrable (fun y => ‖x.2 y‖ ^ 2 + 2 * s * ⟪x.2 y, h.2 y⟫) (frameVolume e) :=
      h1.add (h3.const_mul _)
    simp only [h5]
    rw [integral_add h6 (h2.const_mul _), integral_add h1 (h3.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  have h5 : fieldInner e (spinorPart x) h = ∫ y, ⟪x.2 y, h.2 y⟫ ∂frameVolume e := by
    simp [fieldInner, spinorPart]
  rw [h5, funext h4]
  have h6 := (((hasDerivAt_id (0 : ℝ)).mul_const (∫ y, ⟪x.2 y, h.2 y⟫ ∂frameVolume e)).const_add
    ((1 / 2) * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      ((1 / 2) * ∫ y, ‖h.2 y‖ ^ 2 ∂frameVolume e))
  exact h6.congr_deriv (by simp)

omit [CompactSpace Y] in
/-- The spinor is orthogonal to the gauge orbit. -/
theorem fieldInner_spinorPart_orbitDirection (u : (x : Y) → TangentSpace (𝓡 3) x)
    (x : MonopoleFloer.Field Y) (f : Y → ℝ) :
    fieldInner e (spinorPart x) (orbitDirection he u x f) = 0 := by
  simp [fieldInner, spinorPart, orbitDirection, real_inner_smul_right, inner_spinorSMul_I]

end

namespace SliceDatum

variable (D : SliceDatum)

/-- **The functional and the connection.**  The functional of a pair is the Chern-Simons functional
of the connection plus half of the scalar product of the spinor with the gradient, up to small
terms. -/
theorem exists_abs_functional_sub_chernSimons_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x, IsSmoothField x →
      |D.functional x - chernSimonsDirac D.isLocalFrameOn D.field (x.1, 0) -
          (1 / 2) * fieldInner D.frame (spinorPart x)
            (gradient D.isLocalFrameOn D.field D.perturbation x)| ≤
        ε * ∫ y, ∑ k, starCurvature D.isLocalFrameOn D.field x.1 y k ^ 2 ∂frameVolume D.frame +
          C * (1 + ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := by
  obtain ⟨C, hC⟩ := D.exists_abs_functional_sub_le hε
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  refine ⟨|C| + 1 + B ^ 2, by positivity, fun x hx => ?_⟩
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  have hq : IsSmoothField (D.perturbation x) := isSmoothField_apply D.isTame.smooth hx
  have hs : IsSmoothField (spinorPart x) := ⟨contMDiff_const, hx.2⟩
  -- the functional without a perturbation
  have h1 : chernSimonsDirac he D.field x - chernSimonsDirac he D.field (x.1, 0) =
      (1 / 2) * ∫ y, ⟪x.2 y, diracOperator he D.field x.1 x.2 y⟫ ∂frameVolume D.frame := by
    have h0 : IsSmoothField (x.1, (0 : D.Slice → ℍ[ℝ])) := ⟨hx.1, contMDiff_const⟩
    rw [chernSimonsDirac_eq he D.field hx, chernSimonsDirac_eq he D.field h0,
      ← integral_sub (integrable_functionalDensity he D.field hdir hx)
        (integrable_functionalDensity he D.field hdir h0), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [functionalDensity, Pi.zero_apply, inner_zero_left]
    ring
  have h2 : fieldInner D.frame (spinorPart x) (gradient he D.field D.perturbation x) =
      ∫ y, ⟪x.2 y, diracOperator he D.field x.1 x.2 y⟫ ∂frameVolume D.frame +
        fieldInner D.frame (spinorPart x) (D.perturbation x) := by
    have h3 := fieldInner_add_right he hs (isSmoothField_gradient he hdir hx) hq
    rw [← gradient_eq_add he D.field D.perturbation x] at h3
    rw [h3]
    simp [fieldInner, spinorPart, gradient]
  have h3 : fieldNorm D.frame 0 (D.perturbation x) ^ 2 ≤ 2 * B ^ 2 * (1 + N) := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB x hx) 2).trans ?_
    rw [mul_pow, mul_comm 2 (B ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
  have h4 : fieldNorm D.frame 0 (spinorPart x) ^ 2 = N := by
    rw [fieldNorm_zero_sq]
    simp [spinorPart, N]
  have h5 (a : MonopoleFloer.Field D.Slice) (ha : IsSmoothField a)
      (h : fieldNorm D.frame 0 a ^ 2 = fieldNorm D.frame 0 (D.perturbation x) ^ 2) :
      fieldInner D.frame (spinorPart x) a ≤ (N + 2 * B ^ 2 * (1 + N)) / 2 := by
    refine (fieldInner_le_half_add he hs ha).trans ?_
    rw [h4, h]
    linarith
  have h6 := h5 _ hq rfl
  have h7 := h5 (-D.perturbation x) ⟨hq.1.neg, hq.2.neg⟩ (by simp [fieldNorm_zero_sq])
  have h8 : fieldInner D.frame (spinorPart x) (-D.perturbation x) =
      -fieldInner D.frame (spinorPart x) (D.perturbation x) := by
    simp [fieldInner, spinorPart, integral_neg]
  have h9 := hC x hx
  have h10 : C * (1 + N) ≤ |C| * (1 + N) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h11 : 0 ≤ B ^ 2 * N := by positivity
  rw [abs_le] at h9 ⊢
  rw [h2]
  constructor <;> nlinarith [sq_nonneg B]

/-- **The curvature** is bounded by the gradient. -/
theorem exists_curvature_le : ∃ C, 0 ≤ C ∧ ∀ x, IsSmoothField x →
    ∫ y, ∑ k, starCurvature D.isLocalFrameOn D.field x.1 y k ^ 2 ∂frameVolume D.frame ≤
      C * (1 + fieldInner D.frame (gradient D.isLocalFrameOn D.field D.perturbation x)
        (gradient D.isLocalFrameOn D.field D.perturbation x)) := by
  obtain ⟨B, hB⟩ := D.isTame.linear_bound
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨C, hC0, hC⟩ := exists_sliceEnergy_le_of_linear he D.field D.contMDiff_field
    D.field_ne_zero B
  refine ⟨4 * C, by positivity, fun x hx => ?_⟩
  have hq : IsSmoothField (D.perturbation x) := isSmoothField_apply D.isTame.smooth hx
  have hg : IsSmoothField (gradient he D.field D.perturbation x) :=
    isSmoothField_apply (isSmoothMap_gradient hdir D.isTame.smooth) hx
  have h1 := hC x (D.perturbation x) hx hq (hB x hx)
  have h2 : ∫ y, ∑ k, starCurvature he D.field x.1 y k ^ 2 ∂frameVolume D.frame ≤
      sliceEnergy he D.field x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      (integrable_sliceDensity he hdir hx) (ae_of_all _ fun y => ?_)
    exact le_add_of_nonneg_left (by positivity)
  have h3 := fieldNorm_zero_sq_le_fieldInner he hg
  have h4 : gradient he D.field (fun _ => D.perturbation x) x =
      gradient he D.field D.perturbation x := rfl
  rw [h4] at h1
  refine h2.trans (h1.trans ?_)
  rw [mul_comm 4 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hC0

end SliceDatum

end FurtherProofs.MonopoleKnot
