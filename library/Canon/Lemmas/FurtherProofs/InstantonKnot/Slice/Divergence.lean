/-
Smooth forms in a slice have no covariant divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# The covariant divergence and the slice

The first component of the deformation operator of a connection `A` is minus the adjoint of the
covariant derivative.  So a smooth imaginary form is in the slice through `A` if and only if this
component vanishes.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_inner_covForm`: the adjoint.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isCoclosed_iff`: the smooth forms in the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The first component of the deformation operator is smooth. -/
private theorem isSmooth_deformation_zero (hA : F.IsConnection A) (hb : F.forms.IsSmooth b) :
    F.IsSmooth fun x => F.deformation A b x 0 :=
  F.isParallel_values_proj.isSmooth (MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_deformation (hA.1.isSmoothAt x) (hb.isSmoothAt x))

/-- The first component of the deformation operator is imaginary. -/
theorem re_deformation_zero (hb : F.IsConnection b) (x : M) :
    (F.deformation A b x 0).re = 0 := by
  have h1 := F.isParallel_im.divergence (hb.1.isDiffAt x)
  have h2 : (fun y => mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (b y)) = b := by
    funext y
    ext i : 1
    exact (Quaternion.sub_re_self (b y i)).symm.trans (by simp [hb.2 y i])
  have h3 (i : Fin 4) : (⁅A x i, b x i⁆).re = 0 := by
    rw [Ring.lie_def, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  have h4 : (F.divergence b x).re = 0 := by
    rw [← h2, h1]
    rfl
  rw [deformation_apply_zero, Quaternion.re_add, h4, Fin.sum_univ_four]
  simp only [Quaternion.re_add, h3, add_zero]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The covariant divergence is minus the adjoint of the covariant derivative.** -/
theorem integral_inner_covForm (hA : F.IsConnection A) (hb : F.forms.IsSmooth b) {φ : M → ℍ[ℝ]}
    (hφ : F.IsSmooth φ) (hc : HasCompactSupport φ) :
    ∫ x, ⟪b x, F.covForm A φ x⟫ ∂T.volume = -∫ x, ⟪F.deformation A b x 0, φ x⟫ ∂T.volume := by
  have h1 := MetricBundle.integral_inner_divergence F.toMetricBundle hφ hb (.inl hc)
  have hs : F.IsSmooth fun x => ∑ i, ⁅A x i, b x i⁆ := F.isParallel_values_proj.isSmooth
    (F.isParallelPairing_formBracket.isSmooth hA.1 hb)
  have hd := isSmooth_deformation_zero hA hb
  have hi {s : M → ℍ[ℝ]} (hs : F.IsSmooth s) : Integrable (fun x => ⟪φ x, s x⟫) T.volume :=
    (hφ.contMDiff_inner hs).continuous.integrable_of_hasCompactSupport
      (hc.mono fun x hx h0 => hx (by simp [h0]))
  have h2 (x : M) : ⟪b x, F.covForm A φ x⟫ =
      ⟪F.gradient φ x, b x⟫ - ⟪φ x, ∑ i, ⁅A x i, b x i⁆⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covForm_apply, inner_add_right, real_inner_comm ⁅A x i, b x i⁆,
      PropertyP.inner_lie_left (hA.2 x i), sub_neg_eq_add, real_inner_comm (b x i)]
    rfl
  have h3 (x : M) : ⟪φ x, F.divergence b x⟫ =
      ⟪φ x, F.deformation A b x 0⟫ - ⟪φ x, ∑ i, ⁅A x i, b x i⁆⟫ := by
    rw [deformation_apply_zero, inner_add_right, add_sub_cancel_right]
  have h4 : Integrable (fun x => ⟪F.gradient φ x, b x⟫) T.volume :=
    ((MetricBundle.isSmooth_gradient hφ).contMDiff_inner hb).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx => by
        rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  simp only [h3] at h1
  rw [integral_sub (hi hd) (hi hs)] at h1
  simp only [h2, real_inner_comm (φ _)]
  rw [integral_sub h4 (hi hs)]
  linarith

/-- **The smooth forms in the slice** are the forms without covariant divergence. -/
theorem isCoclosed_iff (hA : F.IsConnection A) (hb : F.IsConnection b) :
    F.IsCoclosed A b ↔ ∀ x, F.deformation A b x 0 = 0 := by
  refine ⟨fun h => ?_, fun h φ hφ => ?_⟩
  · have hd := isSmooth_deformation_zero hA hb.1
    have h1 := MetricBundle.ae_eq_zero_of_integral_inner (F := F.toMetricBundle) isOpen_univ
      (((hd.continuous_norm.locallyIntegrable (μ := T.volume)).mono
        hd.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x => by simp)
          ).locallyIntegrableOn _) fun ψ hψ hc _ => ?_
    · have h2 : (fun x => ‖F.deformation A b x 0‖) =ᵐ[T.volume] fun _ => 0 := by
        filter_upwards [h1] with x hx
        rw [hx (mem_univ x), norm_zero]
      exact fun x => norm_eq_zero.1 (congrFun
        ((hd.continuous_norm.ae_eq_iff_eq T.volume continuous_const).1 h2) x)
    · have hψ' : F.IsSmooth fun x => (ψ x).im := F.isParallel_im.isSmooth hψ
      have hc' : HasCompactSupport fun x => (ψ x).im := hc.comp_left (g := Quaternion.im) rfl
      have h2 := h _ ⟨hψ', hc', fun _ => rfl⟩
      rw [integral_inner_covForm hA hb.1 hψ' hc', neg_eq_zero] at h2
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h2
      simp only [Quaternion.inner_def]
      simp [re_deformation_zero hb]
      ring
  · rw [integral_inner_covForm hA hb.1 hφ.isSmooth hφ.hasCompactSupport]
    simp [h]

end FurtherProofs.InstantonKnot.QuaternionBundle
