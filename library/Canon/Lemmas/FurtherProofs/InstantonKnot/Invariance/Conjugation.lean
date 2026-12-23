/-
Gauge transformations as maps of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation

/-!
# Conjugation by gauge transformations

Gauge transformations act on differences of connections by conjugation.

## Main definition

* `FurtherProofs.InstantonKnot.conjugate u`: conjugation of one-forms with imaginary values.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_gaugeTransform_zero`: the gauge fixing
  at a transform.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isJetField_conjugate`: conjugation acts on
  one-forms of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Conjugation of the one-forms with imaginary values at a point. -/
def conjugate {M : Type*} (u : M → ℍ[ℝ]) (x : M) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L twistForm u x ∘L toForm.toContinuousLinearMap

theorem toForm_conjugate {M : Type*} (u : M → ℍ[ℝ]) (x : M) (a : ImaginaryForm 4) :
    toForm (conjugate u x a) = twistForm u x (toForm a) :=
  toForm_imaginaryPart fun i => by
    show (u x * toForm a i * (u x)⁻¹).re = 0
    rcases eq_or_ne (u x) 0 with h | h
    · simp [h]
    · rw [PropertyP.re_mul_comm, ← mul_assoc, inv_mul_cancel₀ h, one_mul, re_toForm]

namespace QuaternionBundle

/-- The length of a one-form is bounded by those of its components. -/
private theorem norm_le_two_mul {V : Type*} [NormedAddCommGroup V] {a : PiLp 2 fun _ : Fin 4 => V}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖a i‖ ≤ c) : ‖a‖ ≤ 2 * c := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Conjugation as a product. -/
private theorem twistForm_eq {M : Type*} (u : M → ℍ[ℝ]) (a : M → FormSpace) (x : M) :
    twistForm u x (a x) = (mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u x)
      ((mapForm 4 ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u x)⁻¹ (a x)) := by
  ext i : 1
  exact mul_assoc _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {a : M → FormSpace} {u : M → ℍ[ℝ]} {x : M}

/-- Conjugates of smooth one-forms. -/
theorem isSmooth_twistForm (hu : u ∈ F.gaugeGroup) (ha : F.forms.IsSmooth a) :
    F.forms.IsSmooth fun x => twistForm u x (a x) := by
  simp only [twistForm_eq]
  exact F.isParallelPairing_mul.forms.isSmooth hu.1
    (F.isParallelPairing_mul.flip.forms.isSmooth (inv_mem_gaugeGroup hu).1 ha)

/-- **The derivatives of a conjugate.** -/
theorem forms_deriv_twistForm (hu : u ∈ F.gaugeGroup) (ha : F.forms.IsDiffAt a x) (k i : Fin 4) :
    F.forms.deriv k (fun y => twistForm u y (a y)) x i = u x * F.forms.deriv k a x i * (u x)⁻¹ +
      ⁅F.deriv k u x * (u x)⁻¹, twistForm u x (a x) i⁆ := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hb : F.forms.IsDiffAt (fun y => twistForm u y (a y)) x := by
    simp only [twistForm_eq]
    exact F.isParallelPairing_mul.forms.isDiffAt (hu.1.isDiffAt x)
      (F.isParallelPairing_mul.flip.forms.isDiffAt ((inv_mem_gaugeGroup hu).1.isDiffAt x) ha)
  have h1 := F.isParallelPairing_mul.forms.deriv (hu.1.isDiffAt x) ha k
  have h2 := F.isParallelPairing_mul.flip.forms.deriv (hu.1.isDiffAt x) hb k
  have h3 : (fun y => (mapForm 4 ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u y) (twistForm u y (a y))) =
      fun y => (mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u y) (a y) := by
    funext y
    ext i : 1
    show u y * a y i * (u y)⁻¹ * u y = u y * a y i
    rw [mul_assoc, inv_mul_cancel₀ (h0 y), mul_one]
  rw [h3, h1] at h2
  have h4 : F.deriv k u x * a x i + u x * F.forms.deriv k a x i =
      twistForm u x (a x) i * F.deriv k u x +
        F.forms.deriv k (fun y => twistForm u y (a y)) x i * u x :=
    congrArg (fun p : FormSpace => p i) h2
  have h5 : F.forms.deriv k (fun y => twistForm u y (a y)) x i =
      (F.deriv k u x * a x i + u x * F.forms.deriv k a x i -
        twistForm u x (a x) i * F.deriv k u x) * (u x)⁻¹ := by
    rw [h4, add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ (h0 x), mul_one]
  rw [h5, Ring.lie_def, twistForm_apply]
  have h6 (p : ℍ[ℝ]) : (u x)⁻¹ * (u x * p) = p := by
    rw [← mul_assoc, inv_mul_cancel₀ (h0 x), one_mul]
  simp only [mul_assoc, h6, add_mul, sub_mul]
  abel

omit [FiniteDimensional ℝ E] in
/-- The transform of a connection by the inverse of a section. -/
theorem gaugeTransform_inv_apply (hu : u ∈ F.gaugeGroup) (A : M → FormSpace) (x : M) (i : Fin 4) :
    F.gaugeTransform (fun y => (u y)⁻¹) A x i =
      u x * A x i * (u x)⁻¹ - F.deriv i u x * (u x)⁻¹ := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have h1 := F.deriv_mul (hu.1.isDiffAt x) ((inv_mem_gaugeGroup hu).1.isDiffAt x) (i := i)
  have h2 : (fun y => u y * (u y)⁻¹) = fun _ => 1 := funext fun y => mul_inv_cancel₀ (h0 y)
  rw [h2, deriv_one] at h1
  rw [gaugeTransform_apply, inv_inv, eq_neg_of_add_eq_zero_right h1.symm, sub_eq_add_neg]

/-- **The gauge fixing at a transform.** -/
theorem deformation_gaugeTransform_zero (hu : u ∈ F.gaugeGroup) (A : M → FormSpace)
    (ha : F.forms.IsDiffAt a x) :
    F.deformation (F.gaugeTransform (fun y => (u y)⁻¹) A) (fun y => twistForm u y (a y)) x 0 =
      u x * F.deformation A a x 0 * (u x)⁻¹ := by
  have h0 := ne_zero_of_mem_gaugeGroup hu x
  have h1 (p : ℍ[ℝ]) : (u x)⁻¹ * (u x * p) = p := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  simp only [deformation_apply_zero, MetricBundle.divergence, forms_deriv_twistForm hu ha,
    gaugeTransform_inv_apply hu, twistForm_apply, Ring.lie_def, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_mul, mul_sub, mul_add, add_mul, mul_assoc, h1]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Conjugation acts on sections of class `L²_1` if the gauge transformation has bounded
derivatives. -/
private theorem isJetField_twistForm (hu : u ∈ F.gaugeGroup) {C : ℝ≥0}
    (hC : ∀ x i, ‖F.deriv i u x‖ ≤ C) :
    MetricBundle.IsJetField F.forms F.forms (twistForm u) (2 * (1 + 4 * C)) := by
  have hn (x : M) := PropertyP.norm_twistForm_apply (hu.2 x)
  have h1 : (1 : ℝ≥0) ≤ 2 * (1 + 4 * C) := by
    rw [mul_add, mul_one]
    exact le_add_right one_le_two
  refine ⟨?_, h1, isSmooth_twistForm hu, fun x => ?_, fun {a} x ha => ?_⟩
  · refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply]
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 h1)
  · refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_).trans h1
    rw [hn, one_mul]
  · have h2 (k : Fin 4) : ‖F.forms.deriv k (fun y => twistForm u y (a y)) x‖ ≤
        ‖F.forms.gradient a x‖ + 4 * C * ‖a x‖ := by
      have h3 : F.forms.deriv k (fun y => twistForm u y (a y)) x =
          twistForm u x (F.forms.deriv k a x) + WithLp.toLp 2 fun i =>
            ⁅F.deriv k u x * (u x)⁻¹, twistForm u x (a x) i⁆ := by
        ext i : 1
        exact forms_deriv_twistForm hu (ha.isDiffAt x) k i
      have h4 : ‖(WithLp.toLp 2 fun i => ⁅F.deriv k u x * (u x)⁻¹, twistForm u x (a x) i⁆ :
          FormSpace)‖ ≤ 2 * (2 * C * ‖a x‖) := by
        refine norm_le_two_mul (by positivity) fun i => ?_
        have h5 : ‖F.deriv k u x * (u x)⁻¹‖ ≤ C := by
          rw [norm_mul, norm_inv, hu.2, inv_one, mul_one]
          exact hC x k
        have h6 := (PiLp.norm_apply_le (twistForm u x (a x)) i).trans_eq (hn x _)
        rw [PiLp.toLp_apply, Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul _ (twistForm u x (a x) i), norm_mul (twistForm u x (a x) i)]
        nlinarith [mul_le_mul h5 h6 (norm_nonneg _) C.coe_nonneg]
      rw [h3]
      refine (norm_add_le _ _).trans (add_le_add ?_ (h4.trans_eq (by ring)))
      rw [hn]
      exact PiLp.norm_apply_le (F.forms.gradient a x) k
    refine (norm_le_two_mul (by positivity) h2).trans ?_
    push_cast
    nlinarith [norm_nonneg (F.forms.gradient a x), norm_nonneg (a x), C.coe_nonneg,
      mul_nonneg C.coe_nonneg (norm_nonneg (F.forms.gradient a x))]

/-- **Conjugation acts on one-forms of class `L²_1`** with imaginary values. -/
theorem isJetField_conjugate (hu : u ∈ F.gaugeGroup) {C : ℝ≥0} (hC : ∀ x i, ‖F.deriv i u x‖ ≤ C) :
    MetricBundle.IsJetField F.imaginaryForms F.imaginaryForms (conjugate u) (2 * (1 + 4 * C)) := by
  have h := isJetField_twistForm hu hC
  have hn (w : M → ImaginaryForm 4) (x : M) : ‖F.imaginaryForms.gradient w x‖ =
      ‖F.forms.gradient (fun y => toForm (w y)) x‖ :=
    MetricBundle.norm_gradient_restrict F.isInvariant_imaginary.forms w x
  refine ⟨h.volume_le, h.one_le, fun {w} hw => ?_, fun x => ?_, fun {w} x hw => ?_⟩
  · exact isParallel_imaginaryPart.isSmooth (h.isSmooth (isParallel_toForm.isSmooth hw))
  · refine ContinuousLinearMap.opNorm_le_bound _ (2 * (1 + 4 * C) : ℝ≥0).coe_nonneg fun a => ?_
    rw [← toForm.norm_map, toForm_conjugate, ← toForm.norm_map a]
    exact (twistForm u x).le_of_opNorm_le (h.norm_le x) _
  · rw [hn, hn, ← toForm.norm_map]
    simp only [toForm_conjugate]
    exact h.norm_gradient_le x (isParallel_toForm.isSmooth hw)

end QuaternionBundle

end FurtherProofs.InstantonKnot
