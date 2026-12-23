/-
Gauge transformations as maps of one-forms, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap

/-!
# Conjugation by gauge transformations over orbifolds

Gauge transformations act on differences of connections by conjugation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.deformation_gaugeTransform_zero`: the gauge fixing
  at a transform.
* `FurtherProofs.Orbifold.QuaternionBundle.isJetField_conjugate`: conjugation acts on
  one-forms of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (conjugate mapForm)
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle

/-- Conjugation as a product. -/
private theorem twistForm_eq {M : Type*} (u : M → ℍ[ℝ]) (a : M → FormSpace) (x : M) :
    twistForm u x (a x) = (mapForm 4 ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u x)
      ((mapForm 4 ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u x)⁻¹ (a x)) := by
  ext i : 1
  exact mul_assoc _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {a : M → FormSpace}
  {u : M → ℍ[ℝ]} {x : M}

/-- Conjugates of smooth one-forms. -/
theorem isSmooth_twistForm [I.Boundaryless] (hu : u ∈ F.gaugeGroup) (ha : F.forms.IsSmooth a) :
    F.forms.IsSmooth fun x => twistForm u x (a x) := by
  simp only [twistForm_eq]
  exact F.isParallelPairing_mul.forms.isSmooth hu.1
    (F.isParallelPairing_mul.flip.forms.isSmooth (inv_mem_gaugeGroup hu).1 ha)

/-- **The derivatives of a conjugate.** -/
theorem forms_deriv_twistForm [I.Boundaryless] (hu : u ∈ F.gaugeGroup) (ha : F.forms.IsDiffAt a x)
    (k i : Fin 4) :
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

/-- The transform of a connection by the inverse of a section. -/
theorem gaugeTransform_inv_apply [I.Boundaryless] (hu : u ∈ F.gaugeGroup) (A : M → FormSpace)
    (x : M) (i : Fin 4) :
    F.gaugeTransform (fun y => (u y)⁻¹) A x i =
      u x * A x i * (u x)⁻¹ - F.deriv i u x * (u x)⁻¹ := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have h1 := F.deriv_mul (hu.1.isDiffAt x) ((inv_mem_gaugeGroup hu).1.isDiffAt x) (i := i)
  have h2 : (fun y => u y * (u y)⁻¹) = fun _ => 1 := funext fun y => mul_inv_cancel₀ (h0 y)
  rw [h2, deriv_one] at h1
  rw [gaugeTransform_apply, inv_inv, eq_neg_of_add_eq_zero_right h1.symm, sub_eq_add_neg]

/-- **The gauge fixing at a transform.** -/
theorem deformation_gaugeTransform_zero [I.Boundaryless] (hu : u ∈ F.gaugeGroup) (A : M → FormSpace)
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

/-- **Conjugation acts on one-forms of class `L²_1`** with imaginary values. -/
theorem isJetField_conjugate [I.Boundaryless] (hu : u ∈ F.gaugeGroup) {C : ℝ≥0}
    (hC : ∀ x i, ‖F.deriv i u x‖ ≤ C) :
    MetricBundle.IsJetField F.imaginaryForms F.imaginaryForms (conjugate u) (2 * (1 + 4 * C)) :=
  MetricBundle.isJetField_iff_cover.2 <|
    InstantonKnot.QuaternionBundle.isJetField_conjugate (comp_proj_mem_gaugeGroup hu) fun y i =>
      (congrArg norm (congrFun (hu.1.deriv_comp_proj i) y)).symm.trans_le (hC _ i)

end QuaternionBundle

end FurtherProofs.Orbifold
