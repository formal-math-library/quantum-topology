/-
Coefficient forms moved along the dual form of a unit field.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Sections
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.VerticalShift
import Canon.Lemmas.Gauge.TwistedSignature.Realisation
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear

/-!
# The vertical direction

A skew map `j` of the values that commutes with a coefficient form gives the direction `η ⊗ j`.
Moving a flat form along it keeps the curvature away from the field, and the calculus moves by a
vertical shift.

## Main results

* `Gauge.FibreData.twistedCurvature_add_verticalForm`: the curvature along the direction.
* `Gauge.FibreData.isVerticalShift_fieldMap`, `Gauge.FibreData.isVerticalShift`: the calculi of
  forms that differ along the dual form.
-/

open Module Set
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} (D : FibreData g o)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The coefficient form `η ⊗ j`. -/
def verticalForm (j : W →L[ℝ] W) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W) :=
  compForm (fun _ : M => ContinuousLinearMap.toSpanSingleton ℝ j) 1 D.form

/-- The values of the direction. -/
theorem verticalForm_apply (j : W →L[ℝ] W) (x : M) (v : Fin 1 → TangentSpace (𝓡 3) x) :
    D.verticalForm j x v = D.form x v • j :=
  rfl

/-- The direction is smooth. -/
theorem isSmoothForm_verticalForm (j : W →L[ℝ] W) :
    Manifold.IsSmoothForm (𝓡 3) (D.verticalForm j) :=
  Manifold.IsSmoothForm.clm_comp contMDiff_const D.isSmoothForm_form

/-- The direction of a skew map is skew. -/
theorem verticalForm_mem_skewCoefficients {j : W →L[ℝ] W}
    (hj : ∀ p q, ⟪j p, q⟫ + ⟪p, j q⟫ = 0) :
    D.verticalForm j ∈ skewCoefficients (𝓡 3) M W :=
  ⟨D.isSmoothForm_verticalForm j, fun x v p q => by
    simp only [verticalForm_apply, smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_add, hj, mul_zero]⟩

/-- The derivative of the dual form vanishes on the field. -/
theorem extDeriv_form_field (x : M) (v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) D.form x ![D.field x, v] = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ, ∀ y, h y ![] = 1 :=
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, fun _ => rfl⟩
  have h1 : curvForm D 0 h x ![D.field x, v] = 0 :=
    congrFun (congrArg (fun β : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ => ⇑(β x))
      (contractForm_curvForm_zero (D := D) finrank_euclideanSpace_fin h)) ![v]
  rwa [curvForm_zero_apply finrank_euclideanSpace_fin h, hh, smul_eq_mul, mul_one] at h1

variable {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {j : W →L[ℝ] W}

/-- **The curvature along the direction.** -/
theorem twistedCurvature_add_verticalForm (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hc : ∀ x v w, Φ x v (j w) = j (Φ x v w)) (t : ℝ) (x : M) (u v : TangentSpace (𝓡 3) x) :
    twistedCurvature (Φ + t • D.verticalForm j) x u v =
      twistedCurvature Φ x u v + (t * Manifold.extDeriv (𝓡 3) D.form x ![u, v]) • j := by
  have hd : Manifold.extDeriv (𝓡 3) (Φ + t • D.verticalForm j) x ![u, v] =
      Manifold.extDeriv (𝓡 3) Φ x ![u, v] +
        (t * Manifold.extDeriv (𝓡 3) D.form x ![u, v]) • j := by
    rw [Manifold.extDeriv_add hΦ ((D.isSmoothForm_verticalForm j).const_smul t),
      Manifold.extDeriv_smul]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply]
    have e := Manifold.extDeriv_comp_continuousLinearMap (ContinuousLinearMap.toSpanSingleton ℝ j)
      D.isSmoothForm_form x
    refine congrArg (_ + ·) ?_
    rw [← smul_smul]
    exact congrArg (t • ·) (congrArg (fun β => β ![u, v]) e)
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [twistedCurvature, hd, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, verticalForm_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul, hc]
  module

/-- Along the direction the curvature of a flat form vanishes on the field. -/
theorem twistedCurvature_field (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
    (hflat : ∀ x u v, twistedCurvature Φ x u v = 0) (hc : ∀ x v w, Φ x v (j w) = j (Φ x v w))
    (t : ℝ) (x : M) (v : TangentSpace (𝓡 3) x) :
    twistedCurvature (Φ + t • D.verticalForm j) x (D.field x) v = 0 := by
  rw [D.twistedCurvature_add_verticalForm hΦ hc, hflat, D.extDeriv_form_field, mul_zero, zero_smul,
    add_zero]

variable (M) in
/-- A smooth field of maps of the values acting on smooth forms. -/
def fieldMap (J : M → W →L[ℝ] W) (hJ : ContMDiff (𝓡 3) 𝓘(ℝ, W →L[ℝ] W) ∞ J) (k : ℕ) :
    valuedForms (𝓡 3) M W k →ₗ[ℝ] valuedForms (𝓡 3) M W k :=
  (compForm (I := 𝓡 3) J k).restrict fun _ h => Manifold.IsSmoothForm.clm_comp hJ h

variable (M) in
/-- A map of the values acting on smooth forms. -/
def valueMap (j : W →L[ℝ] W) (k : ℕ) : valuedForms (𝓡 3) M W k →ₗ[ℝ] valuedForms (𝓡 3) M W k :=
  fieldMap M (fun _ => j) contMDiff_const k

variable [FiniteDimensional ℝ W] {Ψ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  (hF : ∀ x v, twistedCurvature Φ x (D.field x) v = 0) (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
  (hF' : ∀ x v, twistedCurvature Ψ x (D.field x) v = 0) (hΨ : Manifold.IsSmoothForm (𝓡 3) Ψ)
  {t : ℝ} (ht : Ψ = Φ + t • D.verticalForm j)

/-- **The calculi of forms that differ along the dual form.** -/
theorem isVerticalShift_fieldMap (J : M → W →L[ℝ] W)
    (hJ : ContMDiff (𝓡 3) 𝓘(ℝ, W →L[ℝ] W) ∞ J)
    (hd : ∀ (x : M) (v : Fin 1 → TangentSpace (𝓡 3) x), Ψ x v = Φ x v + D.form x v • J x) :
    (D.circleCalculus hF' hΨ).IsVerticalShift (D.circleCalculus hF hΦ) (fieldMap M J hJ) where
  contract_eq := rfl
  wedge_eq := rfl
  curv_eq := rfl
  star_eq := rfl
  d_apply k β := Subtype.ext <| by
    change twistedExtDeriv Ψ β.1 =
      twistedExtDeriv Φ β.1 + D.wedgeForm k (compForm J k β.1)
    simp only [twistedExtDeriv, add_assoc]
    refine congrArg (Manifold.extDeriv (𝓡 3) β.1 + ·) ?_
    funext x
    ext v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedgeForm,
      Manifold.wedgeOne_apply, hd, map_add, map_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [compForm_apply]
  contract_apply k β := Subtype.ext <| by
    funext x
    ext v
    rfl
  wedge_apply k β := Subtype.ext <| by
    change D.wedgeForm k (compForm J k β.1) = compForm J (k + 1) (D.wedgeForm k β.1)
    funext x
    ext v
    simp only [compForm_apply, wedgeForm, Manifold.wedgeOne_apply, map_sum,
      map_zsmul, ContinuousLinearMap.lsmul_apply, map_smul]
  star_apply k l β := Subtype.ext <| hodgeStar_compForm J l β.1

include ht in
/-- **The calculi along the direction.** -/
theorem isVerticalShift : (D.circleCalculus hF' hΨ).IsVerticalShift (D.circleCalculus hF hΦ)
    (fun k => t • valueMap M j k) := by
  convert D.isVerticalShift_fieldMap hF hΦ hF' hΨ (fun _ => t • j) contMDiff_const fun x v => by
    rw [ht, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, verticalForm_apply, smul_comm t]
  refine LinearMap.ext fun β => Subtype.ext (funext fun x => ?_)
  ext v
  rfl

end Gauge.FibreData

end
