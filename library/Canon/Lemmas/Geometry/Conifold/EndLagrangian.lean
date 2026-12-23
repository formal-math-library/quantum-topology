/-
When the end torus of an isotopy of the chart is Lagrangian.
-/
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndTorus

/-!
# Lagrangian end tori

An end torus is Lagrangian for `η` as soon as the map of the chart carries the pullback of the
canonical form to that of `η` on the disc `y = 0, |z| ≤ 1`: the displaced conormal moved out by
the Liouville flow is Lagrangian for the canonical form.

## Main results

* `ConifoldTransition.IsKnotFrame.endTorus_id`: the end torus of the identity.
* `ConifoldTransition.IsKnotFrame.isLagrangianImmersion_endTorus`: the criterion.
-/

open scoped ContDiff RealInnerProductSpace
open Real

noncomputable section

namespace ConifoldTransition

namespace IsKnotFrame

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T e₁ e₂)
include hF

/-- The end points in the chart are the displaced conormal moved out by the Liouville flow. -/
theorem chartMap_endPoint (τ : ℝ) (x : ℝ × ℂ) :
    chartMap γ T e₁ e₂ (endPoint τ x) =
      liouvilleFlow τ (displacedTorus γ T e₁ e₂ 1 x) := by
  rw [show endPoint τ x = (x.1, 0, τ + log (1 + ‖x.2‖ ^ 2) / 2,
    (√(1 + ‖x.2‖ ^ 2) + 1)⁻¹ • x.2) from rfl, hF.chartMap_displaced, displacedTorus, one_smul]

/-- The end torus of the identity is the transferred displaced conormal. -/
theorem endTorus_id (τ : ℝ) (x : ℝ × ℂ) :
    endTorus γ T e₁ e₂ id τ x =
      conifoldMap (liouvilleFlow τ (displacedTorus γ T e₁ e₂ 1 x)) := by
  rw [endTorus, endMap, id_eq, hF.chartMap_endPoint]

/-- The radial coordinate of an end point is the logarithm of the norm of the covector. -/
theorem log_norm_snd_endPoint (τ : ℝ) (x : ℝ × ℂ) :
    log ‖(liouvilleFlow τ (displacedTorus γ T e₁ e₂ 1 x)).2‖ = (endPoint τ x).2.2.1 := by
  rw [← hF.chartMap_endPoint, (hF.chartMap_mem _).2, log_exp]

/-- **The Lagrangian criterion.** -/
theorem isLagrangianImmersion_endTorus
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ} {T₁ τ : ℝ} (hφ : Differentiable ℝ φ)
    (hpull : ∀ x : ℝ × ℂ × ℝ × ℂ, x.2.1 = 0 → ‖x.2.2.2‖ ≤ 1 → T₁ ≤ x.2.2.1 → ∀ a b,
      η (endMap γ T e₁ e₂ (φ x)) ![fderiv ℝ (endMap γ T e₁ e₂) (φ x) (fderiv ℝ φ x a),
          fderiv ℝ (endMap γ T e₁ e₂) (φ x) (fderiv ℝ φ x b)] =
        canonicalForm (chartMap γ T e₁ e₂ x)
          ![fderiv ℝ (chartMap γ T e₁ e₂) x a, fderiv ℝ (chartMap γ T e₁ e₂) x b])
    (hη : IsKahlerForm η) (hτ : T₁ ≤ τ)
    (hsolid : IsProperSolidTorus (endTorus γ T e₁ e₂ φ τ)) :
    IsLagrangianImmersion resolvedConifoldTangent η (endTorus γ T e₁ e₂ φ τ) := by
  refine isLagrangianImmersion_resolvedConifold hη hsolid.1 (fun y => (hF.endMap_mem _).1)
    hsolid.2.2.1 fun x u v => ?_
  have hM := (contDiff_endPoint τ).differentiable (by simp) x
  have hE : fderiv ℝ (endTorus γ T e₁ e₂ φ τ) x =
      ((fderiv ℝ (endMap γ T e₁ e₂) (φ (endPoint τ x))).comp (fderiv ℝ φ (endPoint τ x))).comp
        (fderiv ℝ (endPoint τ) x) := by
    rw [show endTorus γ T e₁ e₂ φ τ = (endMap γ T e₁ e₂ ∘ φ) ∘ endPoint τ from rfl,
      fderiv_comp x ((hF.contDiff_endMap.differentiable (by simp) _).comp _ (hφ _)) hM,
      fderiv_comp _ (hF.contDiff_endMap.differentiable (by simp) _) (hφ _)]
  rw [hE]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show endTorus γ T e₁ e₂ φ τ x = endMap γ T e₁ e₂ (φ (endPoint τ x)) from rfl,
    hpull _ rfl (endPoint_bounds τ x).2.le (hτ.trans (endPoint_bounds τ x).1)]
  let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (exp τ • ContinuousLinearMap.snd ℝ _ _)
  have hD : (fderiv ℝ (chartMap γ T e₁ e₂) (endPoint τ x)).comp (fderiv ℝ (endPoint τ) x) =
      L.comp (fderiv ℝ (displacedTorus γ T e₁ e₂ 1) x) := by
    rw [← fderiv_comp x (hF.contDiff_chartMap.differentiable (by simp) _) hM,
      show chartMap γ T e₁ e₂ ∘ endPoint τ = L ∘ displacedTorus γ T e₁ e₂ 1 from
        funext fun y => hF.chartMap_endPoint τ y,
      fderiv_comp x L.differentiableAt
        ((hF.contDiff_displacedTorus 1).differentiable (by simp) x), L.fderiv]
  have hDu := DFunLike.congr_fun hD u
  have hDv := DFunLike.congr_fun hD v
  simp only [ContinuousLinearMap.comp_apply] at hDu hDv
  rw [hDu, hDv, canonicalForm_apply]
  have h := hF.displacedTorus_spec.2.2.2.2.2.1.isotropic x u v
  rw [canonicalForm_apply] at h
  simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, real_inner_smul_left]
  linear_combination exp τ * h

end IsKnotFrame

end ConifoldTransition
