/-
Isometries of the three-sphere and the Lagrangians of knots.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereIsometry

/-!
# Isometries and the Lagrangians of knots

An isometry of the three-sphere that preserves the orientation takes the shifted conormals of a
knot, and their deformations, to those of its image.

## Main results

* `SkeinCount.IsShiftedConormal.isometry`
* `SkeinCount.IsConormalDeformation.isometry`
-/

open ConifoldTransition
open scoped ContDiff

noncomputable section

namespace SkeinCount

variable {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- Shifted conormals are moved by isometries. -/
theorem IsShiftedConormal.isometry
    {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (h : IsShiftedConormal γ j)
    (hr : 0 < LinearMap.det (r.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)) :
    IsShiftedConormal (fun t => r (γ t)) fun x => covectorMap r (j x) := by
  obtain ⟨hd, hp, hi, hc, hp', s, hs, h⟩ := h
  refine ⟨r.contDiff.comp hd, fun t => congrArg r (hp t), fun t t' ht => hi t t' (r.injective ht),
    (covectorMap r).contDiff.comp hc, fun t v => congrArg (covectorMap r) (hp' t v), s, hs,
    fun t => ?_⟩
  obtain ⟨T, N, N', ho, hd, ⟨a, ha, hT⟩, hj⟩ := h t
  have he : ![r (γ t), r T, r N, r N'] = r ∘ ![γ t, T, N, N'] := by
    funext i
    fin_cases i <;> rfl
  have hγ : deriv (fun t => r (γ t)) t = r (deriv γ t) := by
    simp only [← fderiv_apply_one_eq_deriv]
    exact congrArg (· (1 : ℝ)) (r.toContinuousLinearEquiv.comp_fderiv (f := γ) (x := t))
  refine ⟨r T, r N, r N', he ▸ ho.comp_linearIsometryEquiv r, ?_, ⟨a, ha, ?_⟩, fun v => ?_⟩
  · rw [he, ← LinearIsometryEquiv.coe_toLinearEquiv, ← LinearEquiv.coe_coe, Module.Basis.det_comp]
    exact mul_pos hr hd
  · rw [hγ, hT, map_smul]
  · simp [hj, covectorMap_apply]

/-- **Deformations of shifted conormals** are moved by isometries that preserve the discrepancy of
the form. -/
theorem IsConormalDeformation.isometry {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {δ : ℝ} {C : ℕ → ℝ}
    {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsConormalDeformation η γ δ C F)
    (hr : 0 < LinearMap.det (r.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _))
    (hη : ∀ a v w, conifoldDiscrepancy η (covectorMap r a) ![covectorMap r v, covectorMap r w] =
      conifoldDiscrepancy η a ![v, w]) :
    IsConormalDeformation η (fun t => r (γ t)) δ C fun u x => covectorMap r (F u x) where
  rate_pos := h.rate_pos
  contDiff := (covectorMap r).contDiff.comp h.contDiff
  isShiftedConormal := h.isShiftedConormal.isometry hr
  isProperSolidTorus u hu := (h.isProperSolidTorus u hu).isometry _
  mem_cotangentSphere u hu x := ⟨(covectorMap_mem r _).2 (h.mem_cotangentSphere u hu x).1,
    (map_ne_zero_iff _ r.injective).2 (h.mem_cotangentSphere u hu x).2⟩
  isLagrangianImmersion u hu := (h.isLagrangianImmersion u hu).isometry _
    (fun x v => covectorMap_mem_tangent r _ v) fun x v w => by
      show canonicalForm _ _ + u * conifoldDiscrepancy η _ _ = _
      rw [hη, canonicalForm_covectorMap]
      rfl
  norm_le k u hu θ φ s hs := by
    refine Eq.trans_le ?_ (h.norm_le k u hu θ φ s hs)
    refine Eq.trans ?_ ((covectorMap r).norm_iteratedFDeriv_comp_left _ _ k)
    congr 2
    funext x
    rw [Function.comp_apply, ← liouvilleFlow_covectorMap, map_sub]

end SkeinCount
