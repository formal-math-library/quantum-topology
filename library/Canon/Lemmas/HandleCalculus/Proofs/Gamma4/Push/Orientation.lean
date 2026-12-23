/-
Orientation along paths of diffeomorphisms of space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking

/-!
# Orientation along paths

Diffeomorphisms of space along a path all preserve the orientation when one does, and composites
and inverses of those which preserve it do so.

## Main results

* `HandleCalculus.Gamma4.IsPositive.trans`, `HandleCalculus.Gamma4.IsPositive.symm`
* `HandleCalculus.Gamma4.IsPositive.of_path`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

/-- The determinant of a composite. -/
theorem det_fderiv_trans (φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (x : ℂ × ℝ) :
    LinearMap.det ((fderiv ℝ (φ.trans ψ) x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) :
        (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) =
      LinearMap.det ((fderiv ℝ ψ (φ x) : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) *
        LinearMap.det ((fderiv ℝ φ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) := by
  rw [Diffeomorph.coe_trans, fderiv_comp x (ψ.contDiff.differentiable (by simp) _)
    (φ.contDiff.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]

/-- The determinant of a diffeomorphism does not vanish. -/
theorem det_fderiv_ne_zero (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (x : ℂ × ℝ) :
    LinearMap.det ((fderiv ℝ φ x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) ≠ 0 :=
  fun h => by
  have h2 := det_fderiv_trans φ φ.symm x
  rw [h, mul_zero, show (φ.trans φ.symm : ℂ × ℝ → ℂ × ℝ) = id from funext φ.symm_apply_apply,
    fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
  exact one_ne_zero h2

namespace IsPositive

variable {φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The identity preserves the orientation. -/
theorem refl : IsPositive (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) := fun x => by
  rw [Diffeomorph.coe_refl, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact one_pos

/-- Composites preserve the orientation. -/
theorem trans (hφ : IsPositive φ) (hψ : IsPositive ψ) : IsPositive (φ.trans ψ) := fun x => by
  rw [det_fderiv_trans]
  exact mul_pos (hψ _) (hφ _)

/-- Inverses preserve the orientation. -/
theorem symm (hφ : IsPositive φ) : IsPositive φ.symm := fun x => by
  have h := det_fderiv_trans φ.symm φ x
  rw [show (φ.symm.trans φ : ℂ × ℝ → ℂ × ℝ) = id from funext φ.apply_symm_apply, fderiv_id,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at h
  exact (pos_iff_pos_of_mul_pos (h.symm ▸ one_pos)).1 (hφ _)

/-- The members of a path all preserve the orientation when one of them does. -/
theorem of_path {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ) {s : ℝ}
    (h : IsPositive (Φ s)) (t : ℝ) : IsPositive (Φ t) := fun x => by
  set D : ℝ → ℝ := fun u => LinearMap.det
    ((fderiv ℝ (Φ u) x : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)
  have hc : Continuous D := ContinuousLinearMap.continuous_det.comp
    (ContDiff.fderiv (f := fun u => ⇑(Φ u)) (g := fun _ => x) (m := (∞ : ℕ∞ω)) (n := 0)
      hΦ.contDiff contDiff_const (by simp)).continuous
  by_contra hx
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ s)
    hc.continuousOn ⟨not_lt.1 hx, (h x).le⟩
  exact det_fderiv_ne_zero (Φ u) x hu

end IsPositive

end HandleCalculus.Gamma4

end
