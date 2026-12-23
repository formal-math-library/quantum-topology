/-
Discs in the cylinder over the 3-sphere that touch the times up to zero.
-/
import Canon.Lemmas.InstantonFloer.UnitQuaternion

/-!
# Discs that touch a half of the cylinder

A smooth disc in `ℝ × ℍ` that meets the times `t ≤ 0` at its centre only is tangent there to some
immersed surface in these times, so that it is not transverse to all of them.

## Main statements

* `SingularInstanton.exists_tangent_surface`: the surface.
-/

open scoped Quaternion ContDiff Topology
open Metric Filter

namespace SingularInstanton

/-- A disc that meets the times `t ≤ 0` at its centre only is tangent there to an immersed
surface in these times. -/
theorem exists_tangent_surface {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]}
    (hδ : ContDiff ℝ ∞ δ) (h : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → 0 < (δ y).1) (h0 : (δ 0).1 ≤ 0) :
    ∃ φ : ℝ × ℝ → ℝ × ℍ[ℝ], ContDiff ℝ ∞ φ ∧ φ 0 = δ 0 ∧ (∀ᶠ v in 𝓝 0, (φ v).1 ≤ 0) ∧
      Function.Injective (fderiv ℝ φ 0) ∧
        ¬Function.Injective fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
          fderiv ℝ δ 0 q.1 + fderiv ℝ φ 0 q.2 := by
  have hd : HasFDerivAt δ (fderiv ℝ δ 0) 0 := (hδ.differentiable (by simp) 0).hasFDerivAt
  have hmin : IsLocalMin (fun y => (δ y).1) 0 := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with y hy
    by_cases hy0 : y = 0
    · rw [hy0]
    · exact h0.trans (h y (by simpa using hy) hy0).le
  have hfst : ∀ y, (fderiv ℝ δ 0 y).1 = 0 := fun y => by
    simpa using congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => l y)
      (hmin.hasFDerivAt_eq_zero hd.fst)
  set w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hw : w ≠ 0 := fun e => by simpa [w] using congrArg (fun y => y 0) e
  obtain ⟨r, hr, hrw⟩ : ∃ r : ℍ[ℝ], r ≠ 0 ∧ ∃ c : ℝ, (fderiv ℝ δ 0 w).2 = c • r := by
    by_cases hq : (fderiv ℝ δ 0 w).2 = 0
    · exact ⟨1, one_ne_zero, 0, by simpa using hq⟩
    · exact ⟨_, hq, 1, (one_smul _ _).symm⟩
  obtain ⟨c, hc⟩ := hrw
  let L : ℝ × ℝ →L[ℝ] ℝ × ℍ[ℝ] :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, r) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0, r * imUnit 0)
  have hL : ∀ v, L v = (0, r * (v.1 • 1 + v.2 • imUnit 0)) := fun v => by
    simp [L, mul_add]
  have hφ : fderiv ℝ (fun v => δ 0 + L v) 0 = L := (L.hasFDerivAt.const_add _).fderiv
  refine ⟨fun v => δ 0 + L v, contDiff_const.add L.contDiff, by simp,
    Eventually.of_forall fun v => by simpa [hL] using h0, ?_, fun hinj => ?_⟩
  · rw [hφ]
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    rw [hL] at hv
    have h1 := (mul_eq_zero.1 (congrArg Prod.snd hv)).resolve_left hr
    have hI : (imUnit 0).imI = 1 := rfl
    exact Prod.ext (by simpa [re_imUnit] using congrArg (fun q : ℍ[ℝ] => q.re) h1)
      (by simpa [hI] using congrArg (fun q : ℍ[ℝ] => q.imI) h1)
  · have hw' : fderiv ℝ δ 0 w = (0, c • r) := Prod.ext (hfst w) hc
    rw [hφ] at hinj
    have h1 := @hinj (w, (-c, 0)) 0 (by simp [hL, hw'])
    exact hw (congrArg Prod.fst h1)

end SingularInstanton
