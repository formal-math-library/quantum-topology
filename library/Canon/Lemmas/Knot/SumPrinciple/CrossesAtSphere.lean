/-
A curve that passes through a round sphere with velocity not tangent to the sphere crosses it.
-/
import Canon.Lemmas.Knot.SumPrinciple.CrossesAt
import Canon.Lemmas.Knot.SumPrinciple.RoundSphere

/-!
# Crossings of a round sphere

A curve of `ℝ³` which passes through a point of a round sphere with a velocity that is not
tangent to the sphere crosses the sphere there, in the sense of `Knot.CrossesAt`
(`Knot.crossesAt_sphere`).  The round sphere is a smooth surface, so it has a box chart at the
point; the chart maps the plane `x₀ = 0` into the sphere, on which the square of the distance
to the centre is constant, so the differential of the chart maps the vectors of the plane to
vectors orthogonal to the radius.
-/

open scoped ContDiff
open Metric

namespace Knot

/-- **A curve that passes through a point of a round sphere with velocity not tangent to the
sphere crosses the sphere there.** -/
theorem crossesAt_sphere {c : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    {j : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} (hmem : j t₀ ∈ sphere c ρ)
    (hv : inner ℝ (deriv j t₀) (j t₀ - c) ≠ 0) : CrossesAt (sphere c ρ) j t₀ := by
  obtain ⟨τ, hτ, hτ0⟩ := ((isSmoothSphere_sphere c hρ).isSurfaceAt hmem).exists_isBoxChart hmem
    isOpen_univ (Set.mem_univ _)
  have hdet : (fderiv ℝ τ 0).det ≠ 0 := (hτ.det_pos 0).ne'
  set L := (fderiv ℝ τ 0).toContinuousLinearEquivOfDetNeZero hdet with hL
  have hLv : fderiv ℝ τ 0 (L.symm (deriv j t₀)) = deriv j t₀ := by
    rw [← ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ hdet]
    exact L.apply_symm_apply _
  refine ⟨τ, 0, L.symm (deriv j t₀), hτ, rfl, hτ0, hLv, fun h0 => hv ?_⟩
  -- the chart maps the line of the plane `x₀ = 0` along `v` into the sphere
  set v := L.symm (deriv j t₀) with hv'
  have hcurve : ∀ s : ℝ, ‖τ (s • v) - c‖ ^ 2 = ρ ^ 2 := by
    intro s
    have h1 : τ (s • v) ∈ sphere c ρ := (hτ.mem_iff _).2 (by simp [h0])
    rw [mem_sphere_iff_norm] at h1
    rw [h1]
  have hd : HasDerivAt (fun s : ℝ => τ (s • v)) (fderiv ℝ τ 0 v) 0 := by
    have h1 : HasFDerivAt τ (fderiv ℝ τ 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact ((hτ.contDiff.differentiable (by simp)) 0).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact h1.comp_hasDerivAt 0 h2
  have hd2 := (hd.sub_const c).norm_sq
  have hd3 : HasDerivAt (fun s : ℝ => ‖τ (s • v) - c‖ ^ 2) 0 0 := by
    simp only [hcurve]
    exact hasDerivAt_const 0 (ρ ^ 2)
  have h4 := hd2.unique hd3
  rw [zero_smul, hτ0, hLv] at h4
  rw [real_inner_comm]
  linarith

end Knot
