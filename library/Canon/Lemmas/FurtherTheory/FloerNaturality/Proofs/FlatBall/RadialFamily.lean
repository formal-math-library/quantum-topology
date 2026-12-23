/-
Diffeomorphisms of a Euclidean space which move each sphere about the origin in itself.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SphereCone
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms which keep the norm

A smooth family `θ r` of diffeomorphisms of the unit sphere, indexed by the radius and equal to the
identity for small radii, moves the sphere of radius `r` by `θ r`.

## Main results

* `FloerNaturality.FlatBall.exists_radial_diffeomorph`: the diffeomorphism of the space.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold.SphereCone

noncomputable section

namespace FloerNaturality.FlatBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The map which moves the sphere of radius `r` by the map `θ r` of the unit sphere. -/
private def radialMap (v : sphere (0 : E) 1) (θ : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : E) : E :=
  ‖x‖ • (θ ‖x‖ (radial v x) : E)

omit [Fact (finrank ℝ E = n + 1)] in
private theorem radialMap_smul (v : sphere (0 : E) 1)
    (θ : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) (x : sphere (0 : E) 1) :
    radialMap v θ (r • (x : E)) = r • (θ r x : E) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [radialMap]
  · rw [radialMap, radial_smul v hr, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hr.le]

omit [Fact (finrank ℝ E = n + 1)] in
private theorem radialMap_radialMap (v : sphere (0 : E) 1)
    {θ θ' : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1} (h : ∀ r x, θ' r (θ r x) = x) (x : E) :
    radialMap v θ' (radialMap v θ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialMap]
  · conv_lhs => rw [← norm_smul_radial v hx, radialMap_smul v θ (norm_nonneg x),
      radialMap_smul v θ' (norm_nonneg x), h]
    exact norm_smul_radial v hx

private theorem contDiff_radialMap (v : sphere (0 : E) 1)
    {θ : ℝ → sphere (0 : E) 1 → sphere (0 : E) 1}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun q : ℝ × sphere (0 : E) 1 => θ q.1 q.2)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ r ≤ r₀, ∀ x, θ r x = x) : ContDiff ℝ ∞ (radialMap v θ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) hr₀] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [radialMap]
    · rw [radialMap, h0 _ (mem_ball_zero_iff.1 hy).le, norm_smul_radial v hy0, id]
  · have h1 : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx
    have h2 : ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ (fun x : E => θ ‖x‖ (radial v x)) x :=
      hθ.contMDiffAt.comp x (h1.contMDiffAt.prodMk
        ((contMDiffOn_radial v).contMDiffAt (isOpen_ne.mem_nhds hx)))
    exact h1.smul (((contMDiff_coe_sphere (m := ∞)).contMDiffAt.comp x h2).contDiffAt)

/-- **A family of diffeomorphisms of the sphere, indexed by the radius**, moves the spheres about
the origin. -/
theorem exists_radial_diffeomorph {θ : ℝ → sphere (0 : E) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun q : ℝ × sphere (0 : E) 1 => θ q.1 q.2)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ r ≤ r₀, ∀ x, θ r x = x) (v : sphere (0 : E) 1) :
    ∃ Φ : E ≃ₘ[ℝ] E, ∀ r, 0 ≤ r → ∀ x : sphere (0 : E) 1, Φ (r • (x : E)) = r • (θ r x : E) := by
  have hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      fun q : ℝ × sphere (0 : E) 1 => (θ q.1).symm q.2 := fun q =>
    Manifold.contMDiffAt_symm_family hθ (BoundarylessManifold.isInteriorPoint' _)
  have h0' : ∀ r ≤ r₀, ∀ x, (θ r).symm x = x := fun r hr x => by
    conv_lhs => rw [← h0 r hr x, Diffeomorph.symm_apply_apply]
  have hc : ContDiff ℝ ∞ (radialMap v fun r => (θ r).symm) := contDiff_radialMap v hθ' hr₀ h0'
  exact ⟨{ toFun := radialMap v fun r => θ r
           invFun := radialMap v fun r => (θ r).symm
           left_inv := radialMap_radialMap v fun r x => (θ r).symm_apply_apply x
           right_inv := radialMap_radialMap v fun r x => (θ r).apply_symm_apply x
           contMDiff_toFun := (contDiff_radialMap v hθ hr₀ h0).contMDiff
           contMDiff_invFun := hc.contMDiff },
    fun r hr x => radialMap_smul v (fun r => θ r) hr x⟩

end FloerNaturality.FlatBall

end
