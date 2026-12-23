/-
The inverse function theorem at a boundary point of a half-space, and its consequence for maps
between manifolds with boundary.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The inverse function theorem at a boundary point of a half-space

A map `φ` that is continuously differentiable within a closed half-space `{u | 0 ≤ ℓ u}` at a
point `u₀` of the boundary hyperplane, with invertible derivative there, need not map the
half-space onto a neighbourhood of `φ u₀` in a half-space of the target, even if it maps the
half-space into one: `(s, t) ↦ (s, t + s ^ 2)` maps the upper half-plane onto the region above
a parabola.  What remains true is that the image contains a one-sided cone at `φ u₀`: every
point `φ u₀ + t • v`, with `v` pointing into the target half-space and `t > 0` small, is the
image of a point of the open half-space near `u₀`.

The proof extends `φ` to the whole space by `u ↦ φ (P u) + A (u - P u)`, where `P` retracts the
space onto the half-space and `A` is the derivative at `u₀`; the extension is strictly
differentiable at `u₀`, so the inverse function theorem applies to it, and the derivative of
its local inverse carries `v` into the source half-space.

## Main results

* `Manifold.HalfSpace.exists_hasStrictFDerivAt_eqOn`: the extension.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace FurtherProofs.RationalSurgery.Manifold.HalfSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The retraction of a normed space onto the closed half-space `{u | 0 ≤ ℓ u}` along the vector
`e₀`: a point outside the half-space is moved to its boundary hyperplane along `e₀`. -/
noncomputable def retract (ℓ : E →L[ℝ] ℝ) (e₀ : E) (u : E) : E := u + max (-ℓ u) 0 • e₀

theorem retract_of_nonneg (ℓ : E →L[ℝ] ℝ) (e₀ : E) {u : E} (hu : 0 ≤ ℓ u) :
    retract ℓ e₀ u = u := by
  have h : max (-ℓ u) 0 = 0 := max_eq_right (by linarith)
  rw [retract, h, zero_smul, add_zero]

theorem apply_retract_nonneg (ℓ : E →L[ℝ] ℝ) {e₀ : E} (he₀ : ℓ e₀ = 1) (u : E) :
    0 ≤ ℓ (retract ℓ e₀ u) := by
  rw [retract, map_add, map_smul, he₀, smul_eq_mul, mul_one]
  linarith [le_max_left (-ℓ u) 0]

theorem norm_retract_sub_le (ℓ : E →L[ℝ] ℝ) (e₀ : E) (u v : E) :
    ‖retract ℓ e₀ u - retract ℓ e₀ v‖ ≤ (1 + ‖ℓ‖ * ‖e₀‖) * ‖u - v‖ := by
  have h1 : retract ℓ e₀ u - retract ℓ e₀ v =
      (u - v) + (max (-ℓ u) 0 - max (-ℓ v) 0) • e₀ := by
    simp only [retract, sub_smul]
    abel
  have h2 : |max (-ℓ u) 0 - max (-ℓ v) 0| ≤ ‖ℓ‖ * ‖u - v‖ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h3 : -ℓ u - -ℓ v = ℓ (v - u) := by rw [map_sub]; ring
    rw [h3, ← Real.norm_eq_abs, norm_sub_rev u v]
    exact ℓ.le_opNorm _
  rw [h1]
  calc ‖(u - v) + (max (-ℓ u) 0 - max (-ℓ v) 0) • e₀‖
      ≤ ‖u - v‖ + ‖(max (-ℓ u) 0 - max (-ℓ v) 0) • e₀‖ := norm_add_le _ _
    _ = ‖u - v‖ + |max (-ℓ u) 0 - max (-ℓ v) 0| * ‖e₀‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖u - v‖ + ‖ℓ‖ * ‖u - v‖ * ‖e₀‖ := by gcongr
    _ = (1 + ‖ℓ‖ * ‖e₀‖) * ‖u - v‖ := by ring

theorem continuous_retract (ℓ : E →L[ℝ] ℝ) (e₀ : E) : Continuous (retract ℓ e₀) := by
  unfold retract
  fun_prop

/-- A map that is continuously differentiable within a closed half-space at one of its points
agrees on the half-space with a map of the whole space that is strictly differentiable at the
point, with the same derivative `A`; outside the half-space the extension is affine along the
vector `e₀`, with linear part `A`. -/
theorem exists_hasStrictFDerivAt_eqOn (ℓ : E →L[ℝ] ℝ) {e₀ : E} (he₀ : ℓ e₀ = 1) {φ : E → F}
    {u₀ : E} (hu₀ : 0 ≤ ℓ u₀) (hφ : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀) {A : E →L[ℝ] F}
    (hA : HasFDerivWithinAt φ A {u | 0 ≤ ℓ u} u₀) :
    ∃ ψ : E → F, HasStrictFDerivAt ψ A u₀ ∧ (∀ u, 0 ≤ ℓ u → ψ u = φ u) ∧
      ∀ u, ℓ u = 0 → ∀ τ : ℝ, 0 ≤ τ → ψ (u - τ • e₀) = φ u - τ • A e₀ := by
  set s : Set E := {u | 0 ≤ ℓ u} with hs
  have hconv : Convex ℝ s := convex_halfSpace_ge ℓ.toLinearMap.isLinear 0
  have hopen : IsOpen {u : E | 0 < ℓ u} := isOpen_lt continuous_const ℓ.continuous
  have hint : (interior s).Nonempty := by
    have hsub : {u : E | 0 < ℓ u} ⊆ s := fun u (hu : 0 < ℓ u) => hu.le
    refine ⟨u₀ + e₀, interior_maximal hsub hopen ?_⟩
    change 0 < ℓ (u₀ + e₀)
    rw [map_add, he₀]
    linarith
  have hud : UniqueDiffWithinAt ℝ s u₀ := uniqueDiffOn_convex hconv hint u₀ hu₀
  obtain ⟨u, hu, -, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).1 (by simpa using hφ)
  rw [insert_eq_of_mem (show u₀ ∈ s from hu₀)] at hu
  have hf'A : f' u₀ = A := hud.eq (hf' u₀ (mem_of_mem_nhdsWithin hu₀ hu)) hA
  have hcont : ContinuousWithinAt f' s u₀ := hf'c.continuousWithinAt
  set P := retract ℓ e₀ with hP
  set K : ℝ := 1 + ‖ℓ‖ * ‖e₀‖ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨fun z => φ (P z) + A (z - P z), ?_, fun z hz => ?_, fun z hz τ hτ => ?_⟩
  · rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hε : 0 < c / K := div_pos hc hKpos
    have h1 : ∀ᶠ z in 𝓝[s] u₀, ‖f' z - A‖ ≤ c / K ∧ z ∈ u := by
      have h2 : ∀ᶠ z in 𝓝[s] u₀, f' z ∈ Metric.closedBall (f' u₀) (c / K) :=
        hcont.eventually (Metric.closedBall_mem_nhds (f' u₀) hε)
      filter_upwards [h2, hu] with z hz hzu
      rw [Metric.mem_closedBall, dist_eq_norm, hf'A] at hz
      exact ⟨hz, hzu⟩
    obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball u₀ δ ∩ s, ‖f' z - A‖ ≤ c / K ∧ z ∈ u := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
      exact ⟨δ, hδ, fun z hz => hsub hz⟩
    set s' : Set E := Metric.ball u₀ δ ∩ s with hs'
    have hs'conv : Convex ℝ s' := (convex_ball u₀ δ).inter hconv
    have hPu₀ : P u₀ = u₀ := retract_of_nonneg ℓ e₀ hu₀
    have hPs : ∀ᶠ z in 𝓝 u₀, P z ∈ s' := by
      have h3 : P ⁻¹' Metric.ball u₀ δ ∈ 𝓝 u₀ :=
        (continuous_retract ℓ e₀).continuousAt.preimage_mem_nhds
          (by rw [← hP, hPu₀]; exact Metric.ball_mem_nhds _ hδ)
      filter_upwards [h3] with z hz using ⟨hz, apply_retract_nonneg ℓ he₀ z⟩
    have hP2 : ∀ᶠ p : E × E in 𝓝 (u₀, u₀), P p.1 ∈ s' ∧ P p.2 ∈ s' := by
      rw [nhds_prod_eq]
      exact hPs.prod_mk hPs
    filter_upwards [hP2] with p hp
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := φ) (f' := f')
      (φ := A) (s := s') (C := c / K)
      (fun z hz => (hf' z (hball z hz).2).mono inter_subset_right)
      (fun z hz => (hball z hz).1) hs'conv hp.2 hp.1
    have halg : φ (P p.1) + A (p.1 - P p.1) - (φ (P p.2) + A (p.2 - P p.2)) - A (p.1 - p.2) =
        φ (P p.1) - φ (P p.2) - A (P p.1 - P p.2) := by
      simp only [map_sub]
      abel
    rw [halg]
    calc ‖φ (P p.1) - φ (P p.2) - A (P p.1 - P p.2)‖ ≤ c / K * ‖P p.1 - P p.2‖ := hmv
      _ ≤ c / K * (K * ‖p.1 - p.2‖) := by
          gcongr
          exact norm_retract_sub_le ℓ e₀ p.1 p.2
      _ = c * ‖p.1 - p.2‖ := by
          field_simp
  · change φ (P z) + A (z - P z) = φ z
    rw [hP, retract_of_nonneg ℓ e₀ hz, sub_self, map_zero, add_zero]
  · change φ (P (z - τ • e₀)) + A (z - τ • e₀ - P (z - τ • e₀)) = φ z - τ • A e₀
    have hPz : P (z - τ • e₀) = z := by
      have h1 : max (-ℓ (z - τ • e₀)) 0 = τ := by
        rw [map_sub, map_smul, hz, he₀, smul_eq_mul, mul_one, zero_sub, neg_neg]
        exact max_eq_left hτ
      rw [hP, retract, h1, sub_add_cancel]
    rw [hPz, sub_sub_cancel_left, map_neg, map_smul, ← sub_eq_add_neg]

end FurtherProofs.RationalSurgery.Manifold.HalfSpace
