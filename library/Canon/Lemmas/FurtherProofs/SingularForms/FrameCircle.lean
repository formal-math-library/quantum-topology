/-
Parallel frames of adjoint bundles along closed curves.
-/
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport
import Canon.Lemmas.FurtherProofs.SingularForms.AdjointFrame

/-!
# Parallel frames along closed curves

Along a curve a parallel frame of the adjoint bundle of a connection is conjugated by the parallel
transport, so once around a closed curve it is conjugated by the holonomy.

## Main results

* `FurtherProofs.InstantonKnot.IsAdjointFrame.apply_eq`: a frame along a curve.
* `FurtherProofs.InstantonKnot.IsAdjointFrame.apply_mul_two_pi`: a frame after some turns.
* `FurtherProofs.InstantonKnot.IsAdjointFrame.apply_mul_two_pi_radialForm`: the same on the
  sphere.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {c : ℝ → F}
  {R : ℝ → automorphisms}

/-- Where a parallel frame exists along a curve the connection is continuous and imaginary. -/
theorem IsAdjointFrame.isImaginaryPath (hc : ContDiff ℝ ∞ c) (hR : ∀ τ, IsAdjointFrame α c R τ) :
    PropertyP.IsImaginaryPath fun τ => α (c τ) (deriv c τ) := by
  have hd (τ) : HasDerivAt c (deriv c τ) τ := (hc.differentiable (by simp) τ).hasDerivAt
  refine ⟨continuous_iff_continuousAt.2 fun τ => ?_, fun τ => ?_⟩
  · obtain ⟨O, W, g, hO, hx, hW, -⟩ := hR τ
    have h2 : ∀ᶠ σ in 𝓝 τ, c σ ∈ O := hc.continuous.continuousAt.eventually (hO.mem_nhds hx)
    have h3 : ContinuousAt (fun σ => -(fderiv ℝ W (c σ) (deriv c σ) * star (W (c σ)))) τ := by
      have h4 := hW.contDiffOn.contDiffAt (hO.mem_nhds hx)
      exact ((((h4.fderiv_right (m := 0) (by simp)).continuousAt.comp
        hc.continuous.continuousAt).clm_apply (hc.continuous_deriv (by simp)).continuousAt).mul
          (h4.continuousAt.comp hc.continuous.continuousAt).star).neg
    refine h3.congr (h2.mono fun σ hσ => ?_)
    have h4 : W (c σ) * star (W (c σ)) = 1 := mul_star_of_norm_eq_one (hW.norm_eq_one _ hσ)
    have h5 : fderiv ℝ W (c σ) (deriv c σ) = -(α (c σ) (deriv c σ) * W (c σ)) :=
      hW.fderiv_eq _ _ hσ
    beta_reduce
    rw [h5, neg_mul, neg_neg, mul_assoc, h4, mul_one]
  · obtain ⟨O, W, g, hO, hx, hW, -⟩ := hR τ
    have h2 : HasDerivAt (fun σ => W (c σ)) (-(α (c τ) (deriv c τ) * W (c τ))) τ :=
      (((hW.contDiffOn.contDiffAt (hO.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ (hd τ)).congr_deriv (hW.fderiv_eq _ _ hx)
    have h3 := h2.norm_sq.unique ((hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq
      ((hc.continuous.continuousAt.eventually (hO.mem_nhds hx)).mono fun σ hσ =>
        (congrArg (· ^ 2) (hW.norm_eq_one _ hσ)).trans (one_pow 2)))
    have h4 : W (c τ) * star (W (c τ)) = 1 := mul_star_of_norm_eq_one (hW.norm_eq_one _ hx)
    rwa [Quaternion.inner_def, star_neg, star_mul, mul_neg, ← mul_assoc, h4, one_mul,
      Quaternion.re_neg, Quaternion.re_star, mul_neg, neg_eq_zero, mul_eq_zero_iff_left two_ne_zero]
      at h3

/-- **Parallel frames along curves** are conjugated by the parallel transport. -/
theorem IsAdjointFrame.apply_eq (hc : ContDiff ℝ ∞ c) (hR : ∀ τ, IsAdjointFrame α c R τ) (τ : ℝ)
    (q : ℍ[ℝ]) : (R τ).1 q = PropertyP.transport (fun τ => α (c τ) (deriv c τ)) τ * (R 0).1 q *
      star (PropertyP.transport (fun τ => α (c τ) (deriv c τ)) τ) := by
  have hβ := isImaginaryPath hc hR
  set β := fun τ => α (c τ) (deriv c τ)
  set u := PropertyP.transport β
  have hu (τ) : HasDerivAt u (-(β τ * u τ)) τ := PropertyP.hasDerivAt_transport hβ.continuous τ
  have hR' (τ) : HasDerivAt (fun σ => (R σ).1 q) (-(β τ * (R τ).1 q - (R τ).1 q * β τ)) τ := by
    have h2 := (hR τ).contMDiffAt hc.contMDiff.contMDiffAt q
    have h3 := (hR τ).mfderiv_apply (hc.contMDiff.mdifferentiable (by simp) τ) q (1 : ℝ)
    simp only [mfderiv_eq_fderiv] at h3
    have h4 := (h2.contDiffAt.differentiableAt (by simp)).hasDerivAt
    refine h4.congr_deriv (h3.trans ?_)
    rw [Ring.lie_def]
    rfl
  have h (τ) : HasDerivAt (fun σ => star (u σ) * (R σ).1 q * u σ) 0 τ := by
    refine (((hβ.hasDerivAt_star_transport τ).mul (hR' τ)).mul (hu τ)).congr_deriv ?_
    change (star (u τ) * β τ * (R τ).1 q + star (u τ) * -(β τ * (R τ).1 q - (R τ).1 q * β τ)) *
      u τ + star (u τ) * (R τ).1 q * -(β τ * u τ) = 0
    noncomm_ring
  have h2 := is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) τ 0
  rw [show u 0 = 1 from PropertyP.transport_zero hβ.continuous, star_one, one_mul, mul_one] at h2
  rw [← h2]
  calc
    (R τ).1 q = u τ * star (u τ) * (R τ).1 q * (u τ * star (u τ)) := by
      rw [hβ.transport_mul_star, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- **Parallel frames along closed curves**: after `m` turns a frame is conjugated by the `m`-th
power of the parallel transport over one turn. -/
theorem IsAdjointFrame.apply_mul_two_pi (hc : ContDiff ℝ ∞ c) (hper : ∀ τ, c (τ + 2 * π) = c τ)
    (hR : ∀ τ, IsAdjointFrame α c R τ) (m : ℕ) (q : ℍ[ℝ]) : (R (m * (2 * π))).1 q =
      PropertyP.transport (fun τ => α (c τ) (deriv c τ)) (2 * π) ^ m * (R 0).1 q *
        star (PropertyP.transport (fun τ => α (c τ) (deriv c τ)) (2 * π) ^ m) := by
  have hβ := isImaginaryPath hc hR
  rw [apply_eq hc hR]
  set β := fun τ => α (c τ) (deriv c τ)
  set u := PropertyP.transport β
  -- the transport over one turn
  have hβ' (τ) : β (τ + 2 * π) = β τ := by
    have h : deriv c (τ + 2 * π) = deriv c τ := by
      rw [← deriv_comp_add_const, funext hper]
    simp only [β, h, hper]
  have hu' (τ) : u (τ + 2 * π) = u τ * u (2 * π) := by
    have h := hβ.eq_transport_mul (u := fun τ => u (τ + 2 * π)) (fun τ => by
      simpa only [hβ'] using
        (PropertyP.hasDerivAt_transport hβ.continuous (τ + 2 * π)).comp_add_const τ (2 * π)) τ
    rwa [zero_add] at h
  have hm : u (m * (2 * π)) = u (2 * π) ^ m := by
    induction m with
    | zero => simpa using PropertyP.transport_zero hβ.continuous
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hu', ih, pow_succ]
  rw [hm]

section Sphere

variable {A : Form} {c : ℝ → ℍ[ℝ]}

/-- The holonomy is the parallel transport over one turn. -/
theorem IsAdjointFrame.holonomyAround_eq (hc : ContDiff ℝ ∞ c) (h1 : ∀ τ, ‖c τ‖ = 1)
    (hR : ∀ τ, IsAdjointFrame (radialForm A) c R τ) : holonomyAround A c =
      PropertyP.transport (fun τ => radialForm A (c τ) (deriv c τ)) (2 * π) := by
  have hα := isImaginaryPath hc hR
  rw [show (fun τ => radialForm A (c τ) (deriv c τ)) = alongCurve A c from
    funext fun τ => (alongCurve_eq_radialForm A c (h1 τ)).symm] at hα ⊢
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_bound_of_continuousOn
    hα.continuous.continuousOn
  exact holonomyAround_eq_of_solution (fun τ hτ => hK τ (Ico_subset_Icc_self hτ))
    (PropertyP.transport_zero hα.continuous) fun τ => by
      simpa only [neg_mul] using PropertyP.hasDerivAt_transport hα.continuous τ

/-- **Parallel frames along closed curves on the sphere**: after `m` turns a frame is conjugated by
the `m`-th power of the holonomy. -/
theorem IsAdjointFrame.apply_mul_two_pi_radialForm (hc : ContDiff ℝ ∞ c) (h1 : ∀ τ, ‖c τ‖ = 1)
    (hper : ∀ τ, c (τ + 2 * π) = c τ) (hR : ∀ τ, IsAdjointFrame (radialForm A) c R τ) (m : ℕ)
    (q : ℍ[ℝ]) : (R (m * (2 * π))).1 q =
      holonomyAround A c ^ m * (R 0).1 q * star (holonomyAround A c ^ m) := by
  rw [holonomyAround_eq hc h1 hR]
  exact apply_mul_two_pi hc hper hR m q

end Sphere

end FurtherProofs.InstantonKnot
