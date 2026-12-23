/-
Connections on the plane which are periodic up to anticommuting gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TwoDiscs
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square

/-!
# Periodic connections on the plane

A connection on a bundle over a torus is a connection on the plane which is periodic up to gauge
transformations.  If these anticommute, no section is nearly parallel where the curvature is small.

## Main results

* `FurtherProofs.InstantonKnot.norm_le_of_gaugeForm`: sections are bounded by their covariant
  derivatives along the two loops through a point.
* `FurtherProofs.InstantonKnot.pi_le_of_gaugeForm`: the curvature where a section is parallel.
-/

open scoped ContDiff Quaternion Real
open Set MeasureTheory
open FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function along a path changes by its covariant derivative. -/
private theorem norm_mul_transport_sub_le {b v v' : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (hv : ∀ s, HasDerivAt v (v' s) s) (hv' : Continuous v') {q : ℍ[ℝ]} (hq : ‖q‖ = 1)
    (h : q * v 1 = v 0 * q) :
    ‖v 0 * (q * transport b 1) - q * transport b 1 * v 0‖ ≤
      ∫ s in (0 : ℝ)..1, ‖v' s + ⁅b s, v s⁆‖ := by
  have h1 (s : ℝ) : HasDerivAt (fun s => star (transport b s) * v s * transport b s)
      (star (transport b s) * (v' s + ⁅b s, v s⁆) * transport b s) s := by
    refine (((hb.hasDerivAt_star_transport s).mul (hv s)).mul
      (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    rw [Ring.lie_def, Pi.mul_apply]
    noncomm_ring
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have h2 := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    (fun s _ => (h1 s).continuousAt.continuousWithinAt)
    (fun s _ => (h1 s).differentiableAt.differentiableWithinAt)
    (B := fun s => ‖v' s + ⁅b s, v s⁆‖) (.of_forall fun s _ => by
      rw [(h1 s).deriv, norm_mul, norm_mul, norm_star, hb.norm_transport, one_mul, mul_one])
    (by
      have := hb.continuous
      simp only [Ring.lie_def]
      exact (by fun_prop : Continuous _).intervalIntegrable _ _)
  refine le_trans (le_of_eq ?_) h2
  have h3 : v 0 * (q * transport b 1) - q * transport b 1 * v 0 = q * transport b 1 * (star
      (transport b 1) * v 1 * transport b 1 - star (transport b 0) * v 0 * transport b 0) := by
    have h4 : q * transport b 1 * (star (transport b 1) * v 1 * transport b 1) =
        q * (transport b 1 * star (transport b 1)) * v 1 * transport b 1 := by
      simp only [mul_assoc]
    rw [transport_zero hb.continuous, star_one, one_mul, mul_one, mul_sub, h4,
      hb.transport_mul_star, mul_one, h, mul_assoc (v 0)]
  rw [h3, norm_mul, norm_mul, hq, hb.norm_transport, one_mul, one_mul]

/-- The transports of a connection and of its transform. -/
private theorem mul_transport_gaugeForm {b b' q q' : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (hb' : Continuous b') (hq : ∀ s, HasDerivAt q (q' s) s)
    (h : ∀ s, q s * b' s = b s * q s + q' s) :
    q 1 * transport b' 1 = transport b 1 * q 0 := by
  have h1 := hb.eq_transport_mul (u := fun s => q s * transport b' s) (fun s => by
    refine ((hq s).mul (hasDerivAt_transport hb' s)).congr_deriv ?_
    rw [mul_neg, ← mul_assoc (q s), h]
    noncomm_ring) 1
  simpa [transport_zero hb'] using h1

section Square

variable {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hα : IsConnectionOn α univ) {p q : ℝ × ℝ → ℍ[ℝ]}
  (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (hp1 : ∀ z, ‖p z‖ = 1) (hq1 : ∀ z, ‖q z‖ = 1)
  (hαp : ∀ t, α (1, t) = gaugeForm p α (0, t)) (hαq : ∀ s, α (s, 1) = gaugeForm q α (s, 0))
  (hpq : p (0, 0) * q (1, 0) = -(q (0, 0) * p (0, 1)))
include hα hp hq hp1 hq1 hαp hαq hpq

/-- The holonomies of the two loops through the corner of a square whose opposite sides correspond
under gauge transformations which anticommute. -/
private theorem exists_holonomies : ∃ c d w : ℍ[ℝ], ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ ‖w‖ = 1 ∧
    c * d + d * c = w * (transport (fun t => α (1, t) (0, 1)) 1 *
      transport (fun s => α (s, 0) (1, 0)) 1 - transport (fun s => α (s, 1) (1, 0)) 1 *
        transport (fun t => α (0, t) (0, 1)) 1) ∧
    ∀ f : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ 1 f → p (0, 0) * f (1, 0) = f (0, 0) * p (0, 0) →
      q (0, 0) * f (0, 1) = f (0, 0) * q (0, 0) →
        ‖f (0, 0) * c - c * f (0, 0)‖ ≤ (∫ s in (0 : ℝ)..1,
          ‖fderiv ℝ f (s, 0) (1, 0) + ⁅α (s, 0) (1, 0), f (s, 0)⁆‖) ∧
        ‖f (0, 0) * d - d * f (0, 0)‖ ≤ ∫ t in (0 : ℝ)..1,
          ‖fderiv ℝ f (0, t) (0, 1) + ⁅α (0, t) (0, 1), f (0, t)⁆‖ := by
  have hx (t s : ℝ) : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hy (s t : ℝ) : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd {g : ℝ × ℝ → ℍ[ℝ]} (hg : Differentiable ℝ g) {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
      (hc : ∀ s, HasDerivAt c v s) (s : ℝ) : HasDerivAt (fun s => g (c s)) (fderiv ℝ g (c s) v) s :=
    (hg (c s)).hasFDerivAt.comp_hasDerivAt s (hc s)
  have hpath {c : ℝ → ℝ × ℝ} (hc : Continuous c) (v : ℝ × ℝ) := hα.isImaginaryPath hc v
  have hgauge {g : ℝ × ℝ → ℍ[ℝ]} (hg : ∀ z, ‖g z‖ = 1) (z v : ℝ × ℝ) :
      g z * gaugeForm g α z v = α z v * g z + fderiv ℝ g z v := by
    have h0 : g z ≠ 0 := norm_ne_zero_iff.1 (by simp [hg])
    rw [gaugeForm_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h0]
  have h0 := hpath (c := fun s => (s, 0)) (by fun_prop) (1, 0)
  have h1 := hpath (c := fun t => (0, t)) (by fun_prop) (0, 1)
  have h2 := mul_transport_gaugeForm h1
    (hpath (c := fun t => (1, t)) (by fun_prop) (0, 1)).continuous
    (hd hp (hy 0)) fun t => by rw [hαp, hgauge hp1]
  have h3 := mul_transport_gaugeForm h0
    (hpath (c := fun s => (s, 1)) (by fun_prop) (1, 0)).continuous
    (hd hq (hx 0)) fun s => by rw [hαq, hgauge hq1]
  refine ⟨p (0, 0) * transport (fun s => α (s, 0) (1, 0)) 1,
    q (0, 0) * transport (fun t => α (0, t) (0, 1)) 1, q (0, 0) * p (0, 1), ?_, ?_, ?_, ?_,
    fun f hf hfp hfq => ⟨?_, ?_⟩⟩
  · rw [norm_mul, hp1, h0.norm_transport, one_mul]
  · rw [norm_mul, hq1, h1.norm_transport, one_mul]
  · rw [norm_mul, hq1, hp1, one_mul]
  · have e (x y z w : ℍ[ℝ]) : x * y * (z * w) = x * (y * z) * w := by simp only [mul_assoc]
    rw [mul_sub, e _ (p (0, 1)) _ (transport _ _), h2, neg_eq_iff_eq_neg.1 hpq.symm, neg_mul,
      e _ (q (1, 0)) _ (transport _ _), h3, sub_neg_eq_add, add_comm]
    simp only [mul_assoc]
  · have hf' := hf.continuous_fderiv one_ne_zero
    exact norm_mul_transport_sub_le h0 (hd (hf.differentiable one_ne_zero) (hx 0)) (by fun_prop)
      (hp1 _) hfp
  · have hf' := hf.continuous_fderiv one_ne_zero
    exact norm_mul_transport_sub_le h1 (hd (hf.differentiable one_ne_zero) (hy 0)) (by fun_prop)
      (hq1 _) hfq

variable {f : ℝ × ℝ → ℍ[ℝ]} (hf : ContDiff ℝ 1 f) (hf0 : (f (0, 0)).re = 0)
  (hfp : p (0, 0) * f (1, 0) = f (0, 0) * p (0, 0))
  (hfq : q (0, 0) * f (0, 1) = f (0, 0) * q (0, 0))
include hf hf0 hfp hfq

/-- **Sections over a square** whose opposite sides correspond under gauge transformations which
anticommute. -/
theorem norm_le_of_gaugeForm
    (hF : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ ≤ 1) :
    ‖f (0, 0)‖ ≤ (∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (s, 0) (1, 0) + ⁅α (s, 0) (1, 0), f (s, 0)⁆‖) +
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (0, t) (0, 1) + ⁅α (0, t) (0, 1), f (0, t)⁆‖ := by
  obtain ⟨c, d, w, hc, hd, hw, h, h'⟩ := exists_holonomies hα hp hq hp1 hq1 hαp hαq hpq
  refine (norm_le_of_norm_anticommutator_le hf0 hc hd ?_).trans
    (add_le_add (h' f hf hfp hfq).1 (h' f hf hfp hfq).2)
  rw [h, norm_mul, hw, one_mul]
  exact (norm_transport_mul_sub_le hα).trans hF

/-- **The curvature over a square** whose opposite sides correspond under gauge transformations
which anticommute, for a connection with a parallel section. -/
theorem pi_le_of_gaugeForm (hne : f (0, 0) ≠ 0)
    (hpar : ∀ z v, fderiv ℝ f z v + ⁅α z v, f z⁆ = 0) :
    π ≤ ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖formCurvature α (s, t) (1, 0) (0, 1)‖ := by
  obtain ⟨c, d, w, hc, hd, hw, h, h'⟩ := exists_holonomies hα hp hq hp1 hq1 hαp hαq hpq
  obtain ⟨h1, h2⟩ := h' f hf hfp hfq
  simp only [hpar, norm_zero, intervalIntegral.integral_zero, norm_le_zero_iff, sub_eq_zero]
    at h1 h2
  -- the holonomies commute, as both of them commute with the section
  have h3 : c * d = d * c := by
    have e {u : ℍ[ℝ]} (hu : f (0, 0) * u = u * f (0, 0)) :
        ‖f (0, 0)‖ ^ 2 • u - f (0, 0) * u * f (0, 0) = (2 * ‖f (0, 0)‖ ^ 2) • u := by
      have h4 := Quaternion.self_mul_star (f (0, 0))
      rw [Quaternion.star_eq_neg.2 hf0, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h4
      rw [hu, mul_assoc, neg_eq_iff_eq_neg.1 h4, mul_neg, sub_neg_eq_add,
        Quaternion.mul_coe_eq_smul, sq, two_mul, add_smul]
    have h4 := commute_projection hf0 c d
    rw [e h1, e h2, smul_mul_smul_comm, smul_mul_smul_comm] at h4
    have h5 : ‖f (0, 0)‖ ≠ 0 := norm_ne_zero_iff.2 hne
    exact smul_right_injective _ (by positivity) h4
  -- so the two ways round the square are opposite
  obtain ⟨z, z', hz', hz, hz0, hz1⟩ := exists_path_transport hα
  have h4 := hα.isImaginaryPath (c := fun s => (s, 1)) (by fun_prop) (1, 0)
  rw [← hz0, ← hz1, ← mul_sub, h3, ← two_smul ℝ] at h
  have h5 : ‖z 1 - z 0‖ = 2 := by
    simpa [norm_smul, hc, hd, hw, h4.norm_transport] using (congrArg norm h).symm
  have h6 : z 1 = -z 0 := by
    have h7 := parallelogram_law_with_norm ℝ (z 1) (z 0)
    rw [h5, (hz 1).2.1, (hz 0).2.1] at h7
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (by nlinarith [norm_nonneg (z 1 + z 0)]))
  refine (pi_le_integral_norm_deriv zero_le_one (fun s _ => (hz s).1) hz'.continuousOn
    (fun s _ => (hz s).2.1) h6).trans (intervalIntegral.integral_mono zero_le_one
      (hz'.norm.intervalIntegrable _ _) ?_ fun s => (hz s).2.2)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_formCurvature (contDiffOn_univ.1 hα.contDiffOn) (1, 0) (0, 1)).norm _
      _).intervalIntegrable _ _

end Square

end FurtherProofs.InstantonKnot
