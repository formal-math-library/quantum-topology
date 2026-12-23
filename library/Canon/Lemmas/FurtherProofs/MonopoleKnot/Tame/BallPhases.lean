/-
Phases of functions of modulus one on a ball from averages over segments.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SegmentBound
import Mathlib.Topology.Separation.Lemmas

/-!
# Phases on a ball

On a ball of three-space a function without zeros whose logarithmic derivative is `i θ`, with a real
one-form `θ`, is a multiple of `exp (i T)`, where `T x` is the average of the integrals of `θ` over
the segments that end at `x`.

## Main results

* `FurtherProofs.MonopoleKnot.eq_of_exp_eq`: continuous phases of a constant are constant.
* `FurtherProofs.MonopoleKnot.exists_phase_ball`: the phase.
-/

open scoped ContDiff Topology
open MeasureTheory Set Metric

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A continuous phase of a constant is constant on a connected set. -/
theorem eq_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) {c : ℂ}
    (h : ∀ x ∈ S, Complex.exp (f x * Complex.I) = c) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  refine (countable_range fun m : ℤ => f x + m * (2 * Real.pi)).isTotallyDisconnected (f '' S) ?_
    (hS.image _ hf) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h z hz).trans (h x hx).symm)
  refine ⟨m, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
  rw [hm]
  push_cast
  ring

variable {z₀ : Space} {r : ℝ} {G : Space → ℂ} {θ : Space × Space → ℝ}

/-- The quotient of the values at the ends of a segment. -/
private theorem apply_sub_eq (hθ : Continuous θ) (hG : ∀ z ∈ ball z₀ r, DifferentiableAt ℝ G z)
    (hd : ∀ z ∈ ball z₀ r, ∀ v, fderiv ℝ G z v = Complex.I * θ (v, z) * G z) {x w : Space}
    (hx : x ∈ ball z₀ r) (hw : x - w ∈ ball z₀ r) :
    G x = G (x - w) * Complex.exp ((∫ t in Icc (0 : ℝ) 1, θ (w, x - t • w)) * Complex.I) := by
  have hc : Continuous fun t : ℝ => θ (w, x - t • w) := hθ.comp (by fun_prop)
  have hm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x - t • w ∈ ball z₀ r := by
    have h := convex_ball z₀ r hx hw (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert h using 1
    module
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => G (x - t • w) *
      Complex.exp ((∫ s in (0 : ℝ)..t, θ (w, x - s • w) : ℝ) * Complex.I)) 0 t := by
    have h2 : HasDerivAt (fun t : ℝ => G (x - t • w)) (fderiv ℝ G (x - t • w) (-w)) t :=
      (hG _ (hm ht)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const w).const_sub x)
    have h3 := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.ofReal_comp.mul_const
      Complex.I).cexp
    refine (h2.mul h3).congr_deriv ?_
    rw [map_neg, hd _ (hm ht)]
    ring
  have h2 := constant_of_has_deriv_right_zero
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, zero_smul, sub_zero, intervalIntegral.integral_same, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one] at h2
  rw [← h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- **The phase on a ball.** -/
theorem exists_phase_ball (hθ : Continuous θ) (hG : ∀ z ∈ ball z₀ r, DifferentiableAt ℝ G z)
    (hG0 : ∀ z ∈ ball z₀ r, G z ≠ 0)
    (hd : ∀ z ∈ ball z₀ r, ∀ v, fderiv ℝ G z v = Complex.I * θ (v, z) * G z) {ρ : Space → ℝ}
    (hρ : Continuous ρ) (hρr : tsupport ρ ⊆ ball z₀ r) (hρ1 : ∫ x, ρ x = 1) {R : ℝ}
    (hR : 2 * r ≤ R) : ∃ c : ℂ, ∀ x ∈ ball z₀ r, G x = c * Complex.exp
      ((∫ q in segments R, ρ (x - q.1) * θ (q.1, x - q.2 • q.1)) * Complex.I) := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, fun x hx => absurd hx (by simp [ball_eq_empty.2 hr])⟩
  have hz₀ : z₀ ∈ ball z₀ r := mem_ball_self hr
  -- the integral over the segment from `y` to `x`
  set D : Space → Space → ℝ := fun x y => ∫ t in Icc (0 : ℝ) 1, θ (x - y, x - t • (x - y)) with hD
  have hDc : Continuous fun p : Space × Space => D p.1 p.2 :=
    continuous_parametric_integral_of_continuous (f := fun (p : Space × Space) (t : ℝ) =>
      θ (p.1 - p.2, p.1 - t • (p.1 - p.2))) (hθ.comp (by fun_prop)) isCompact_Icc
  have hDG {x y : Space} (hx : x ∈ ball z₀ r) (hy : y ∈ ball z₀ r) :
      G x = G y * Complex.exp (D x y * Complex.I) := by
    have h := apply_sub_eq hθ hG hd hx (w := x - y) (by rwa [sub_sub_cancel])
    rwa [sub_sub_cancel] at h
  have hcocycle {x y : Space} (hx : x ∈ ball z₀ r) (hy : y ∈ ball z₀ r) :
      D x y = D x z₀ - D y z₀ := by
    have h0 : D z₀ z₀ = 0 := by
      have h := hd z₀ hz₀ 0
      rw [map_zero, eq_comm, mul_eq_zero, mul_eq_zero] at h
      have h1 : θ (0, z₀) = 0 := Complex.ofReal_eq_zero.1
        ((h.resolve_right (hG0 z₀ hz₀)).resolve_left Complex.I_ne_zero)
      simp [hD, h1]
    have h := eq_of_exp_eq (S := ball z₀ r ×ˢ ball z₀ r) (c := 1)
      (f := fun p => D p.1 p.2 - (D p.1 z₀ - D p.2 z₀))
      ((convex_ball z₀ r).isPreconnected.prod (convex_ball z₀ r).isPreconnected)
      (hDc.sub ((hDc.comp (continuous_fst.prodMk continuous_const)).sub
        (hDc.comp (continuous_snd.prodMk continuous_const)))).continuousOn
      (fun p hp => by
        have h1 := hDG hp.1 hp.2
        rw [hDG hp.1 hz₀, hDG hp.2 hz₀, mul_assoc] at h1
        push_cast
        rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, mul_left_cancel₀ (hG0 z₀ hz₀) h1]
        field_simp [Complex.exp_ne_zero]) (mk_mem_prod hx hy) (mk_mem_prod hz₀ hz₀)
    simp only [h0, sub_self] at h
    linarith
  refine ⟨G z₀ * Complex.exp ((∫ y, ρ y * D y z₀) * Complex.I), fun x hx => ?_⟩
  have hc : Continuous fun q : Space × ℝ => ρ (x - q.1) * θ (q.1, x - q.2 • q.1) :=
    (hρ.comp (by fun_prop)).mul (hθ.comp (by fun_prop))
  have hi {f : Space → ℝ} (hf : Continuous f) : Integrable fun y => ρ y * f y :=
    (hρ.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.mul_right
      ((isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport ρ)
        (hρr.trans ball_subset_closedBall)))
  have h0 {y : Space} (hy : y ∉ ball z₀ r) : ρ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (hρr h)
  have key : ∫ q in segments R, ρ (x - q.1) * θ (q.1, x - q.2 • q.1) =
      D x z₀ - ∫ y, ρ y * D y z₀ := by
    rw [segments, Measure.volume_eq_prod, setIntegral_prod _
      (hc.continuousOn.integrableOn_compact (isCompact_segments R))]
    have h1 (w : Space) : ∫ t in Icc (0 : ℝ) 1, ρ (x - w) * θ (w, x - t • w) =
        ρ (x - w) * (D x z₀ - D (x - w) z₀) := by
      rw [integral_const_mul]
      by_cases hw : x - w ∈ ball z₀ r
      · rw [← hcocycle hx hw, hD]
        simp only [sub_sub_cancel]
      · rw [h0 hw, zero_mul, zero_mul]
    simp only [h1]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_,
      integral_sub_left_eq_self (fun y => ρ y * (D x z₀ - D y z₀)) volume x]
    · simp only [mul_sub]
      rw [integral_sub (hi (f := fun _ => D x z₀) continuous_const) (hi (f := fun y => D y z₀)
        (hDc.comp (continuous_id.prodMk continuous_const))), integral_mul_const, hρ1, one_mul]
    · rw [h0 fun h => hw ?_, zero_mul]
      rw [mem_closedBall_zero_iff]
      rw [mem_ball_iff_norm] at h hx
      have h2 := norm_sub_le (x - z₀) (x - w - z₀)
      rw [show x - z₀ - (x - w - z₀) = w by abel] at h2
      linarith
  rw [key, hDG hx hz₀, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

end FurtherProofs.MonopoleKnot
