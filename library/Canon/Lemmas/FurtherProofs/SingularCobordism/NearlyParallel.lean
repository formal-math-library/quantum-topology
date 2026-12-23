/-
Nearly parallel frames over a cobordism along closed curves.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.CylinderForm

/-!
# Nearly parallel frames along closed curves

A frame of the adjoint bundle along a closed curve whose covariant derivative is bounded by `ε` is,
after some turns, conjugated by the power of the holonomy, up to `ε` times the time.  For `ε = 0`
these are the parallel frames of
`FurtherProofs.InstantonKnot.IsAdjointFrame.apply_mul_two_pi_cylinderForm`.

## Main results

* `FurtherProofs.InstantonKnot.norm_sub_conj_transport_le`: sections along curves.
* `FurtherProofs.InstantonKnot.norm_apply_mul_two_pi_sub_le`: frames along closed curves.
-/

open scoped Quaternion ContDiff Real
open SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.PropertyP (IsImaginaryPath transport)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {b : ℝ → ℍ[ℝ]}

/-- The parallel transport of a periodic connection over some periods. -/
private theorem transport_natCast_mul (hb : IsImaginaryPath b) {T : ℝ}
    (hT : Function.Periodic b T) (m : ℕ) : transport b (m * T) = transport b T ^ m := by
  have h (s) : transport b (s + T) = transport b s * transport b T := by
    simpa using hb.eq_transport_mul (u := fun s => transport b (s + T)) (fun s => by
      simpa only [hT s] using
        (PropertyP.hasDerivAt_transport hb.continuous (s + T)).comp_add_const s T) s
  induction m with
  | zero => simpa using PropertyP.transport_zero hb.continuous
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih, pow_succ]

/-- A section whose covariant derivative is at most `C` differs from the parallel section with the
same value at `0` by at most `C` times the time. -/
theorem norm_sub_conj_transport_le (hb : IsImaginaryPath b) {f : ℝ → ℍ[ℝ]} {C : ℝ}
    (hf : ∀ τ, ∃ f', HasDerivAt f f' τ ∧ ‖f' + ⁅b τ, f τ⁆‖ ≤ C) {T : ℝ} (hT : 0 ≤ T) :
    ‖f T - transport b T * f 0 * star (transport b T)‖ ≤ C * T := by
  choose f' hf' hC using hf
  have h (τ) : HasDerivAt (fun s => star (transport b s) * f s * transport b s)
      (star (transport b τ) * (f' τ + ⁅b τ, f τ⁆) * transport b τ) τ := by
    refine (((hb.hasDerivAt_star_transport τ).mul (hf' τ)).mul
      (PropertyP.hasDerivAt_transport hb.continuous τ)).congr_deriv ?_
    change (star (transport b τ) * b τ * f τ + star (transport b τ) * f' τ) * transport b τ +
      star (transport b τ) * f τ * -(b τ * transport b τ) = _
    rw [Ring.lie_def]
    noncomm_ring
  have h1 := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun τ _ => (h τ).hasDerivWithinAt) (fun τ _ => by
      rw [norm_mul, norm_mul, Quaternion.norm_star, hb.norm_transport, one_mul, mul_one]
      exact hC τ) (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT)
  rw [PropertyP.transport_zero hb.continuous, star_one, one_mul, mul_one, sub_zero,
    Real.norm_of_nonneg hT] at h1
  refine le_of_eq_of_le ?_ h1
  have h2 : f T - transport b T * f 0 * star (transport b T) = transport b T *
      (star (transport b T) * f T * transport b T - f 0) * star (transport b T) := by
    calc
      _ = transport b T * star (transport b T) * f T * (transport b T * star (transport b T)) -
          transport b T * f 0 * star (transport b T) := by
        rw [hb.transport_mul_star, one_mul, mul_one]
      _ = _ := by noncomm_ring
  rw [h2, norm_mul, norm_mul, Quaternion.norm_star, hb.norm_transport, one_mul, mul_one]

/-- **Nearly parallel frames along closed curves** over `ℝ × S³`: after `m` turns a frame with
covariant derivative at most `ε` is conjugated by the `m`-th power of the holonomy, up to `ε` times
the time. -/
theorem norm_apply_mul_two_pi_sub_le {A : PairPath} {c : ℝ → ℝ × ℍ[ℝ]} {R : ℝ → automorphisms}
    {ε : ℝ} (hc : ContDiff ℝ ∞ c) (h1 : ∀ τ, ‖(c τ).2‖ = 1) (hper : ∀ τ, c (τ + 2 * π) = c τ)
    (hi : IsImaginaryPath fun τ => cylinderForm A (c τ) (deriv c τ))
    (hR : ∀ τ q, ∃ R', HasDerivAt (fun s => (R s).1 q) R' τ ∧
      ‖R' + ⁅cylinderForm A (c τ) (deriv c τ), (R τ).1 q⁆‖ ≤ ε * ‖q‖) (m : ℕ) (q : ℍ[ℝ]) :
    ‖holonomyCylinder A c‖ = 1 ∧ ‖(R (m * (2 * π))).1 q -
      holonomyCylinder A c ^ m * (R 0).1 q * star (holonomyCylinder A c ^ m)‖ ≤
        ε * (m * (2 * π)) * ‖q‖ := by
  rw [holonomyCylinder_eq (hc.differentiable (by simp)) h1 hi]
  refine ⟨hi.norm_transport _, ?_⟩
  have h2 : Function.Periodic (fun τ => cylinderForm A (c τ) (deriv c τ)) (2 * π) := fun τ => by
    have h : deriv c (τ + 2 * π) = deriv c τ := by
      rw [← deriv_comp_add_const, funext hper]
    simp only [h, hper]
  rw [← transport_natCast_mul hi h2, mul_right_comm]
  exact norm_sub_conj_transport_le hi (fun τ => hR τ q) (by positivity)

end FurtherProofs.InstantonKnot
