import Canon.Lemmas.FurtherTheory.StateIntegral.PhiPlane
import Canon.Lemmas.StateIntegral.PhiContinuation

/-!
# The quantum dilogarithm at a rational point, beyond the edge of its strip

For positive integers `M` and `N` let `b = √(M / N)`. In the coordinate `X` of the points
`X / (2π√(MN)) + i (b + b⁻¹) / 2` the strip of Faddeev's quantum dilogarithm `Φ_b` ends at
`Im X = 0`. The function `StateIntegral.bandPhi` continues `Φ_b` across this edge by one step of a
functional equation. It is compared with the continuation `Complex.faddeevPhi` to the whole plane.

## Main results

* `Published.Links.BandDilogarithm.bandPhi_eq_faddeevPhi`: the two functions agree for
  `Im X > -2πN`, so in particular for `|Im X| < 2π`.
* `Published.Links.BandDilogarithm.bandPhi_ne_faddeevPhi`: they differ at `X = -2πiN`.
-/

open Complex Filter Topology StateIntegral FurtherTheory.QuantumDilogarithm
open scoped Real

namespace Published.Links.BandDilogarithm

/-- The reciprocal of the quantum dilogarithm is continuous above the lower edge of the strip. -/
theorem continuousAt_inv_faddeevPhi {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : -((b + b⁻¹) / 2) < z.im) :
    ContinuousAt (fun u => (faddeevPhi b u)⁻¹) z := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |z.im - n * phiStep b| < (b + b⁻¹) / 2 := by
    rcases le_or_gt 0 z.im with h | h
    · exact ⟨_, by simpa [abs_of_nonneg h] using abs_sub_floor_mul_lt hb z.im⟩
    · exact ⟨0, by simpa [abs_of_neg h] using neg_lt.1 hz⟩
  refine ContinuousAt.congr ?_ ((exists_inv_eventually_eq hb hn).mono fun u hu => hu.symm)
  refine ContinuousAt.div (by fun_prop) ?_ (exp_ne_zero _)
  exact (analyticAt_exp_phiLog hb (by rwa [im_sub_natCast_mul])).continuousAt.comp
    (f := fun u : ℂ => u - (n : ℂ) * phiStep b * I) (by fun_prop)

/-- The functional equation of the reciprocal of the quantum dilogarithm holds at every point above
the lower edge of the strip. -/
theorem inv_faddeevPhi_add_half {b : ℝ} (hb : 0 < b) {u : ℂ}
    (hu : -((b + b⁻¹) / 2) < (u - b / 2 * I).im) :
    (faddeevPhi b (u + b / 2 * I))⁻¹ =
      (1 + exp (2 * π * b * u)) * (faddeevPhi b (u - b / 2 * I))⁻¹ := by
  have h1 : ContinuousAt (fun v => (faddeevPhi b (v + b / 2 * I))⁻¹) u :=
    ContinuousAt.comp (f := fun v => v + b / 2 * I)
      (continuousAt_inv_faddeevPhi hb (by simp at hu ⊢; linarith)) (by fun_prop)
  have h2 : ContinuousAt
      (fun v => (1 + exp (2 * π * b * v)) * (faddeevPhi b (v - b / 2 * I))⁻¹) u :=
    ContinuousAt.mul (by fun_prop) (ContinuousAt.comp (f := fun v => v - b / 2 * I)
      (continuousAt_inv_faddeevPhi hb hu) (by fun_prop))
  have hd : HasDerivAt (fun v : ℂ => 1 + exp (2 * π * b * v))
      (exp (2 * π * b * u) * (2 * π * b)) u := by
    simpa using (((hasDerivAt_id u).const_mul (2 * π * b : ℂ)).cexp.const_add 1)
  have hne : exp (2 * π * b * u) * (2 * π * b) ≠ 0 := by
    simp [Real.pi_ne_zero, hb.ne']
  refine tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
    ((h2.tendsto.mono_left nhdsWithin_le_nhds).congr' (f₁ := _) ?_) (l := 𝓝[≠] u)
  filter_upwards [eventually_sub_half hb (.inl rfl) u, hd.eventually_ne hne (c := 0)] with v hv h0
  rw [hv, mul_inv, mul_inv_cancel_left₀ h0]

/-- For positive integers `M` and `N` and every `X` with imaginary part above `-2πN`, the function
`StateIntegral.bandPhi M N` at `X` is the quantum dilogarithm `Complex.faddeevPhi b` with
`b = √(M / N)` at the point `X / (2π√(MN)) + i (b + b⁻¹) / 2`. The band `|Im X| < 2π` lies in this
half-plane. -/
theorem bandPhi_eq_faddeevPhi {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {X : ℂ}
    (hX : -(2 * π * N) < X.im) :
    bandPhi M N X = faddeevPhi √(M / N)
      (X / (2 * π * √(M * N)) + ((√(M / N) + (√(M / N))⁻¹) / 2 : ℝ) * I) := by
  have hb := ratB_pos hM hN
  have hs := ratS_pos hM hN
  have hs0 : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : (ratB M N : ℂ) = M / ratS M N := by exact_mod_cast congrArg ofReal (ratB_eq_div hM hN)
  have h2 : (ratB M N : ℂ)⁻¹ = N / ratS M N := by
    exact_mod_cast congrArg ofReal (ratB_inv_eq_div hM hN)
  have hss : (ratS M N : ℂ) * ratS M N = M * N := by
    exact_mod_cast congrArg ofReal (ratS_mul_self M N)
  set u : ℂ := X / (2 * π * ratS M N) + (ratB M N : ℂ)⁻¹ / 2 * I with hu
  have hlow : u - ratB M N / 2 * I = ratPoint M N (bandArg M N (X - 2 * π * I * M)) := by
    rw [hu, ratPoint, bandArg, h2, h1]
    field_simp
    ring
  have hexp : 1 + exp (2 * π * ratB M N * u) = 1 - exp (X / N) := by
    have : 2 * π * ratB M N * u = X / N + π * I := by
      rw [hu, h2, h1]
      field_simp
      linear_combination (-(X + N * π * I)) * hss
    rw [this, exp_add, exp_pi_mul_I]
    ring
  have him : -((ratB M N + (ratB M N)⁻¹) / 2) < (u - ratB M N / 2 * I).im := by
    rw [hlow, ratPoint_im, bandArg_im, lt_div_iff₀ (by positivity), ratB_inv_eq_div hM hN,
      ratB_eq_div hM hN]
    have : (X - 2 * π * I * M).im = X.im - 2 * π * M := by simp
    rw [this, show -((M / ratS M N + N / ratS M N) / 2) * (2 * π * ratS M N) = -(π * (M + N)) by
      field_simp]
    linarith
  have h := inv_faddeevPhi_add_half hb him
  rw [hexp, hlow] at h
  rw [bandPhi, shiftedPhi]
  change _ = faddeevPhi (ratB M N) (X / (2 * π * ratS M N) +
    ((ratB M N + (ratB M N)⁻¹) / 2 : ℝ) * I)
  rw [show X / (2 * π * ratS M N) + ((ratB M N + (ratB M N)⁻¹) / 2 : ℝ) * I =
    u + ratB M N / 2 * I by rw [hu]; push_cast; ring, ← inv_inj, h, inv_div, div_eq_mul_inv]

/-- At the point `X = -2πiN`, on the edge of the half-plane, `StateIntegral.bandPhi` has the default
value `0` and `Complex.faddeevPhi` does not vanish. -/
theorem bandPhi_ne_faddeevPhi {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    bandPhi M N (-(2 * π * I * N)) ≠ faddeevPhi √(M / N)
      (-(2 * π * I * N) / (2 * π * √(M * N)) + ((√(M / N) + (√(M / N))⁻¹) / 2 : ℝ) * I) := by
  have h0 : bandPhi M N (-(2 * π * I * N)) = 0 := by
    rw [bandPhi, neg_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hN.ne'), exp_neg,
      exp_two_pi_mul_I, inv_one, sub_self, div_zero]
  have hb := ratB_pos hM hN
  have hz : -(2 * π * I * N) / (2 * π * ratS M N) = (-(ratB M N)⁻¹ : ℝ) * I := by
    have hs : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [ratB_inv_eq_div hM hN]
    push_cast
    field_simp
  rw [h0]
  refine (faddeevPhi_ne_zero hb ?_).symm
  change |(-(2 * π * I * N) / (2 * π * ratS M N) +
    ((ratB M N + (ratB M N)⁻¹) / 2 : ℝ) * I).im| < (ratB M N + (ratB M N)⁻¹) / 2
  rw [hz, add_im, im_ofReal_mul, im_ofReal_mul, I_im, mul_one, mul_one, abs_lt]
  constructor <;> linarith [inv_pos.2 hb]

end Published.Links.BandDilogarithm
