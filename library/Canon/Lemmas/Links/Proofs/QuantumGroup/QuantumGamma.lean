import Canon.Lemmas.Links.Proofs.QuantumGroup.QuantumGamma.Function
import Canon.Lemmas.Links.Proofs.QuantumGroup.QuantumGamma.Reciprocal
import Canon.Lemmas.StateIntegral.PeriodicLiouville

/-!
# The reciprocal of the quantum gamma function

The quantum gamma function `Γ_r` of a level `r` has the value `1` at `1` and satisfies
`Γ_r(z + 1) = [z] Γ_r(z)` with the quantum number `[z] = sin (πz / r) / sin (π / r)`.
`Published.QuantumGroup.quantumGamma` defines it by Faddeev's quantum dilogarithm. The proof of the
asymptotic formula for the quantum `6j`-symbols uses its reciprocal, which is given there by
Stirling's series: `QuantumGroup.SixJAsymptotic.invGamma`. That function is normalised by the sines
`sin (πz / r)` in place of the quantum numbers and has the value `r / π` at `1`.

The product of the first function and the second one, up to the change of normalisation, has the
period `1` and grows slowly on vertical lines. So it is constant.

## Main results

* `Published.Links.QuantumGamma.invGamma_eq_iff`: the second function is the reciprocal of the first
  one up to the normalisation, except at the integers `n ≥ r`.
* `Published.Links.QuantumGamma.invGamma_eq`: the same on the strip `|re z| < r`.
-/

noncomputable section

open Complex StateIntegral Published.QuantumGroup
open _root_.QuantumGroup.SixJAsymptotic

namespace Published.Links.QuantumGamma

variable {r : ℕ} {z : ℂ}

/-- For `0 < re z < r` the product of the two functions is an exponential. -/
theorem invGamma_mul_quantumGamma (hr : 2 ≤ r) (h0 : 0 < z.re) (h1 : z.re < r) :
    invGamma r z * ((Real.sin (Real.pi / r) : ℂ) ^ (z - 1) * quantumGamma r z) = r / Real.pi := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) < r := by linarith
  have hs : (Real.sin (Real.pi / r) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sin_pos hr1).ne'
  let H : ℂ → ℂ := fun z =>
    invGamma r z * ((Real.sin (Real.pi / r) : ℂ) ^ (z - 1) * quantumGamma r z)
  have hz : ∀ w : ℂ, 0 < w.re → w.re < r → w ∈ levelStrip r := fun w hw hw' =>
    show |w.re| < r by rwa [abs_of_pos hw]
  have hd : ∀ w : ℂ, 0 < w.re → w.re < r → DifferentiableAt ℂ H w := fun w hw hw' =>
    (differentiableAt_invGamma (hz w hw hw')).mul
      ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hs)).mul
        (differentiableAt_quantumGamma hr1 hw (by linarith)))
  have hper : ∀ w : ℂ, 0 < w.re → w.re + 1 < r → H w = H (w + 1) := fun w hw hw' => by
    have hv := hz w hw (by linarith)
    have h2 : sin (Real.pi * w / r) ≠ 0 := by
      rw [mul_div_assoc, ← exp_sinLog (div_mem_unitStrip hv) (div_ne_zero (fun h => by
        simp [h] at hw) (by exact_mod_cast (by omega : r ≠ 0)))]
      exact exp_ne_zero _
    simp only [H]
    rw [invGamma_eq_sin_mul hv (hz _ (by simp; linarith) (by simpa using hw')),
      show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, quantumGamma_add_one hr1 (by simpa using h2),
      add_sub_right_comm, cpow_add _ _ hs, cpow_one]
    field_simp
  obtain ⟨K, hK⟩ := exists_norm_invGamma_le hr
  obtain ⟨L, hL⟩ := exists_norm_quantumGamma_le hr'
  have hconst := eqOn_strip_of_periodic_of_growth (f := fun w => H (-I * w)) (b := 1) (lo := 0)
    (hi := r) (l := 1 / 2) (τ := Real.pi) one_pos (by norm_num) (by linarith) Real.pi_pos.le
    (by rw [div_one]; linarith [Real.pi_pos])
    (fun w hw hw' => (hd _ (by simpa using hw) (by simpa using hw')).comp w
      (f := fun w => -I * w) (by fun_prop))
    (fun w hw hw' => by
      have h2 := hper (-I * w - 1) (by simpa using hw') (by simpa using hw)
      rw [sub_add_cancel] at h2
      rw [← h2]
      congr 1
      push_cast
      linear_combination I_sq)
    ⟨K * L, fun w hw hw' => by
      have h2 := hK (-I * w) (by simpa using hw) (by simpa using hw'.trans (by norm_num))
      have h3 := hL (-I * w) (by simpa using hw) (by simpa using hw'.trans (by norm_num))
      rw [show (-I * w).im = -w.re by simp, abs_neg] at h2
      rw [norm_mul, mul_right_comm]
      exact mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)⟩
  have h2 := hconst (I * z) I (by simpa using h0) (by simpa using h1) (by simp) (by simpa using hr1)
  simp only [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at h2
  refine h2.trans ?_
  simp only [H]
  rw [invGamma_one hr, sub_self, cpow_zero, one_mul, quantumGamma_one (by omega), mul_one]

/-- The reciprocal of `Γ_r` in the normalisation by sines. -/
def sineRecip (r : ℕ) (z : ℂ) : ℂ :=
  r / Real.pi * (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) * (quantumGamma r z)⁻¹

theorem invGamma_eq_sineRecip (hr : 2 ≤ r) (h0 : 0 < z.re) (h1 : z.re < r) :
    invGamma r z = sineRecip r z := by
  have hs : (Real.sin (Real.pi / r) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (sin_pos (by exact_mod_cast (by omega : 1 < r))).ne'
  have h := invGamma_mul_quantumGamma hr h0 h1
  have h2 : (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) * (Real.sin (Real.pi / r) : ℂ) ^ (z - 1) =
      1 := by
    rw [← cpow_add _ _ hs, sub_add_sub_cancel, sub_self, cpow_zero]
  have h3 : quantumGamma r z ≠ 0 := fun h3 => by
    rw [h3, mul_zero, mul_zero, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · exact absurd h (Nat.cast_ne_zero.2 (by omega))
    · exact absurd h (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [sineRecip, ← div_eq_mul_inv, eq_div_iff h3, ← h]
  linear_combination -(invGamma r z * quantumGamma r z) * h2

theorem sineRecip_eq_sin_mul (hr : 2 ≤ r) (hz : sin (Real.pi * z / r) ≠ 0) :
    sineRecip r z = sin (Real.pi * z / r) * sineRecip r (z + 1) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hs : (Real.sin (Real.pi / r) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sin_pos hr1).ne'
  have h := quantumGamma_add_one (z := z) hr1 (by simpa using hz)
  rw [ofReal_natCast] at h
  rw [sineRecip, sineRecip, h, show 1 - z = 1 - (z + 1) + 1 by ring, cpow_add _ _ hs, cpow_one,
    mul_inv, inv_div]
  generalize sin (Real.pi * z / r) = S at *
  field_simp

theorem sin_ne_zero_of_ne_intCast (hr : 0 < r) (hz : ∀ k : ℤ, z ≠ k) :
    sin (Real.pi * z / r) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
  refine hz (k * r) ?_
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at hk
  push_cast
  linear_combination hk

/-- Off the integers the functions agree at `z` if and only if they agree at `z + 1`. -/
theorem eq_iff_add_one (hr : 2 ≤ r) (hz : ∀ k : ℤ, z ≠ k) :
    invGamma r z = sineRecip r z ↔ invGamma r (z + 1) = sineRecip r (z + 1) := by
  have hs := sin_ne_zero_of_ne_intCast (r := r) (by omega) hz
  rw [sineRecip_eq_sin_mul hr hs, invGamma_eq_sin_mul_of_ne (by omega) fun m n => ⟨fun h =>
      hz (-n - (m + 1) * r) (by push_cast; linear_combination h),
    fun h => hz ((m + 1) * r + n) (by push_cast; linear_combination -h)⟩,
    if_neg fun h => hz (r - 1) (by push_cast; linear_combination h), one_mul, mul_right_inj' hs]

/-- The functions agree off the integers. -/
theorem invGamma_eq_sineRecip_of_ne (hr : 2 ≤ r) (hz : ∀ k : ℤ, z ≠ k) :
    invGamma r z = sineRecip r z := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ k : ℤ, ∀ w : ℂ, (∀ l : ℤ, w ≠ l) →
      (invGamma r w = sineRecip r w ↔ invGamma r (w + k) = sineRecip r (w + k)) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro w hw
      rw [ih w hw, eq_iff_add_one hr fun l hl =>
        hw (l - n) (by push_cast at hl ⊢; linear_combination hl)]
      push_cast
      rw [add_assoc]
    | pred n ih =>
      intro w hw
      rw [ih w hw, eq_iff_add_one (z := w + ((-n - 1 : ℤ) : ℂ)) hr fun l hl =>
        hw (l + n + 1) (by push_cast at hl ⊢; linear_combination hl)]
      push_cast
      rw [add_assoc, sub_add_cancel]
  have h := (key (⌊z.re⌋ - 1) (z - (⌊z.re⌋ - 1 : ℤ)) fun l hl =>
    hz (l + (⌊z.re⌋ - 1)) (by push_cast at hl ⊢; linear_combination hl)).1
  rw [sub_add_cancel] at h
  refine h (invGamma_eq_sineRecip hr ?_ ?_)
  · have := Int.floor_le z.re
    simp
    linarith
  · have := Int.lt_floor_add_one z.re
    simp
    linarith

/-- **The reciprocal of the quantum gamma function.** For a natural number `r ≥ 2` the function
`QuantumGroup.SixJAsymptotic.invGamma r` is the reciprocal of the quantum gamma function
`Published.QuantumGroup.quantumGamma r`, up to the factor `(r / π) sin (π / r) ^ (1 - z)`, at all
complex numbers `z` except the integers `n ≥ r`. The formula of the first function gives another
number at these integers. -/
theorem invGamma_eq_iff (hr : 2 ≤ r) (z : ℂ) :
    invGamma r z = r / Real.pi * (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) * (quantumGamma r z)⁻¹ ↔
      ∀ n : ℕ, r ≤ n → z ≠ n := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  rw [← sineRecip]
  by_cases hz : ∀ k : ℤ, z ≠ k
  · exact iff_of_true (invGamma_eq_sineRecip_of_ne hr hz) fun n _ => by exact_mod_cast hz n
  push Not at hz
  obtain ⟨k, rfl⟩ := hz
  rcases le_or_gt k 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -m := ⟨k.natAbs, by omega⟩
    refine iff_of_true ?_ fun n hn h' => ?_
    · push_cast
      rw [invGamma_neg_natCast, sineRecip, (quantumGamma_natCast_eq_zero (by omega) m).1, inv_zero,
        mul_zero]
    · have h2 : (-m : ℤ) = n := by exact_mod_cast h'
      omega
  lift k to ℕ using h.le
  rw [Int.cast_natCast]
  rcases lt_or_ge k r with h1 | h1
  · refine iff_of_true (invGamma_eq_sineRecip hr (by simpa using h) (by simpa using h1)) ?_
    intro n hn h'
    have h2 : k = n := by exact_mod_cast h'
    omega
  refine iff_of_false (fun h2 => ?_) fun h2 => h2 k h1 rfl
  rcases h1.eq_or_lt with rfl | h1
  · have h3 : (0 : ℝ) < ((r : ℂ) - 1).re := by simp; linarith
    have h4 : ((r : ℂ) - 1).re < r := by simp
    have h5 : invGamma r (r - 1) ≠ 0 := fun h5 => by
      have h6 := invGamma_mul_quantumGamma hr h3 h4
      rw [h5, zero_mul, eq_comm, div_eq_zero_iff] at h6
      exact h6.elim (Nat.cast_ne_zero.2 (by omega)) (ofReal_ne_zero.2 Real.pi_ne_zero)
    have h6 := invGamma_eq_sin_mul_of_ne (r := r) (z := r - 1) (by omega) fun m n => by
      constructor <;> intro h'
      · have h7 : ((m : ℤ) + 1) * r + (r - 1) = -n := by exact_mod_cast h'
        nlinarith [(by omega : (2 : ℤ) ≤ r)]
      · have h7 : ((m : ℤ) + 1) * r - (r - 1) = -n := by exact_mod_cast h'
        nlinarith [(by omega : (2 : ℤ) ≤ r)]
    rw [if_pos (sub_add_cancel _ _), sub_add_cancel] at h6
    have h7 : sin (Real.pi * ((r : ℂ) - 1) / r) ≠ 0 := fun h7 => h5 (by
      rw [h6, h7, zero_mul, mul_zero])
    have h8 := sineRecip_eq_sin_mul hr h7
    rw [sub_add_cancel, ← invGamma_eq_sineRecip hr h3 h4, ← h2] at h8
    rw [← h8, eq_comm, mul_eq_right₀ h5, ← ofReal_ofNat, ← ofReal_div, ← ofReal_neg, ← ofReal_exp,
      ofReal_eq_one, Real.exp_eq_one_iff] at h6
    have := Real.log_pos hr1
    linarith
  · rw [sineRecip, show (k : ℂ) = r + 1 + ((k - r - 1 : ℕ) : ℂ) by
      rw [← Nat.cast_add_one, ← Nat.cast_add]; congr 1; omega,
      (quantumGamma_natCast_eq_zero (by omega) _).2, inv_zero, mul_zero, invGamma] at h2
    refine mul_ne_zero (inv_ne_zero (Gamma_ne_zero_of_re_pos ?_)) (exp_ne_zero _) h2
    simp
    positivity

/-- The two functions agree on the strip `|re z| < r`, where `invGamma r` is analytic. -/
theorem invGamma_eq (hr : 2 ≤ r) (hz : z ∈ levelStrip r) :
    invGamma r z =
      r / Real.pi * (Real.sin (Real.pi / r) : ℂ) ^ (1 - z) * (quantumGamma r z)⁻¹ :=
  (invGamma_eq_iff hr z).2 fun n hn h => by
    have h1 : |z.re| < r := hz
    rw [h, natCast_re, abs_of_nonneg n.cast_nonneg, Nat.cast_lt] at h1
    omega

end Published.Links.QuantumGamma
