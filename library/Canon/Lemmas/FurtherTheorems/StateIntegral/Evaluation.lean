import Canon.Lemmas.FurtherTheorems.StateIntegral.CutLimit

/-!
# The state integral at a rational point for all exponents

For `A + B` even one root of `g = 1` is a real number greater than `1`, where the logarithm of
`1 - z`, the dilogarithm and a factor of each cyclic dilogarithm are on their cuts. With principal
values there the evaluation of the state integral as a sum over the saddles of a generic band holds
for all `0 < A < B`.

## Main results

* `FurtherTheorems.StateIntegral.value_eq_finsum_cutIntegrand`: the evaluation in any generic band.
* `FurtherTheorems.StateIntegral.value_eq_finsum_principal`: its form through the Rogers dilogarithm.
-/

noncomputable section

open Complex StateIntegral

namespace FurtherTheorems.StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {s h : ℝ} {w X : ℂ}

/-- The closed form times the state sum does not change under `w ↦ w + i / s` at a root of
`g = 1`. -/
theorem cutIntegrand_mul_bandSum_add (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) (hs : s ≠ 0)
    (hg : gluingFunction A B (exp (2 * Real.pi * s * w)) = 1) :
    cutIntegrand A B M N (2 * Real.pi * s * (w + I / s)) * bandSum A B M N P Q s (w + I / s) =
      cutIntegrand A B M N (2 * Real.pi * s * w) * bandSum A B M N P Q s w := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h1 := ne_one_of_gluingFunction_eq_one hB hg
  have hshift := stateSum_shift (A := A) (B := B) hM hN hMN hPQ
    (x := exp (2 * Real.pi * s * w / N)) (y := exp (2 * Real.pi * s * w / M)) (exp_ne_zero _)
    (exp_ne_zero _) (by rw [bandVar_pow hN, bandVar_pow hM]) (by rwa [bandVar_pow hN])
  rw [bandVar_pow hN, hg, sub_self, add_zero] at hshift
  have hPQ' : (N : ℤ) * Q + M * P = 1 := by linarith
  rw [show 2 * (Real.pi : ℂ) * s * (w + I / s) = 2 * Real.pi * s * w + 2 * Real.pi * I by
      field_simp,
    cutIntegrand_add_two_pi_I hM hN hMN hPQ h1, bandSum, bandVar_add hN hPQ hs,
    bandVar_add hM hPQ' hs, bandSum, ← hshift]
  ring

/-- **The state integral at a rational point** is the sum over the saddles of any generic band. -/
theorem value_eq_finsum_cutIntegrand (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1)
    (hgen : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * ratS M N * v)) = 1 →
      ∀ n : ℤ, ratS M N * v.im - h ≠ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value A B (ratB M N) ε = (I * (ratS M N : ℂ))⁻¹ *
      ∑ᶠ v ∈ saddles A B (ratS M N) h,
        cutIntegrand A B M N (2 * Real.pi * ratS M N * v) *
            bandSum A B M N P Q (ratS M N) v /
          ((A : ℂ) + B * exp (2 * Real.pi * ratS M N * v) /
            (1 - exp (2 * Real.pi * ratS M N * v))) := by
  have hs := ratS_pos hM hN
  have hB := hA.trans hAB
  rw [value_eq_finsum_saddles hA hAB hM hN hMN hPQ (h := -(1 / 2)) (by norm_num) (by norm_num)
    (fun v hv => gluingFunction_ne_one_of_im_eq hA hAB hv) hε hε']
  congr 1
  rw [finsum_saddles_eq_finsum_saddles (f := fun v =>
      cutIntegrand A B M N (2 * Real.pi * ratS M N * v) *
          bandSum A B M N P Q (ratS M N) v /
        ((A : ℂ) + B * exp (2 * Real.pi * ratS M N * v) /
          (1 - exp (2 * Real.pi * ratS M N * v))))
    hs (fun v hv => ?_) hgen fun v hv => saddle_im_sub_neg_half_ne hA hAB hs.ne' hv]
  · refine finsum_congr fun v => finsum_congr fun hv => ?_
    rw [bandIntegrand_eq_cutIntegrand hM hN hMN (ne_one_of_gluingFunction_eq_one hB hv.1)]
    have h1 := hv.2.1
    have h2 := hv.2.2
    rw [show (2 * (Real.pi : ℂ) * ratS M N * v).im = 2 * Real.pi * (ratS M N * v.im) by
      simp; ring, abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  · rw [bandExp_add hs.ne', cutIntegrand_mul_bandSum_add hB hM hN hMN hPQ hs.ne' hv]

/-- The closed form through the Rogers dilogarithm at `z = exp X` on the sheet of `X`. The last
exponential is a power of `g (z)`, taken on that sheet. -/
theorem inv_I_mul_cutIntegrand (hM : 0 < M) (hN : 0 < N) :
    I⁻¹ * cutIntegrand A B M N X =
      exp (Real.pi * I * ((B : ℂ) + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) /
          (12 * M * N)) *
        (exp (I * B * rogersDilogAt (exp X) X / (2 * Real.pi * M * N)) *
          exp ((B : ℂ) * (2 * N + 1) * (2 * M + 1) / (4 * M * N) * log (1 - exp X)) *
          exp ((A * (X - Real.pi * I) - B * log (1 - exp X)) *
            (1 + 2 * ((M : ℂ) + N) - I * X / Real.pi) / (4 * M * N)) /
          (cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) ^ B *
            cyclicDilogFull M (exp (X / M)) (rootOfUnity N M) ^ B)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [cutIntegrand, cutPhi, div_pow, ← exp_nat_mul, mul_pow, inv_I,
    show -I = exp (-(Real.pi / 2 * I)) by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]]
  refine (show ∀ a b c p q D : ℂ, a * b * c = p * q → a * (b / D * c) = p * (q / D) from
    fun a b c p q D e => by linear_combination D⁻¹ * e) _ _ _ _ _ _ ?_
  simp only [← exp_add]
  congr 1
  rw [rogersDilogAt, bandArg]
  field_simp
  generalize log (1 - exp X) = l
  linear_combination (-576 * Real.pi * X * A * ((M : ℂ) + N) - 288 * Real.pi * X * A -
    288 * Real.pi ^ 2 * I * A * ((M : ℂ) + N) ^ 2) * I_sq

/-- **The state integral at a rational point** in terms of the Rogers dilogarithm, the full cyclic
dilogarithms and the state sum, over the saddles of any generic band, for all `0 < A < B`. -/
theorem value_eq_finsum_principal (hA : 0 < A) (hAB : A < B) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1)
    (hgen : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * ratS M N * v)) = 1 →
      ∀ n : ℤ, ratS M N * v.im - h ≠ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value A B (ratB M N) ε =
      exp (Real.pi * I * ((B : ℂ) + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) /
          (12 * M * N)) * (ratS M N : ℂ)⁻¹ *
        ∑ᶠ w ∈ saddles A B (ratS M N) h,
          let z : ℂ := exp (2 * Real.pi * ratS M N * w)
          let θp : ℂ := exp (2 * Real.pi * ratB M N * w)
          let θm : ℂ := exp (2 * Real.pi * w / ratB M N)
          exp (I * B * rogersDilogAt z (2 * Real.pi * ratS M N * w) / (2 * Real.pi * M * N)) *
              (1 - z) ^ ((B : ℂ) * (2 * N + 1) * (2 * M + 1) / (4 * M * N)) *
              exp ((A * (2 * Real.pi * ratS M N * w - Real.pi * I) - B * log (1 - z)) *
                (1 + 2 * ((M : ℂ) + N) - 2 * I * ratS M N * w) / (4 * M * N)) *
              stateSum A B M N P Q θp θm /
            (((A : ℂ) + B * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ B *
              cyclicDilogFull M θm (rootOfUnity N M) ^ B) := by
  have hs := ratS_pos hM hN
  have hs0 : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsq : (ratS M N : ℂ) * ratS M N = M * N := by
    rw [← ofReal_mul, ratS_mul_self]; push_cast; ring
  have hb : (ratB M N : ℂ) = ratS M N / N := by
    rw [ratB_eq_div hM hN, ofReal_div, ofReal_natCast, div_eq_div_iff hs0 hN', hsq]
  rw [value_eq_finsum_cutIntegrand hA hAB hM hN hMN hPQ hgen hε hε']
  have hfin := finite_saddles (h := h) hA hAB hs.ne'
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 := ne_one_of_gluingFunction_eq_one (hA.trans hAB) (hfin.mem_toFinset.1 hv).1
  have key := inv_I_mul_cutIntegrand (A := A) (B := B) (X := 2 * Real.pi * ratS M N * v) hM hN
  have ep : 2 * (Real.pi : ℂ) * ratB M N * v = 2 * Real.pi * ratS M N * v / N := by rw [hb]; ring
  have em : 2 * (Real.pi : ℂ) * v / ratB M N = 2 * Real.pi * ratS M N * v / M := by
    rw [hb, div_div_eq_mul_div, div_eq_div_iff hs0 hM']
    linear_combination (-2 * (Real.pi : ℂ) * v) * hsq
  have ew : 2 * I * (ratS M N : ℂ) * v = I * (2 * Real.pi * ratS M N * v) / Real.pi := by
    field_simp
  simp only [bandSum, ep, em, ew]
  set X : ℂ := 2 * Real.pi * ratS M N * v with hXdef
  rw [cpow_def_of_ne_zero (sub_ne_zero.2 h1.symm), mul_comm (log (1 - exp X))]
  generalize (A : ℂ) + B * exp X / (1 - exp X) = D
  linear_combination ((ratS M N : ℂ)⁻¹ * stateSum A B M N P Q (exp (X / N)) (exp (X / M)) /
    D) * key

end FurtherTheorems.StateIntegral

end
