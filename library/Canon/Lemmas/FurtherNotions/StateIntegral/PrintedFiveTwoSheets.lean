import Canon.Lemmas.FurtherNotions.StateIntegral.PrintedFiveTwo

/-!
# The evaluation for the knot 5₂ on other sheets

The evaluation of Garoufalidis and Kashaev is printed with many-valued functions: the dilogarithm,
the logarithm of `1 - z` and a fractional power of `1 - z`. With principal values our formal reading of it has a counterexample in Lean, by
`FurtherNotions.FiveTwo.not_forall_value_eq_printed`. Here other values are tried, and none helps.

**The witness** is `M = N = 1`, so `b = 1`, where the printed sum has three terms, one for each
solution of `z ^ 2 = (1 - z) ^ 3`.

* Choose any logarithm of `1 - z` and any value of the dilogarithm for each `z`. When an edge of
  the band passes the height of the solution `z ≈ 0.785 - 1.307i`, the logarithm `2πw` of this
  solution changes by `2πi`, and its term is multiplied by a value of `(1 - z) ^ (-3/2)`, which is
  not `1`. The other terms stay. So the sum changes, but the state integral is one number.
* The choice may also depend on `w`. At the real solution `z ≈ 0.430`, with `w = log z / (2π)`, the
  summand of the state integral is the printed term times `z ^ (-1/2)`, up to a phase. The other
  sheets of the dilogarithm multiply the printed term by integral powers of `z ^ (3/2)`, up to a
  phase.

## Main definitions

* `FurtherNotions.FiveTwo.sheetTerm`: the printed term for `M = N = 1` with given values of the
  dilogarithm and of the logarithm of `1 - z`.

## Main results

* `FurtherNotions.FiveTwo.not_forall_value_eq_sheets`: no choice for each `z` makes the formula, as the library states it, the state integral.
* `FurtherNotions.FiveTwo.exists_sheetTerm_ne`: the term of the real solution differs from the summand on every sheet.
-/

noncomputable section

open Complex StateIntegral

namespace FurtherNotions.FiveTwo

/-- The printed term of `w` for `M = N = 1`, with the value `d` of the dilogarithm and the value `l`
of the logarithm at `1 - z`, where `z = exp (2πw)`. -/
def sheetTerm (d l w : ℂ) : ℂ :=
  let z : ℂ := exp (2 * Real.pi * w)
  exp (3 * I * (d + 1 / 2 * (2 * Real.pi * w) * l - (Real.pi : ℂ) ^ 2 / 6) / (2 * Real.pi)) *
      exp (27 / 4 * l) /
    ((2 + 3 * z / (1 - z)) * (1 - z) ^ 6)

/-- With principal values it is the printed term. -/
theorem sheetTerm_dilog_log (P Q : ℤ) (w : ℂ) :
    sheetTerm (dilog (exp (2 * Real.pi * w))) (log (1 - exp (2 * Real.pi * w))) w =
      printedTerm 1 1 P Q w := by
  have hs : ratS 1 1 = 1 := by simp [ratS]
  have hb : ratB 1 1 = 1 := by simp [ratB]
  have hq : rootOfUnity 1 1 = 1 := by simp [rootOfUnity]
  have hD (x : ℂ) : cyclicDilogFull 1 x 1 = 1 - x := by simp [cyclicDilogFull]
  simp only [sheetTerm, printedTerm, residueSum_one_one, hs, hb, hq, hD, ofReal_one, div_one,
    mul_one, rogersDilogAt, Nat.cast_one]
  generalize log (1 - exp (2 * Real.pi * w)) = l
  rw [show (3 : ℂ) * (2 + 1) * (2 + 1) / 4 * l = 27 / 4 * l by ring]
  ring

/-- If `w` is moved by `i` and the values of the dilogarithm and the logarithm are kept, the term is
multiplied by a value of `(1 - z) ^ (-3/2)`. -/
theorem sheetTerm_add_I (d l w : ℂ) :
    sheetTerm d l (w + I) = exp (-(3 / 2) * l) * sheetTerm d l w := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hX : 2 * (Real.pi : ℂ) * (w + I) = 2 * Real.pi * w + 2 * Real.pi * I := by ring
  simp only [sheetTerm, hX, exp_add, exp_two_pi_mul_I, mul_one]
  rw [show 3 * I * (d + 1 / 2 * (2 * Real.pi * w + 2 * Real.pi * I) * l - (Real.pi : ℂ) ^ 2 / 6) /
      (2 * Real.pi) = -(3 / 2) * l +
        3 * I * (d + 1 / 2 * (2 * Real.pi * w) * l - (Real.pi : ℂ) ^ 2 / 6) / (2 * Real.pi) by
    field_simp
    linear_combination 6 * Real.pi * l * I_sq, exp_add]
  ring

/-- The term of a solution is not zero. -/
theorem sheetTerm_ne_zero (d l : ℂ) {w : ℂ}
    (hg : gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1) : sheetTerm d l w ≠ 0 :=
  div_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) <| mul_ne_zero (two_add_ne_zero hg) <|
    pow_ne_zero 6 (sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one three_pos hg).symm)

/-- At a solution no logarithm of `1 - z` gives the terms of `w` and `w + i` the same value. -/
theorem sheetTerm_add_I_ne (d : ℂ) {l w : ℂ}
    (hg : gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1)
    (hl : exp l = 1 - exp (2 * Real.pi * w)) : sheetTerm d l (w + I) ≠ sheetTerm d l w := by
  have hz := gluingFunction_two_three_eq_one_iff.1 hg
  rw [sheetTerm_add_I, Ne, mul_eq_right₀ (sheetTerm_ne_zero d l hg)]
  intro he
  have h3 : (1 - exp (2 * Real.pi * w)) ^ 3 = 1 := by
    calc (1 - exp (2 * Real.pi * w)) ^ 3 = exp ((3 : ℕ) * l) := by rw [exp_nat_mul, hl]
      _ = (exp (-(3 / 2) * l) ^ 2)⁻¹ := by
        rw [← exp_nat_mul, ← exp_neg]
        congr 1
        push_cast
        ring
      _ = 1 := by rw [he, one_pow, inv_one]
  generalize exp (2 * Real.pi * w) = z at *
  rw [h3] at hz
  have : z = 3 / 4 := by linear_combination -1 / 4 * (h3 - (3 - z) * hz)
  norm_num [this] at hz

/-- A solution `w` of `g (exp (2πw)) = 1` with `-1/2 < Im w < 0` that is the only one of its
height. -/
theorem exists_solution_im_neg : ∃ w : ℂ, -(1 / 2) < w.im ∧ w.im < 0 ∧
    gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 ∧
    ∀ v : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * v)) = 1 → v.im = w.im → v = w := by
  obtain ⟨z, hz, hz'⟩ := exists_root_im_neg
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set w : ℂ := log z / (2 * Real.pi) with hw
  have hX : 2 * Real.pi * w = log z := by rw [hw]; field_simp
  have him : 2 * Real.pi * w.im = arg z := by
    rw [← log_im, ← hX]
    simp
  have hexp : exp (2 * Real.pi * w) = z := by rw [hX, exp_log hz0]
  have harg := arg_neg_iff.2 hz
  have harg' := neg_pi_lt_arg z
  refine ⟨w, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos],
    by rwa [hexp, gluingFunction_two_three_eq_one_iff], fun v hv hvw => ?_⟩
  have hmul : exp (2 * Real.pi * v) = (Real.exp (2 * Real.pi * (v.re - w.re)) : ℝ) * z := by
    simpa [hexp] using exp_eq_mul_of_im_eq (s := 1) hvw
  have ht := Real.exp_pos (2 * Real.pi * (v.re - w.re))
  generalize Real.exp _ = t at *
  have h1 := cubic_re hz' hz.ne
  have h2 := cubic_re (gluingFunction_two_three_eq_one_iff.1 hv)
    (by rw [hmul]; simp [ht.ne', hz.ne])
  rw [hmul, re_ofReal_mul] at h2
  have h3 : (t * z.re - z.re) *
      (8 * ((t * z.re) ^ 2 + t * z.re * z.re + z.re ^ 2) - 16 * (t * z.re + z.re) + 14) = 0 := by
    linear_combination h2 - h1
  have h4 : t * z.re - z.re = 0 := (mul_eq_zero.1 h3).resolve_right
    (by nlinarith [sq_nonneg (t * z.re - z.re), sq_nonneg (t * z.re + z.re - 4 / 3)])
  have h5 : z.re ≠ 0 := fun h => by norm_num [h] at h1
  rw [mul_right_cancel₀ h5 ((sub_eq_zero.1 h4).trans (one_mul _).symm), ofReal_one, one_mul,
    ← hexp] at hmul
  refine eq_of_exp_eq_of_abs_im_lt one_ne_zero (by simpa using hmul) (by simp [hvw])

/-- **No values of the many-valued functions make the formula, as the library states it, true.** Let `ℓ z` be any
logarithm of `1 - z`, and `Λ` any function in place of the dilogarithm. For `M = N = 1` the printed
sum is not the state integral for every generic height of the band. -/
theorem not_forall_value_eq_sheets (Λ ℓ : ℂ → ℂ) (hℓ : ∀ z : ℂ, z ≠ 1 → exp (ℓ z) = 1 - z) :
    ¬ ∀ h ε : ℝ, -1 < h → h < 0 →
      (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 → ∀ k : ℤ, w.im - h ≠ k) →
      0 < ε → ε < 1 →
      value 2 3 1 ε = exp (Real.pi * I * 51 / 12) * ∑ᶠ w ∈ saddles 2 3 1 h,
        sheetTerm (Λ (exp (2 * Real.pi * w))) (ℓ (exp (2 * Real.pi * w))) w := by
  intro H
  obtain ⟨w, h1, h2, hg, hu⟩ := exists_solution_im_neg
  have hX : exp (2 * Real.pi * (w + I)) = exp (2 * Real.pi * w) := by
    rw [mul_add, exp_add, exp_two_pi_mul_I, mul_one]
  have hf := sheetTerm_add_I_ne (Λ (exp (2 * Real.pi * w))) hg
    (hℓ _ (ne_one_of_gluingFunction_eq_one three_pos hg))
  obtain ⟨h, ha, hb, hgen, hne⟩ := exists_finsum_saddles_ne (A := 2) (B := 3) (s := 1) two_pos
    (by norm_num) one_pos
    (f := fun w => sheetTerm (Λ (exp (2 * Real.pi * w))) (ℓ (exp (2 * Real.pi * w))) w)
    (by simpa using hg) (by simpa using hu) (by simpa [hX] using hf) (a := -1) (b := 0)
    (by linarith) (by linarith) ((exp (Real.pi * I * 51 / 12))⁻¹ * value 2 3 1 (1 / 2))
  refine hne ?_
  rw [H h (1 / 2) ha hb (by simpa using hgen) (by norm_num) (by norm_num),
    inv_mul_cancel_left₀ (exp_ne_zero _)]

/-- The real solution of `z ^ 2 = (1 - z) ^ 3`, as `z = exp (2πw)` with `w < 0`. -/
theorem exists_solution_real : ∃ w : ℝ, w < 0 ∧
    (4 * Real.pi * w = 3 * Real.log (1 - Real.exp (2 * Real.pi * w))) ∧
    gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 := by
  obtain ⟨x, ⟨h0, h1⟩, hx⟩ := intermediate_value_Ioo
    (f := fun x : ℝ => x ^ 2 - (1 - x) ^ 3) (a := 0) (b := 1) (by norm_num)
    (by fun_prop) (show (0 : ℝ) ∈ _ by norm_num)
  have hx : x ^ 2 = (1 - x) ^ 3 := sub_eq_zero.1 hx
  have hX : 2 * Real.pi * (Real.log x / (2 * Real.pi)) = Real.log x :=
    mul_div_cancel₀ _ (by positivity)
  refine ⟨Real.log x / (2 * Real.pi), div_neg_of_neg_of_pos (Real.log_neg h0 h1) (by positivity),
    ?_, ?_⟩
  · rw [hX, Real.exp_log h0, show 4 * Real.pi * (Real.log x / (2 * Real.pi)) =
      2 * (2 * Real.pi * (Real.log x / (2 * Real.pi))) by ring, hX]
    simpa using congrArg Real.log hx
  · rw [gluingFunction_two_three_eq_one_iff, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, hX,
      ← ofReal_exp, Real.exp_log h0]
    exact_mod_cast hx

/-- **The term of the real solution differs from the summand on every sheet.** At `w = log z / (2π)` the summand of
the state integral is `branchFactor 1 1 w` times the printed term. The dilogarithm has the further
values `Li₂ (z) - 2πij log z + 4π²n` where the logarithm of `1 - z` is `log (1 - z) + 2πij`, and
none of them turns the printed term into the summand. -/
theorem exists_sheetTerm_ne (P Q : ℤ) : ∃ w : ℝ, gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 ∧
    ∀ j n : ℤ, sheetTerm
        (dilog (exp (2 * Real.pi * w)) - 2 * Real.pi * I * j * (2 * Real.pi * w) +
          4 * (Real.pi : ℂ) ^ 2 * n)
        (log (1 - exp (2 * Real.pi * w)) + 2 * Real.pi * I * j) w ≠
      branchFactor 1 1 w * printedTerm 1 1 P Q w := by
  obtain ⟨w, hw, hlog, hg⟩ := exists_solution_real
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨w, hg, fun j n h => ?_⟩
  have hT := sheetTerm_ne_zero (dilog (exp (2 * Real.pi * w))) (log (1 - exp (2 * Real.pi * w))) hg
  have h1 : Real.exp (2 * Real.pi * w) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hl : log (1 - exp (2 * Real.pi * w)) = (Real.log (1 - Real.exp (2 * Real.pi * w)) : ℝ) := by
    rw [ofReal_log (by linarith)]
    push_cast
    rfl
  have hs : ratS 1 1 = 1 := by simp [ratS]
  have hE : branchFactor 1 1 w = exp (-(Real.pi * w) - 5 / 2 * Real.pi * I) := by
    have hlog' : (3 : ℂ) * log (1 - exp (2 * Real.pi * w)) = 4 * Real.pi * w := by
      rw [hl]
      exact_mod_cast hlog.symm
    rw [branchFactor, hs]
    simp only [ofReal_one, mul_one, Nat.cast_one]
    rw [hlog']
    congr 1
    linear_combination Real.pi * w * I_sq
  have hS : sheetTerm
        (dilog (exp (2 * Real.pi * w)) - 2 * Real.pi * I * j * (2 * Real.pi * w) +
          4 * (Real.pi : ℂ) ^ 2 * n)
        (log (1 - exp (2 * Real.pi * w)) + 2 * Real.pi * I * j) w =
      exp (3 * Real.pi * j * w + (6 * n + 27 / 2 * j) * Real.pi * I) *
        sheetTerm (dilog (exp (2 * Real.pi * w))) (log (1 - exp (2 * Real.pi * w))) w := by
    simp only [sheetTerm]
    generalize log (1 - exp (2 * Real.pi * w)) = l
    generalize dilog (exp (2 * Real.pi * w)) = d
    rw [← mul_div_assoc, ← mul_assoc, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    field_simp
    linear_combination (-144 * (Real.pi : ℂ) ^ 2 * j * w) * I_sq
  rw [hS, ← sheetTerm_dilog_log P Q, mul_left_inj' hT, hE] at h
  have h2 := congrArg norm h
  rw [norm_exp, norm_exp, Real.exp_eq_exp] at h2
  simp at h2
  have h3 : (3 * (j : ℝ) + 1) * w = 0 := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination h2)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have : 3 * j + 1 = 0 := by exact_mod_cast h4
    omega
  · exact hw.ne h4

end FurtherNotions.FiveTwo

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
