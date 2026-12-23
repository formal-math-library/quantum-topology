import Canon.Lemmas.FurtherTheorems.StateIntegral.Evaluation
import Canon.Lemmas.StateIntegral.FigureEightGenericBand

/-!
# The evaluation without the power of `g` is false

Theorem 1.1 of Garoufalidis and Kashaev leaves out the power of `g (z)` which the value of the
integrand carries at a saddle, because `g (z) = 1` there. On the sheet `log z = 2πsw` that power need
not be `1`. With principal powers our formal reading of the printed sum has a counterexample: for `(A, B) = (1, 2)`
and `b = 1` the bands at the heights `-1/12` and `-1/2` give different sums. Both contain the saddle
`i/6`, and the second root `exp (-πi/3)` enters through `5i/6` and through `-i/6`. These two terms
have the ratio `1 - exp (-πi/3)`.

## Main results

* `FurtherTheorems.StateIntegral.not_forall_value_eq_printed`
-/

noncomputable section

open Complex StateIntegral

namespace FurtherTheorems.StateIntegral

/-- The summand of the evaluation as printed, with principal powers. -/
def printedTerm (A B M N : ℕ) (P Q : ℤ) (w : ℂ) : ℂ :=
  let b : ℝ := √((M : ℝ) / N)
  let s : ℝ := √((M : ℝ) * N)
  let z : ℂ := exp (2 * Real.pi * s * w)
  let θp : ℂ := exp (2 * Real.pi * b * w)
  let θm : ℂ := exp (2 * Real.pi * w / b)
  exp (I * B * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
      (1 - z) ^ ((B : ℂ) * (2 * N + 1) * (2 * M + 1) / (4 * M * N)) *
      stateSum A B M N P Q θp θm /
    (((A : ℂ) + B * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ B *
      cyclicDilogFull M θm (rootOfUnity N M) ^ B)

/-- At `b = 1` the two lifts `5i/6` and `-i/6` of the root `exp (-πi/3)` give different terms. -/
theorem printedTerm_one_two_ne :
    printedTerm 1 2 1 1 1 0 (5 * I / 6) ≠ printedTerm 1 2 1 1 1 0 (-I / 6) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set ζ : ℂ := exp (-Real.pi * I / 3) with hζ
  have hg : gluingFunction 1 2 ζ = 1 := (gluingFunction_one_two_eq_one_iff ζ).2 (Or.inr rfl)
  have h1 : 1 - ζ ≠ 0 := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one two_pos hg).symm
  have e1 : exp (2 * Real.pi * (5 * I / 6)) = ζ := by
    refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring
  have e2 : exp (2 * Real.pi * (-I / 6)) = ζ := by rw [hζ]; congr 1; ring
  have hG : stateSum 1 2 1 1 1 0 ζ ζ = 1 := by simp [stateSum, summand]
  have hD : cyclicDilogFull 1 ζ (rootOfUnity 1 1) ≠ 0 := by
    simpa [cyclicDilogFull, rootOfUnity] using h1
  have hden := saddle_denom_ne_zero one_pos one_lt_two hg
  intro h
  simp only [printedTerm, Nat.cast_one, div_one, mul_one, Real.sqrt_one, ofReal_one, e1, e2, hG]
    at h hden
  rw [div_left_inj' (mul_ne_zero (mul_ne_zero hden (pow_ne_zero 2 hD)) (pow_ne_zero 2 hD)),
    mul_left_inj' (by rw [cpow_def_of_ne_zero h1]; exact exp_ne_zero _),
    ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub,
    show I * (2 : ℕ) * rogersDilogAt ζ (2 * Real.pi * (5 * I / 6)) / (2 * Real.pi) -
      I * (2 : ℕ) * rogersDilogAt ζ (2 * Real.pi * (-I / 6)) / (2 * Real.pi) = -log (1 - ζ) by
        rw [rogersDilogAt, rogersDilogAt]
        field_simp
        linear_combination (12 * Real.pi * log (1 - ζ)) * I_sq, exp_neg, exp_log h1, inv_eq_one] at h
  exact exp_ne_zero _ (sub_eq_self.1 h)

/-- At `b = 1` the band of height `-1/2` contains the saddles `i/6` and `-i/6` of `I_{1,2}`. -/
theorem saddles_one_two_neg_half : saddles 1 2 1 (-(1 / 2)) = {I / 6, -I / 6} := by
  have e1 : exp (2 * Real.pi * ((1 : ℝ) : ℂ) * (I / 6)) = exp (Real.pi * I / 3) := by
    congr 1; push_cast; ring
  have e2 : exp (2 * Real.pi * ((1 : ℝ) : ℂ) * (-I / 6)) = exp (-Real.pi * I / 3) := by
    congr 1; push_cast; ring
  have i1 : (I / 6).im = 1 / 6 := by simp
  have i2 : (-I / 6).im = -(1 / 6) := by simp; norm_num
  ext w
  simp only [saddles, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    gluingFunction_one_two_eq_one_iff]
  constructor
  · rintro ⟨hw | hw, h1, h2⟩
    · exact Or.inl (eq_of_exp_eq_of_abs_im_lt one_ne_zero (hw.trans e1.symm)
        (by rw [i1, abs_lt]; constructor <;> linarith))
    · exact Or.inr (eq_of_exp_eq_of_abs_im_lt one_ne_zero (hw.trans e2.symm)
        (by rw [i2, abs_lt]; constructor <;> linarith))
  · rintro (rfl | rfl)
    · exact ⟨Or.inl e1, by rw [i1]; norm_num, by rw [i1]; norm_num⟩
    · exact ⟨Or.inr e2, by rw [i2]; norm_num, by rw [i2]; norm_num⟩

/-- **The printed evaluation, as we read it, fails in Lean**: with principal powers and without the power of `g (z)` the
sum over the saddles of a generic band is not always the state integral. -/
theorem not_forall_value_eq_printed :
    ¬ ∀ A B : ℕ, 0 < A → A < B → ∀ M N : ℕ, 0 < M → 0 < N → M.Coprime N →
      ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 → ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
        (∀ w : ℂ, gluingFunction A B (exp (2 * Real.pi * √((M : ℝ) * N) * w)) = 1 →
          ∀ k : ℤ, √((M : ℝ) * N) * w.im - h ≠ k) →
        ∀ ε : ℝ, 0 < ε → ε < (√((M : ℝ) / N) + (√((M : ℝ) / N))⁻¹) / 2 →
          value A B √((M : ℝ) / N) ε =
            exp (Real.pi * I * ((B : ℂ) + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) /
                (12 * M * N)) * (√((M : ℝ) * N) : ℂ)⁻¹ *
              ∑ᶠ w ∈ saddles A B √((M : ℝ) * N) h, printedTerm A B M N P Q w := by
  intro H
  have key := fun h h0 h1 hgen => H 1 2 one_pos one_lt_two 1 1 one_pos one_pos
    (Nat.coprime_one_left 1) 1 0 (by norm_num) h h0 h1 hgen (1 / 2) (by norm_num) (by norm_num)
  have h12 := (key (-(1 / 12)) (by norm_num) (by norm_num) fun w hw =>
    im_sub_ne_intCast_of_mem_Ioo (by norm_num) (by norm_num) hw).symm.trans
      (key (-(1 / 2)) (by norm_num) (by norm_num) fun w hw =>
        saddle_im_sub_neg_half_ne one_pos one_lt_two (by norm_num) hw)
  have hne : ∀ c : ℂ, c ≠ 1 → I / 6 ≠ c * I / 6 := fun c hc h => hc <| by
    field_simp at h
    exact h.symm
  simp only [Nat.cast_one, mul_one, Real.sqrt_one] at h12
  rw [mul_right_inj' (mul_ne_zero (exp_ne_zero _) (by simp)), saddles_one_two_neg_half,
    saddles_one_two one_pos (by norm_num) (by norm_num), ofReal_one, mul_one,
    finsum_mem_pair (hne 5 (by norm_num)), finsum_mem_pair (by simpa using hne (-1) (by norm_num)),
    add_right_inj] at h12
  exact printedTerm_one_two_ne h12

end FurtherTheorems.StateIntegral

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
