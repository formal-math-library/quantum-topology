/-
The zeros of the combination of words on the sheets of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.StepWord

/-!
# The zeros of the words

For a flat connection whose holonomies on the upper sheet are `-1` the combination of the words
vanishes at two points of the unit square.  Its derivative there depends on the change of the
holonomies and of the point.  The same holds for the section with the other sign.

## Main definitions

* `FurtherProofs.PropertyP.wordZero`: the two zeros.
* `FurtherProofs.PropertyP.wordDeriv`: the derivative at a zero.

## Main results

* `FurtherProofs.PropertyP.exists_eq_wordZero`: there are no other zeros.
* `FurtherProofs.PropertyP.hasDerivAt_stepWord`: the derivative.
* `FurtherProofs.PropertyP.hasDerivAt_stepWord_mul`: the derivative for both signs.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

private theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

private theorem hasDerivAt_smoothTransition_half : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have h := expNegInvGlue.pos_of_pos (x := 1 / 2) (by norm_num)
  have h0 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x)) (-(4 * expNegInvGlue (1 / 2)))
      (1 / 2) :=
    ((hasDerivAt_expNegInvGlue (1 - 1 / 2)).comp_const_sub 1 (1 / 2)).congr_deriv (by
      rw [h0]
      norm_num)
  have h2 : HasDerivAt expNegInvGlue (4 * expNegInvGlue (1 / 2)) (1 / 2) :=
    (hasDerivAt_expNegInvGlue (1 / 2)).congr_deriv (by norm_num)
  refine (h2.div (h2.add h1) ?_).congr_deriv ?_
  · simp only [Pi.add_apply, h0]
    positivity
  · simp only [Pi.add_apply, h0]
    field_simp
    norm_num

private theorem eq_half_of_smoothTransition_eq {x : ℝ} (h : Real.smoothTransition x = 1 / 2) :
    x = 1 / 2 := by
  have h0 : 0 < x := not_le.1 fun h1 => by
    rw [Real.smoothTransition.zero_of_nonpos h1] at h
    norm_num at h
  have h1 : x < 1 := not_le.1 fun h1 => by
    rw [Real.smoothTransition.one_of_one_le h1] at h
    norm_num at h
  rw [Real.smoothTransition, div_eq_iff (Real.smoothTransition.pos_denom x).ne'] at h
  have h2 : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
  rw [expNegInvGlue, expNegInvGlue, if_neg h0.not_ge, if_neg (by linarith), Real.exp_eq_exp,
    neg_inj, inv_inj] at h2
  linarith

/-- The two places where a step has the value `1 / 2`. -/
def stepCenter (i : Fin 2) : ℝ := ![2 / 5, 3 / 5] i

theorem pieceStep_stepCenter (i : Fin 2) : pieceStep i (stepCenter i) = 1 / 2 := by
  have h : (5 * stepCenter i - 3 / 2 - (i : ℕ) : ℝ) = 1 / 2 := by
    fin_cases i <;> norm_num [stepCenter]
  rw [pieceStep, h, Real.smoothTransition_half]

theorem hasDerivAt_pieceStep (i : Fin 2) : HasDerivAt (pieceStep i) 10 (stepCenter i) := by
  have h : (5 * stepCenter i - 3 / 2 - (i : ℕ) : ℝ) = 1 / 2 := by
    fin_cases i <;> norm_num [stepCenter]
  have h1 : HasDerivAt (fun r : ℝ => 5 * r - 3 / 2 - (i : ℕ)) 5 (stepCenter i) := by
    simpa using
      (((hasDerivAt_id (stepCenter i)).const_mul 5).sub_const (3 / 2)).sub_const ((i : ℕ) : ℝ)
  exact (HasDerivAt.comp (stepCenter i) (h ▸ hasDerivAt_smoothTransition_half) h1).congr_deriv
    (by norm_num)

theorem eq_stepCenter {i : Fin 2} {r : ℝ} (h : pieceStep i r = 1 / 2) : r = stepCenter i := by
  have h1 := eq_half_of_smoothTransition_eq h
  fin_cases i
  · norm_num [stepCenter] at h1 ⊢
    linarith
  · norm_num [stepCenter] at h1 ⊢
    linarith

/-- The other step is constant there. -/
theorem pieceStep_stepCenter_add_one (i : Fin 2) : pieceStep (i + 1) (stepCenter i) = (i : ℕ) := by
  fin_cases i
  · exact (pieceStep_one_eq_zero (by norm_num [stepCenter])).trans (by simp)
  · exact (pieceStep_zero_eq_one (by norm_num [stepCenter])).trans (by simp)

theorem hasDerivAt_pieceStep_add_one (i : Fin 2) :
    HasDerivAt (pieceStep (i + 1)) 0 (stepCenter i) := by
  fin_cases i
  · refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show stepCenter 0 < 1 / 2 by norm_num [stepCenter])] with r hr
    exact pieceStep_one_eq_zero (le_of_lt hr)
  · refine (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 2 < stepCenter 1 by norm_num [stepCenter])] with r hr
    exact pieceStep_zero_eq_one (le_of_lt hr)

/-- The two places where the combination of the words for `U = V = -1` vanishes. -/
def wordZero (n : Fin 2) : ℂ := ⟨stepCenter n, stepCenter (n + 1)⟩

/-- The derivative there, if `U`, `V` and the place change. -/
def wordDeriv (J : ℍ[ℝ]) (n : Fin 2) (u v : ℍ[ℝ]) (ζ : ℂ) : ℍ[ℝ] :=
  ![((20 * ζ.re : ℝ) - (1 / 2 : ℝ) • u) - ((20 * ζ.im : ℝ) - (1 / 2 : ℝ) • v) * J,
    ((20 * ζ.im : ℝ) - (1 / 2 : ℝ) • v) - ((20 * ζ.re : ℝ) - (1 / 2 : ℝ) • u) * J] n

section Word

variable {J : ℍ[ℝ]} {z : ℂ}

theorem stepTo_neg_one (i : Fin 2) (r : ℝ) :
    stepTo (-1) i r = ((1 - 2 * pieceStep i r : ℝ) : ℍ[ℝ]) := by
  rw [stepTo, smul_neg, ← Quaternion.coe_one, Quaternion.smul_coe, ← Quaternion.coe_neg,
    ← Quaternion.coe_add]
  congr 1
  ring

theorem stepWord_neg_one : stepWord (-1) (-1) J z =
    (((1 - 2 * pieceStep 0 z.re) * (1 - 2 * pieceStep 0 z.im) : ℝ) : ℍ[ℝ]) +
      ((1 - 2 * pieceStep 1 z.re) * (1 - 2 * pieceStep 1 z.im)) • J := by
  rw [stepWord, stepTo_neg_one, stepTo_neg_one, stepTo_neg_one, stepTo_neg_one,
    ← Quaternion.coe_mul, ← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul]

theorem stepWord_wordZero (n : Fin 2) : stepWord (-1) (-1) J (wordZero n) = 0 := by
  have h0 := pieceStep_stepCenter 0
  have h1 := pieceStep_stepCenter 1
  rw [stepWord_neg_one]
  fin_cases n
  · simp [wordZero, h0, h1]
  · simp [wordZero, h0, h1]

/-- **There are no other zeros.** -/
theorem exists_eq_wordZero (hJ : J * J = -1) (h : stepWord (-1) (-1) J z = 0) :
    ∃ n, z = wordZero n := by
  rw [stepWord_neg_one] at h
  set A := (1 - 2 * pieceStep 0 z.re) * (1 - 2 * pieceStep 0 z.im) with hA
  set B := (1 - 2 * pieceStep 1 z.re) * (1 - 2 * pieceStep 1 z.im) with hB
  have h1 : ((A ^ 2 + B ^ 2 : ℝ) : ℍ[ℝ]) = 0 := by
    have h2 : ((A : ℍ[ℝ]) + B • J) * ((A : ℍ[ℝ]) - B • J) = ((A ^ 2 + B ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [add_mul, mul_sub, mul_sub, Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul,
        Quaternion.mul_coe_eq_smul, smul_mul_smul_comm, hJ, smul_smul, smul_neg,
        Quaternion.smul_coe, ← Quaternion.coe_one, Quaternion.smul_coe, sub_neg_eq_add,
        ← add_assoc, sub_add_cancel, ← Quaternion.coe_add]
      congr 1
      ring
    rw [← h2, h, zero_mul]
  have h2 : A ^ 2 + B ^ 2 = 0 :=
    (Quaternion.re_coe _).symm.trans (congrArg (fun x : ℍ[ℝ] => x.re) h1)
  have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
  have key : ∀ {i : Fin 2} {r : ℝ}, 1 - 2 * pieceStep i r = 0 → r = stepCenter i := fun h =>
    eq_stepCenter (by linarith)
  have h10 := pieceStep_stepCenter_add_one 0
  have h01 := pieceStep_stepCenter_add_one 1
  simp only [zero_add, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    show (1 : Fin 2) + 1 = 0 from rfl] at h10 h01
  rcases mul_eq_zero.1 (hA ▸ hA0) with h3 | h3
  · have h4 := key h3
    rw [hB, h4, h10] at hB0
    exact ⟨0, Complex.ext h4 (key (i := 1) (by linarith))⟩
  · have h4 := key h3
    rw [hB, h4, h10] at hB0
    exact ⟨1, Complex.ext (key (i := 1) (by linarith)) h4⟩

/-- The derivative of a path from `1` to a quaternion which is `-1`. -/
theorem hasDerivAt_stepTo {U : ℝ → ℍ[ℝ]} {u : ℍ[ℝ]} {x : ℝ → ℝ} {ξ c : ℝ} {i : Fin 2}
    (hU : HasDerivAt U u 0) (hU0 : U 0 = -1) (hx : HasDerivAt x ξ 0)
    (hc : HasDerivAt (pieceStep i) c (x 0)) : HasDerivAt (fun r => stepTo (U r) i (x r))
      (pieceStep i (x 0) • u - ((2 * c * ξ : ℝ) : ℍ[ℝ])) 0 := by
  have h1 := hc.comp (0 : ℝ) hx
  have h2 : HasDerivAt (fun r => ((1 - pieceStep i (x r) : ℝ) : ℍ[ℝ]))
      ((-(c * ξ) : ℝ) : ℍ[ℝ]) 0 := by
    have h3 := (h1.const_sub 1).smul_const (1 : ℍ[ℝ])
    simp only [← Quaternion.coe_one, Quaternion.smul_coe, mul_one] at h3
    exact h3
  refine (h2.add (h1.smul hU)).congr_deriv ?_
  have h3 : ((2 * c * ξ : ℝ) : ℍ[ℝ]) = (c * ξ : ℝ) + (c * ξ : ℝ) := by
    rw [← Quaternion.coe_add]
    congr 1
    ring
  rw [hU0, smul_neg, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one, Quaternion.coe_neg, h3]
  simp only [Function.comp_apply]
  abel

/-- **The derivative at the zeros.** -/
theorem hasDerivAt_stepWord {U V J : ℝ → ℍ[ℝ]} {u v j : ℍ[ℝ]} (hU : HasDerivAt U u 0)
    (hV : HasDerivAt V v 0) (hJ : HasDerivAt J j 0) (hU0 : U 0 = -1) (hV0 : V 0 = -1) (n : Fin 2)
    (ζ : ℂ) : HasDerivAt (fun r : ℝ => stepWord (U r) (V r) (J r) (wordZero n + r • ζ))
      (wordDeriv (J 0) n u v ζ) 0 := by
  have hre : HasDerivAt (fun r : ℝ => (wordZero n + r • ζ).re) ζ.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ζ.re).const_add (wordZero n).re
  have him : HasDerivAt (fun r : ℝ => (wordZero n + r • ζ).im) ζ.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ζ.im).const_add (wordZero n).im
  have mul' : ∀ {a b : ℝ → ℍ[ℝ]} {a' b' A B : ℍ[ℝ]}, HasDerivAt a a' 0 ∧ a 0 = A →
      HasDerivAt b b' 0 ∧ b 0 = B →
        HasDerivAt (fun r => a r * b r) (a' * B + A * b') 0 ∧ a 0 * b 0 = A * B :=
    fun {a b a' b' A B} ha hb => ha.2 ▸ hb.2 ▸ ⟨ha.1.mul hb.1, rfl⟩
  have key : ∀ {W : ℝ → ℍ[ℝ]} {w : ℍ[ℝ]} {x : ℝ → ℝ} {ξ : ℝ} (i : Fin 2), HasDerivAt W w 0 →
      W 0 = -1 → HasDerivAt x ξ 0 → x 0 = stepCenter i →
        (HasDerivAt (fun r => stepTo (W r) i (x r)) ((1 / 2 : ℝ) • w - ((20 * ξ : ℝ) : ℍ[ℝ])) 0 ∧
          stepTo (W 0) i (x 0) = 0) ∧
        HasDerivAt (fun r => stepTo (W r) (i + 1) (x r)) (((i : ℕ) : ℝ) • w) 0 ∧
          stepTo (W 0) (i + 1) (x 0) = ((1 - 2 * (i : ℕ) : ℝ) : ℍ[ℝ]) :=
    fun {W w x ξ} i hW hW0 hx hx0 => by
      have h1 := hasDerivAt_stepTo hW hW0 hx (hx0 ▸ hasDerivAt_pieceStep i)
      have h2 := hasDerivAt_stepTo hW hW0 hx (hx0 ▸ hasDerivAt_pieceStep_add_one i)
      rw [hx0, pieceStep_stepCenter] at h1
      rw [hx0, pieceStep_stepCenter_add_one] at h2
      refine ⟨⟨h1.congr_deriv (by norm_num), ?_⟩, h2.congr_deriv (by simp), ?_⟩
      · rw [hW0, hx0, stepTo_neg_one, pieceStep_stepCenter]
        norm_num
      · rw [hW0, hx0, stepTo_neg_one, pieceStep_stepCenter_add_one]
  have hz : wordZero n + (0 : ℝ) • ζ = wordZero n := by simp
  have hre0 := congrArg Complex.re hz
  have him0 := congrArg Complex.im hz
  have hJ' : HasDerivAt J j 0 ∧ J 0 = J 0 := ⟨hJ, rfl⟩
  obtain ⟨a0, a1⟩ := key n hU hU0 hre hre0
  obtain ⟨b1, b0⟩ := key (n + 1) hV hV0 him him0
  have e0 : ((1 - 2 * ((0 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) = 1 := by simp
  have e1 : ((1 - 2 * ((1 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) = -1 := by
    rw [← Quaternion.coe_one, ← Quaternion.coe_neg]
    norm_num
  fin_cases n
  · refine ((mul' a0 b0).1.add (mul' (mul' a1 b1) hJ').1).congr_deriv ?_
    show _ * ((1 - 2 * ((1 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) + 0 * _ + (((((0 : Fin 2) : ℕ) : ℝ) • u * 0 +
      ((1 - 2 * ((0 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) * _) * J 0 + _ * 0 * j) =
        ((20 * ζ.re : ℝ) - (1 / 2 : ℝ) • u) - ((20 * ζ.im : ℝ) - (1 / 2 : ℝ) • v) * J 0
    simp only [e0, e1, mul_neg, mul_one, zero_mul, mul_zero, add_zero, one_mul, zero_add]
    rw [← neg_sub ((1 / 2 : ℝ) • u), ← neg_sub ((1 / 2 : ℝ) • v), neg_mul, sub_neg_eq_add]
  · refine ((mul' a1 b1).1.add (mul' (mul' a0 b0) hJ').1).congr_deriv ?_
    show (_ * 0 + ((1 - 2 * ((1 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) * _) +
      ((_ * ((1 - 2 * ((0 : Fin 2) : ℕ) : ℝ) : ℍ[ℝ]) + 0 * _) * J 0 + _ * j) =
        ((20 * ζ.im : ℝ) - (1 / 2 : ℝ) • v) - ((20 * ζ.re : ℝ) - (1 / 2 : ℝ) • u) * J 0
    simp only [e0, e1, neg_mul, mul_one, zero_mul, mul_zero, add_zero, one_mul, zero_add]
    rw [← neg_sub ((1 / 2 : ℝ) • u), ← neg_sub ((1 / 2 : ℝ) • v), neg_mul, sub_neg_eq_add]

/-- The turn of the second section is a unit quaternion, if the square of `J` is `-1`. -/
theorem norm_signTurn (hJ : ‖J‖ = 1) (hJ2 : J * J = -1) (σ : ℤˣ) (z : ℂ) :
    ‖signTurn σ J z‖ = 1 :=
  norm_turnTowards (re_eq_zero_of_norm_of_mul_self hJ hJ2) hJ _

/-- **The derivative at the zeros** for both signs. -/
theorem hasDerivAt_stepWord_mul {U V J : ℝ → ℍ[ℝ]} {u v j : ℍ[ℝ]} (σ : ℤˣ) (hU : HasDerivAt U u 0)
    (hV : HasDerivAt V v 0) (hJ : HasDerivAt J j 0) (hU0 : U 0 = -1) (hV0 : V 0 = -1) (n : Fin 2)
    (ζ : ℂ) : HasDerivAt (fun r : ℝ => stepWord (U r) (V r) (J r) (wordZero n + r • ζ) *
        signTurn σ (J r) (wordZero n + r • ζ))
      (wordDeriv (J 0) n u v ζ * signTurn σ (J 0) (wordZero n)) 0 := by
  have h1 : DifferentiableAt ℝ (fun r : ℝ => signTurn σ (J r) (wordZero n + r • ζ)) 0 := by
    have hz : Differentiable ℝ fun r : ℝ => wordZero n + r • ζ :=
      (differentiable_id.smul_const ζ).const_add _
    have ht : Differentiable ℝ turns := contDiff_turns.differentiable (by simp)
    have h2 : Differentiable ℝ fun r : ℝ => Real.pi * (signAngle σ *
        (turns (wordZero n + r • ζ).re + turns (wordZero n + r • ζ).im)) :=
      (((ht.comp (Complex.reCLM.differentiable.comp hz)).add
        (ht.comp (Complex.imCLM.differentiable.comp hz))).const_mul _).const_mul _
    exact (h2.cos.differentiableAt.smul_const 1).add
      (h2.sin.differentiableAt.smul hJ.differentiableAt)
  have h2 := (hasDerivAt_stepWord hU hV hJ hU0 hV0 n ζ).mul h1.hasDerivAt
  simp only [zero_smul, add_zero, hU0, hV0, stepWord_wordZero, zero_mul] at h2
  exact h2

end Word

end FurtherProofs.PropertyP
