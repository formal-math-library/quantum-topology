import Canon.Lemmas.Complexity.PolyTime.Raw
import Canon.Lemmas.Complexity.PolyTime.NatGauss
import Canon.Lemmas.JonesApproximation.Margin

/-!
# The post-processing of an approximate value of the Jones polynomial

An answer to the approximation problem for the Jones polynomial of a plat closure is a string of
bits that writes a complex number `u` with dyadic rational parts
(`JonesApproximation.dyadicOfBits`). The reduction of a decision problem to the approximation
problem reads off one bit from such an answer: whether the real part of `u ^ (4k)` is negative.
This file defines that bit as a function of the string (`JonesApproximation.postProcess`), computed
with natural numbers only, shows that a stack machine computes it in polynomial time, and
combines it with the angle margin of `Canon.Lemmas.JonesApproximation.Margin`.

## Main declarations

* `JonesApproximation.postGauss`: the numerators of the number that a string writes, as four
  natural numbers.
* `JonesApproximation.postProcess`, `JonesApproximation.postProcess_eq`: the post-processing
  and its meaning.
* `JonesApproximation.polyFun_postProcess`: the post-processing is computed in polynomial time.
* `JonesApproximation.postProcess_of_norm_sub_le`: the post-processing of a number close to
  `ω r ((1 - P) + e P)` tells `P ≥ 2/3` from `P ≤ 1/3`.
-/

namespace JonesApproximation

open Complexity

/-- The numerators of the number that a string of bits writes, as four natural numbers: the
magnitude of each numerator stands in the positive or in the negative place according to its
sign bit. -/
def postGauss (y : List Bool) : NatGauss :=
  (bif (dyadicParts y).1.1 then 0 else (dyadicParts y).1.2,
    bif (dyadicParts y).2.1 then 0 else (dyadicParts y).2.2,
    bif (dyadicParts y).1.1 then (dyadicParts y).1.2 else 0,
    bif (dyadicParts y).2.1 then (dyadicParts y).2.2 else 0)

/-- The four natural numbers of a string stand for its two numerators. -/
theorem val_postGauss (y : List Bool) :
    (postGauss y).val = (dyadicOfBits.numRe y : ℂ) + (dyadicOfBits.numIm y : ℂ) * Complex.I := by
  rw [numRe_eq_dyadicParts, numIm_eq_dyadicParts]
  unfold postGauss
  apply Complex.ext <;>
    cases (dyadicParts y).1.1 <;> cases (dyadicParts y).2.1 <;> simp [NatGauss.val]

/-- The number that a string writes is the Gaussian integer of its numerators divided by a
power of two. -/
theorem dyadicOfBits_eq_val_div (y : List Bool) :
    dyadicOfBits y = (postGauss y).val / ((2 ^ dyadicOfBits.exponent y : ℝ) : ℂ) := by
  rw [val_postGauss, dyadicOfBits]
  norm_num

/-- The post-processing of an answer: the one bit that tells whether the real part of the
`4k`-th power of the number that the string writes is negative, computed on the numerators. -/
def postProcess (k : ℕ) (y : List Bool) : List Bool :=
  [((postGauss y).pow (4 * k)).reNeg]

/-- The post-processing of an answer tells whether the real part of the `4k`-th power of the
number that it writes is negative. -/
theorem postProcess_eq (k : ℕ) (y : List Bool) :
    postProcess k y = [decide ((dyadicOfBits y ^ (4 * k)).re < 0)] := by
  have h : (dyadicOfBits y ^ (4 * k)).re =
      ((postGauss y).val ^ (4 * k)).re / (2 ^ dyadicOfBits.exponent y) ^ (4 * k) := by
    rw [dyadicOfBits_eq_val_div, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  have hpos : (0 : ℝ) < (2 ^ dyadicOfBits.exponent y) ^ (4 * k) := by positivity
  rw [postProcess]
  congr 1
  rw [Bool.eq_iff_iff, NatGauss.reNeg_eq_true_iff, decide_eq_true_iff, h, NatGauss.val_pow,
    div_lt_iff₀ hpos, zero_mul]

/-- The post-processing is computed in polynomial time on the codes of lists of bits. -/
theorem polyTime_postProcess (k : ℕ) : PolyTime (postProcess k) := by
  have h₁ : PolyTime fun y : List Bool => dyadicParts y := polyTime_dyadicParts
  have h₂ : PolyTime postGauss :=
    (PolyTime.bif h₁.fst.fst (polyTime_const 0) h₁.fst.snd).prodMk
      ((PolyTime.bif h₁.snd.fst (polyTime_const 0) h₁.snd.snd).prodMk
        ((PolyTime.bif h₁.fst.fst h₁.fst.snd (polyTime_const 0)).prodMk
          (PolyTime.bif h₁.snd.fst h₁.snd.snd (polyTime_const 0))))
  exact PolyTime.cons (PolyTime.natGaussReNeg (PolyTime.natGaussPow h₂ (4 * k)))
    (polyTime_const [])

/-- A stack machine computes the post-processing of every string in polynomial time. -/
theorem polyFun_postProcess (k : ℕ) : PolyFun (postProcess k) :=
  (polyTime_postProcess k).polyFun

/-- The post-processing with the angle margin. Let `e` be the phase `marginPhase k`, let
`0 ≤ P ≤ 1`, let `ω ^ (4k) = 1` and `r > 0`. If the number that a string writes is at distance at
most `r / (40k)` from `ω r ((1 - P) + e P)`, then its post-processing is the bit `true` when
`P ≥ 2/3` and the bit `false` when `P ≤ 1/3`. -/
theorem postProcess_of_norm_sub_le (k : ℕ) (hk : 0 < k) {P r : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hr : 0 < r) {ω : ℂ} (hω : ω ^ (4 * k) = 1) {y : List Bool}
    (hu : ‖dyadicOfBits y - ω * (r : ℂ) *
      (((1 - P : ℝ) : ℂ) + marginPhase k * ((P : ℝ) : ℂ))‖ ≤ r / (40 * k)) :
    (2 / 3 ≤ P → postProcess k y = [true]) ∧ (P ≤ 1 / 3 → postProcess k y = [false]) := by
  have h := re_pow_neg_and_pos_of_norm_sub_le k hk hP0 hP1 hr hω hu
  rw [postProcess_eq]
  exact ⟨fun hP => by rw [decide_eq_true (h.1 hP)],
    fun hP => by rw [decide_eq_false (not_lt.2 (h.2 hP).le)]⟩

end JonesApproximation
