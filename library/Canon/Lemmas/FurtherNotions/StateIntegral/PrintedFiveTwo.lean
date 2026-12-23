import Canon.Lemmas.StateIntegral.FiveTwoSummand
import Canon.Lemmas.StateIntegral.GenericBandEvaluation
import Canon.Lemmas.StateIntegral.ResidueSum

/-!
# The printed evaluation of the state integral of the knot 5₂

Garoufalidis and Kashaev write the state integral of the knot `5₂` at `b = √(M/N)` as a sum over the
solutions of `z ^ 2 = (1 - z) ^ 3` in a band of any generic height. The sum `evaluation` has as a
parameter a further factor of each term, which is `1` in print.

With principal logarithms the printed sum depends on the height for `M = N = 1`, so it is not the
integral. With the factor `branchFactor` it is the formula of
`StateIntegral.value_two_three_eq_finsum_saddles`.

## Main definitions

* `FurtherNotions.FiveTwo.evaluation`: the sum, with its parameter.
* `FurtherNotions.FiveTwo.branchFactor`: the factor for the branch of the logarithm of `1 - z`.

## Main results

* `FurtherNotions.FiveTwo.exists_ne_evaluation_one_one`: no number is the printed sum at every height.
* `FurtherNotions.FiveTwo.not_forall_value_eq_printed`: the printed formula, as we read and formalise it, does not agree in Lean with the state integral.
-/

noncomputable section

open Complex Filter StateIntegral
open scoped Topology

namespace FurtherNotions.FiveTwo

variable {A B M N : ℕ} {P Q : ℤ} {s : ℝ} {w : ℂ}

/-! ### The formula -/

/-- The sum over `0 ≤ k < MN` of the products of the two printed summands, the first in `x` at `q₊`
and the residue of `kP` modulo `N`, the second in `y` at `q₋` and the residue of `kQ` modulo `M`. -/
def residueSum (M N : ℕ) (P Q : ℤ) (x y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (M * N),
    let i : ℕ := ((k * P) % (N : ℤ)).toNat
    let j : ℕ := ((k * Q) % (M : ℤ)).toNat
    let qp : ℂ := rootOfUnity M N
    let qm : ℂ := rootOfUnity N M
    qp ^ (i * (i + 1)) * x ^ (2 * i) / (∏ l ∈ Finset.Icc 1 i, (1 - qp ^ l * x) ^ 3) *
      (qm ^ (j * (j + 1)) * y ^ (2 * j) / ∏ l ∈ Finset.Icc 1 j, (1 - qm ^ l * y) ^ 3)

/-- The printed term of `w`. -/
def printedTerm (M N : ℕ) (P Q : ℤ) (w : ℂ) : ℂ :=
  let z : ℂ := exp (2 * Real.pi * ratS M N * w)
  let θp : ℂ := exp (2 * Real.pi * ratB M N * w)
  let θm : ℂ := exp (2 * Real.pi * w / ratB M N)
  exp (3 * I * rogersDilogAt z (2 * Real.pi * ratS M N * w) / (2 * Real.pi * M * N)) *
      exp (3 * (2 * (M : ℂ) + 1) * (2 * N + 1) / (4 * M * N) * log (1 - z)) *
      residueSum M N P Q θp θm /
    ((2 + 3 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 3 *
      cyclicDilogFull M θm (rootOfUnity N M) ^ 3)

/-- The factor `exp (2πim (1 + 2 (M + N) - 2isw) / (4MN))` of the term of `w`, where
`2πim = 2 (2πsw - πi) - 3 log (1 - z)` for `z = exp (2πsw)`. -/
def branchFactor (M N : ℕ) (w : ℂ) : ℂ :=
  exp ((2 * (2 * Real.pi * ratS M N * w - Real.pi * I) -
      3 * log (1 - exp (2 * Real.pi * ratS M N * w))) *
    (1 + 2 * ((M : ℂ) + N) - 2 * I * ratS M N * w) / (4 * M * N))

/-- The right-hand side of the evaluation at `b = √(M/N)`, in the band of height `h`, with a further
factor `E` of each term. In print `E` is `1`. -/
def evaluation (M N : ℕ) (P Q : ℤ) (E : ℂ → ℂ) (h : ℝ) : ℂ :=
  exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
    (ratS M N : ℂ)⁻¹ * ∑ᶠ w ∈ saddles 2 3 (ratS M N) h, E w * printedTerm M N P Q w

/-! ### Bands that cross a solution -/

/-- If a function changes across the height of one solution, its sum over the solutions in a band
changes when the edges of the band cross that height. -/
theorem exists_finsum_saddles_ne (hA : 0 < A) (hAB : A < B) (hs : 0 < s) {f : ℂ → ℂ}
    (hw : gluingFunction A B (exp (2 * Real.pi * s * w)) = 1)
    (hu : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 → v.im = w.im → v = w)
    (hf : f (w + I / s) ≠ f w) {a b : ℝ} (ha : a < s * w.im) (hb : s * w.im < b) (c : ℂ) :
    ∃ h : ℝ, a < h ∧ h < b ∧
      (∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 → ∀ k : ℤ, s * v.im - h ≠ k) ∧
      c ≠ ∑ᶠ v ∈ saddles A B s h, f v := by
  have him (v : ℂ) (n : ℤ) : s * (v + n * (I / s)).im = s * v.im + n := by
    simp [div_ofReal_im]
    field_simp
  have hroot {v : ℂ} (hv : gluingFunction A B (exp (2 * Real.pi * s * v)) = 1) (n : ℤ) :
      gluingFunction A B (exp (2 * Real.pi * s * (v + n * (I / s)))) = 1 := by
    rwa [bandExp_add_int hs.ne']
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δ < 1 / 2 ∧ δ < s * w.im - a ∧ δ < b - s * w.im) ∧
      ∀ v ∈ saddles A B s (s * w.im - 1 / 2) \ {w}, δ < |s * v.im - s * w.im| := by
    refine Eventually.filter_mono nhdsWithin_le_nhds (((eventually_lt_nhds one_half_pos).and
      ((eventually_lt_nhds (sub_pos.2 ha)).and (eventually_lt_nhds (sub_pos.2 hb)))).and
      ((eventually_all_finite (finite_saddles hA hAB hs.ne').sdiff).2 fun v hv =>
        eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 fun he =>
          hv.2 (hu v hv.1.1 (mul_left_cancel₀ hs.ne' he))))))
  obtain ⟨δ, ⟨⟨h2, ha', hb'⟩, hF⟩, h0 : 0 < δ⟩ := (hev.and self_mem_nhdsWithin).exists
  -- no other solution lies within `δ` of the height of `w`
  have hnear {v : ℂ} (hv : gluingFunction A B (exp (2 * Real.pi * s * v)) = 1)
      (h : |s * v.im - s * w.im| ≤ δ) : v = w := by
    by_contra hne
    refine (hF v ⟨⟨hv, ?_, ?_⟩, hne⟩).not_ge h <;> linarith [abs_le.1 h]
  have hgen {h : ℝ} (hh : |h - s * w.im| = δ) (v : ℂ)
      (hv : gluingFunction A B (exp (2 * Real.pi * s * v)) = 1) (k : ℤ) : s * v.im - h ≠ k := by
    intro hk
    have he : s * (v + (-k : ℤ) * (I / s)).im = h := by rw [him]; push_cast; linarith
    have := hnear (hroot hv (-k)) (by rw [he, hh])
    rw [this] at he
    rw [he, sub_self, abs_zero] at hh
    exact h0.ne hh
  set A' : Set ℂ := {v | gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 ∧
    s * w.im + δ < s * v.im ∧ s * v.im < s * w.im + 1 - δ}
  have h1 : saddles A B s (s * w.im - δ) = insert w A' := by
    ext v
    constructor
    · rintro ⟨hv, hl, hr⟩
      rcases lt_or_ge (s * w.im + δ) (s * v.im) with h | h
      · exact .inr ⟨hv, h, by linarith⟩
      · exact .inl (hnear hv (abs_le.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hv, hl, hr⟩)
      · exact ⟨hw, by linarith, by linarith⟩
      · exact ⟨hv, by linarith, by linarith⟩
  have h2 : saddles A B s (s * w.im + δ) = insert (w + I / s) A' := by
    have h1' := him w 1
    have hr1 := hroot hw 1
    rw [Int.cast_one, one_mul] at h1' hr1
    ext v
    constructor
    · rintro ⟨hv, hl, hr⟩
      rcases lt_or_ge (s * v.im) (s * w.im + 1 - δ) with h | h
      · exact .inr ⟨hv, by linarith, h⟩
      · refine .inl ?_
        have := hnear (hroot hv (-1)) (by
          rw [him]
          push_cast
          exact abs_le.2 ⟨by linarith, by linarith⟩)
        rw [← this]
        push_cast
        ring
    · rintro (rfl | ⟨hv, hl, hr⟩)
      · exact ⟨hr1, by linarith, by linarith⟩
      · exact ⟨hv, by linarith, by linarith⟩
  have hfin : A'.Finite := (finite_saddles hA hAB hs.ne').subset (h1 ▸ Set.subset_insert w A')
  have hsum1 := finsum_mem_insert f (fun h : w ∈ A' => by linarith [h.2.1]) hfin
  have hsum2 := finsum_mem_insert f (a := w + I / s) (fun h => by
    have := him w 1
    rw [Int.cast_one, one_mul] at this
    linarith [h.2.2]) hfin
  by_cases hc : c = ∑ᶠ v ∈ saddles A B s (s * w.im - δ), f v
  · refine ⟨s * w.im + δ, by linarith, by linarith, hgen (by simp [abs_of_pos h0]), fun hc' =>
      hf ?_⟩
    rw [h2, hsum2, hc, h1, hsum1] at hc'
    exact (add_right_cancel hc').symm
  · exact ⟨s * w.im - δ, by linarith, by linarith, hgen (by simp [abs_of_pos h0]), hc⟩

/-- At two points of the same height the values `exp (2πsw)` differ by a positive real factor. -/
theorem exp_eq_mul_of_im_eq {v w : ℂ} (h : v.im = w.im) :
    exp (2 * Real.pi * s * v) = (Real.exp (2 * Real.pi * s * (v.re - w.re)) : ℝ) *
      exp (2 * Real.pi * s * w) := by
  rw [ofReal_exp, ← exp_add]
  congr 1
  apply Complex.ext <;> simp [h]
  ring

/-- If the term of one solution changes across its height, no number is the evaluation for every
height near it. -/
theorem exists_ne_evaluation (hM : 0 < M) (hN : 0 < N) {E : ℂ → ℂ}
    (hw : gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * w)) = 1)
    (hu : ∀ v : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * v)) = 1 → v.im = w.im →
      exp (2 * Real.pi * ratS M N * v) = exp (2 * Real.pi * ratS M N * w))
    (hE : E (w + I / ratS M N) * printedTerm M N P Q (w + I / ratS M N) ≠
      E w * printedTerm M N P Q w)
    {a b : ℝ} (ha : a < ratS M N * w.im) (hb : ratS M N * w.im < b) (c : ℂ) :
    ∃ h : ℝ, a < h ∧ h < b ∧
      (∀ v : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * v)) = 1 →
        ∀ k : ℤ, ratS M N * v.im - h ≠ k) ∧
      c ≠ evaluation M N P Q E h := by
  have hs := ratS_pos hM hN
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_finsum_saddles_ne two_pos (by norm_num) hs
    (f := fun w => E w * printedTerm M N P Q w) hw
    (fun v hv hvw => eq_of_exp_eq_of_abs_im_lt hs.ne' (hu v hv hvw) (by simp [hvw])) hE ha hb
    ((exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
      (ratS M N : ℂ)⁻¹)⁻¹ * c)
  refine ⟨h, h1, h2, h3, fun hc => h4 ?_⟩
  rw [hc, evaluation, inv_mul_cancel_left₀
    (mul_ne_zero (exp_ne_zero _) (inv_ne_zero (ofReal_ne_zero.2 hs.ne')))]

/-! ### The terms -/

/-- `g = 1` is the equation `z ^ 2 = (1 - z) ^ 3`. -/
theorem gluingFunction_two_three_eq_one_iff {z : ℂ} :
    gluingFunction 2 3 z = 1 ↔ z ^ 2 = (1 - z) ^ 3 := by
  refine ⟨fun h => by simpa using pow_eq_of_gluingFunction_eq_one three_pos h, fun h => ?_⟩
  have h1 : 1 - z ≠ 0 := fun h1 => by
    rw [h1, ← sub_eq_zero.1 h1] at h
    norm_num at h
  rw [gluingFunction, neg_sq, h, div_self (pow_ne_zero 3 h1)]

/-- At a root of `g = 1` the number `z g'(z)` is not zero. -/
theorem two_add_ne_zero {z : ℂ} (hg : gluingFunction 2 3 z = 1) : 2 + 3 * z / (1 - z) ≠ 0 := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one three_pos hg).symm
  intro h
  have h2 : z = -2 := by
    field_simp at h
    linear_combination h
  rw [h2, gluingFunction] at hg
  norm_num at hg

/-- The parameters `θ₊` and `θ₋` through the scale `s`. -/
theorem exp_ratB (hM : 0 < M) (hN : 0 < N) (w : ℂ) :
    exp (2 * Real.pi * ratB M N * w) = exp (2 * Real.pi * ratS M N * w / N) ∧
      exp (2 * Real.pi * w / ratB M N) = exp (2 * Real.pi * ratS M N * w / M) := by
  have hs : (ratS M N : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos hM hN).ne'
  have hsq : (ratS M N : ℂ) * ratS M N = M * N := by
    rw [← ofReal_mul, ratS_mul_self]; push_cast; rfl
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [ratB_eq_div hM hN, ofReal_div, ofReal_natCast]
  constructor
  · congr 1
    field_simp
    linear_combination -w * hsq
  · congr 1
    field_simp

/-- The term of the printed formula with its branch factor, through the closed form of the
integrand. -/
theorem branchFactor_mul_printedTerm (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hg : gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * w)) = 1) :
    exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
        (branchFactor M N w * printedTerm M N P Q w) =
      I⁻¹ * leftIntegrand 2 3 M N (2 * Real.pi * ratS M N * w) /
          (2 + 3 * exp (2 * Real.pi * ratS M N * w) / (1 - exp (2 * Real.pi * ratS M N * w))) *
        residueSum M N P Q (exp (2 * Real.pi * ratS M N * w / N))
          (exp (2 * Real.pi * ratS M N * w / M)) := by
  have hX := one_sub_mem_slitPlane_of_gluingFunction_eq_one three_pos (by decide) hg
  rw [inv_I_mul_leftIntegrand_eq hM hN hMN hX, branchFactor, printedTerm, (exp_ratB hM hN w).1,
    (exp_ratB hM hN w).2]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  generalize log (1 - exp (2 * Real.pi * ratS M N * w)) = l
  have harg : -(((3 : ℕ) * l - (2 : ℕ) * (2 * Real.pi * ratS M N * w - I * Real.pi)) /
        (2 * Real.pi * I)) * (2 * Real.pi * ratS M N * w + I * Real.pi * (2 * ((M : ℂ) + N) + 1)) /
        (2 * M * N) =
      (2 * (2 * Real.pi * ratS M N * w - Real.pi * I) - 3 * l) *
        (1 + 2 * ((M : ℂ) + N) - 2 * I * ratS M N * w) / (4 * M * N) := by
    push_cast
    field_simp
    ring_nf
    linear_combination (-16 * Real.pi * ratS M N * w * I +
      32 * Real.pi * (ratS M N : ℂ) ^ 2 * w ^ 2 - 24 * ratS M N * w * l) * I_sq
  rw [harg]
  push_cast
  rw [show (3 : ℂ) * 2 = 6 by norm_num]
  generalize 2 + 3 * exp (2 * Real.pi * ratS M N * w) / (1 - exp (2 * Real.pi * ratS M N * w)) = D
  ring

/-! ### The case `M = N = 1` -/

/-- The real part of a solution of `z ^ 2 = (1 - z) ^ 3` off the real axis is a root of a cubic. -/
theorem cubic_re {z : ℂ} (h : z ^ 2 = (1 - z) ^ 3) (hz : z.im ≠ 0) :
    8 * z.re ^ 3 - 16 * z.re ^ 2 + 14 * z.re - 5 = 0 := by
  have hre := congrArg re h
  have him := congrArg im h
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, sub_re, sub_im, one_re, one_im, zero_sub]
    at hre him
  have hy : z.im ^ 2 = 3 * z.re ^ 2 - 4 * z.re + 3 :=
    mul_left_cancel₀ hz (by linear_combination -him)
  linear_combination -hre - (3 * z.re - 2) * hy

/-- A solution of `z ^ 2 = (1 - z) ^ 3` in the lower half-plane. -/
theorem exists_root_im_neg : ∃ z : ℂ, z.im < 0 ∧ z ^ 2 = (1 - z) ^ 3 := by
  obtain ⟨x, -, hx⟩ := intermediate_value_Ioo
    (f := fun x : ℝ => 8 * x ^ 3 - 16 * x ^ 2 + 14 * x - 5) (a := 0) (b := 1) (by norm_num)
    (by fun_prop) (show (0 : ℝ) ∈ _ by norm_num)
  have h0 : 0 < 3 * x ^ 2 - 4 * x + 3 := by nlinarith [sq_nonneg (x - 2 / 3)]
  refine ⟨⟨x, -√(3 * x ^ 2 - 4 * x + 3)⟩, neg_neg_of_pos (Real.sqrt_pos.2 h0), ?_⟩
  have hy := Real.sq_sqrt h0.le
  generalize √(3 * x ^ 2 - 4 * x + 3) = y at hy
  apply Complex.ext <;>
    simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, sub_re, sub_im, one_re, one_im,
      zero_sub]
  · linear_combination -hx - (3 * x - 2) * hy
  · linear_combination y * hy

/-- The state sum for `M = N = 1`. -/
theorem residueSum_one_one (P Q : ℤ) (x y : ℂ) : residueSum 1 1 P Q x y = 1 := by
  simp [residueSum]

/-- The printed term for `M = N = 1` after a translation by `i`. -/
theorem printedTerm_one_one_add (P Q : ℤ) (w : ℂ) :
    printedTerm 1 1 P Q (w + I / ratS 1 1) =
      exp (-(3 / 2) * log (1 - exp (2 * Real.pi * ratS 1 1 * w))) * printedTerm 1 1 P Q w := by
  have hs : ratS 1 1 = 1 := by simp [ratS]
  have hb : ratB 1 1 = 1 := by simp [ratB]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hX : 2 * (Real.pi : ℂ) * (w + I) = 2 * Real.pi * w + 2 * Real.pi * I := by ring
  simp only [printedTerm, residueSum_one_one, hs, hb, ofReal_one, div_one, mul_one, hX, exp_add,
    exp_two_pi_mul_I, rogersDilogAt, Nat.cast_one]
  generalize log (1 - exp (2 * Real.pi * w)) = l
  generalize dilog (exp (2 * Real.pi * w)) = d
  rw [show 3 * I * (d + 1 / 2 * (2 * Real.pi * w + 2 * Real.pi * I) * l - (Real.pi : ℂ) ^ 2 / 6) /
      (2 * Real.pi) = -(3 / 2) * l +
        3 * I * (d + 1 / 2 * (2 * Real.pi * w) * l - (Real.pi : ℂ) ^ 2 / 6) / (2 * Real.pi) by
    field_simp
    linear_combination 6 * Real.pi * l * I_sq, exp_add]
  ring

/-- The printed term for `M = N = 1` is not zero. -/
theorem printedTerm_one_one_ne_zero (P Q : ℤ)
    (hg : gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w)) = 1) :
    printedTerm 1 1 P Q w ≠ 0 := by
  have h := branchFactor_mul_printedTerm (P := P) (Q := Q) one_pos one_pos
    (Nat.coprime_one_right 1) hg
  intro h'
  rw [h', mul_zero, mul_zero, residueSum_one_one, mul_one] at h
  exact div_ne_zero (mul_ne_zero (inv_ne_zero I_ne_zero) (exp_ne_zero _)) (two_add_ne_zero hg)
    h.symm

/-- The printed term for `M = N = 1` changes under a translation by `i`. -/
theorem printedTerm_one_one_ne (P Q : ℤ)
    (hg : gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w)) = 1) :
    printedTerm 1 1 P Q (w + I / ratS 1 1) ≠ printedTerm 1 1 P Q w := by
  have h0 := printedTerm_one_one_ne_zero P Q hg
  have hz := gluingFunction_two_three_eq_one_iff.1 hg
  have h1 := sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one three_pos hg).symm
  rw [printedTerm_one_one_add, Ne, mul_eq_right₀ h0]
  generalize exp (2 * Real.pi * ratS 1 1 * w) = z at *
  intro he
  have h3 : (1 - z) ^ 3 = 1 := by
    calc (1 - z) ^ 3 = exp ((3 : ℕ) * log (1 - z)) := by rw [exp_nat_mul, exp_log h1]
      _ = (exp (-(3 / 2) * log (1 - z)) ^ 2)⁻¹ := by
        rw [← exp_nat_mul, ← exp_neg]
        congr 1
        push_cast
        ring
      _ = 1 := by rw [he, one_pow, inv_one]
  rw [h3] at hz
  have : z = 3 / 4 := by linear_combination -1 / 4 * (h3 - (3 - z) * hz)
  norm_num [this] at hz

/-- **The printed formula for `M = N = 1`** is not the same number for all heights of the band. -/
theorem exists_ne_evaluation_one_one (P Q : ℤ) (c : ℂ) : ∃ h : ℝ, -1 < h ∧ h < 0 ∧
    (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w)) = 1 →
      ∀ k : ℤ, ratS 1 1 * w.im - h ≠ k) ∧
    c ≠ evaluation 1 1 P Q (fun _ => 1) h := by
  obtain ⟨z, hz, hz'⟩ := exists_root_im_neg
  have hs' : (ratS 1 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ratS_pos one_pos one_pos).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set w : ℂ := log z / (2 * Real.pi * ratS 1 1) with hw
  have hX : 2 * Real.pi * ratS 1 1 * w = log z := by
    rw [hw]; field_simp
  have him : 2 * Real.pi * (ratS 1 1 * w.im) = arg z := by
    rw [← log_im, ← hX]
    simp
    ring
  have hexp : exp (2 * Real.pi * ratS 1 1 * w) = z := by rw [hX, exp_log hz0]
  have hg : gluingFunction 2 3 (exp (2 * Real.pi * ratS 1 1 * w)) = 1 := by
    rwa [hexp, gluingFunction_two_three_eq_one_iff]
  have harg := arg_neg_iff.2 hz
  have harg' := neg_pi_lt_arg z
  refine exists_ne_evaluation one_pos one_pos hg (fun v hv hvw => ?_)
    (by simpa using printedTerm_one_one_ne P Q hg) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]) c
  rw [exp_eq_mul_of_im_eq hvw, hexp] at hv ⊢
  have ht := Real.exp_pos (2 * Real.pi * ratS 1 1 * (v.re - w.re))
  generalize Real.exp _ = t at *
  have h1 := cubic_re hz' hz.ne
  have h2 := cubic_re (gluingFunction_two_three_eq_one_iff.1 hv) (by simp [ht.ne', hz.ne])
  rw [re_ofReal_mul] at h2
  have h3 : (t * z.re - z.re) *
      (8 * ((t * z.re) ^ 2 + t * z.re * z.re + z.re ^ 2) - 16 * (t * z.re + z.re) + 14) = 0 := by
    linear_combination h2 - h1
  have h4 : t * z.re - z.re = 0 := (mul_eq_zero.1 h3).resolve_right
    (by nlinarith [sq_nonneg (t * z.re - z.re), sq_nonneg (t * z.re + z.re - 4 / 3)])
  have h5 : z.re ≠ 0 := fun h => by norm_num [h] at h1
  rw [mul_right_cancel₀ h5 ((sub_eq_zero.1 h4).trans (one_mul _).symm), ofReal_one, one_mul]

/-! ### The state integral -/

/-- **Read with principal logarithms, the printed formula, as we read and formalise it, does not agree in Lean with the state integral.** Our formalisation of it fails in Lean for `M = N = 1`. -/
theorem not_forall_value_eq_printed :
    ¬ ∀ (M N : ℕ) (P Q : ℤ) (h ε : ℝ), 0 < M → 0 < N → M.Coprime N → (M : ℤ) * P + N * Q = 1 →
      -(((M : ℝ) + N) / 2) < h → h < 0 →
      (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * w)) = 1 →
        ∀ k : ℤ, ratS M N * w.im - h ≠ k) →
      0 < ε → ε < (ratB M N + (ratB M N)⁻¹) / 2 →
      value 2 3 (ratB M N) ε = evaluation M N P Q (fun _ => 1) h := by
  intro H
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_ne_evaluation_one_one 1 0 (value 2 3 (ratB 1 1) (1 / 2))
  exact h4 (H 1 1 1 0 h (1 / 2) one_pos one_pos (Nat.coprime_one_right 1) (by norm_num)
    (by norm_num; exact h1) h2 h3 (by norm_num) (by simp [ratB]; norm_num))

end FurtherNotions.FiveTwo

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
