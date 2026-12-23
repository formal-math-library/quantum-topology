import Canon.Lemmas.Checks.QuantumGroup.TetrahedralSymmetry
import Canon.Lemmas.FSymbol.SU2Four
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.TuraevViro.Complement
import Canon.Published2.AnyonModel.SU2

/-!
# The F-symbols of `SU(2)₄`

The proofs list the F-symbols of `SU(2)` at level four in a table. They are the official F-symbols
of the anyon model `SU(2)_k` for `k = 4`, which are products of square roots of quantum dimensions
and quantum `6j`-symbols.

At this level the quantum integers `[1], …, [5]` are `1, √3, 2, √3, 1`. So all factors of the
official formula are products of powers of `√2` and `√3`, and the kernel compares the exponents.

## Main results

* `Published2.Links.SU2Four.fSymbol_eq`: the F-symbols agree.
-/

open FSymbol.SU2Four FSymbol.SU2Four.ZSqrt23 QuantumGroup Finset
open Checks.TetrahedralSymmetry

noncomputable section

namespace Published2.Links.SU2Four

/-- A product of powers of `√2` and `√3`. -/
def mono (p q : ℤ) : ℝ :=
  √2 ^ p * √3 ^ q

theorem mono_mul (p q p' q' : ℤ) : mono p q * mono p' q' = mono (p + p') (q + q') := by
  rw [mono, mono, mono, zpow_add₀ (by simp), zpow_add₀ (by simp)]
  ring

theorem mono_div (p q p' q' : ℤ) : mono p q / mono p' q' = mono (p - p') (q - q') := by
  rw [mono, mono, mono, zpow_sub₀ (by simp), zpow_sub₀ (by simp)]
  ring

theorem mono_nonneg (p q : ℤ) : 0 ≤ mono p q := by
  unfold mono
  positivity

theorem sqrt_mono (p q : ℤ) : √(mono (2 * p) (2 * q)) = mono p q := by
  rw [two_mul, two_mul, ← mono_mul, Real.sqrt_mul_self (mono_nonneg p q)]

/-- The exponents of `2` (for `d = 3`) and of `√3` (for `d = 2`) in the quantum factorials. -/
def expo (d n : ℕ) : ℤ :=
  (n / d : ℕ)

/-- The quantum integers at the level `6`. -/
theorem sin_div_sin {m : ℕ} (hm : m ≤ 4) :
    Real.sin (Real.pi * (m + 1) / (6 : ℕ)) / Real.sin (Real.pi / (6 : ℕ)) =
      mono (2 * (expo 3 (m + 1) - expo 3 m)) (expo 2 (m + 1) - expo 2 m) := by
  have h1 : Real.sin (Real.pi / (6 : ℕ)) = 1 / 2 := Real.sin_pi_div_six
  have h2 : Real.sin (Real.pi * ((1 : ℕ) + 1) / (6 : ℕ)) = √3 / 2 :=
    (congrArg Real.sin (by push_cast; ring)).trans Real.sin_pi_div_three
  have h3 : Real.sin (Real.pi * ((2 : ℕ) + 1) / (6 : ℕ)) = 1 :=
    (congrArg Real.sin (by push_cast; ring)).trans Real.sin_pi_div_two
  have h4 : Real.sin (Real.pi * ((3 : ℕ) + 1) / (6 : ℕ)) = √3 / 2 := by
    rw [← Real.sin_pi_sub]
    exact (congrArg Real.sin (by push_cast; ring)).trans Real.sin_pi_div_three
  have h5 : Real.sin (Real.pi * ((4 : ℕ) + 1) / (6 : ℕ)) = 1 / 2 := by
    rw [← Real.sin_pi_sub]
    exact (congrArg Real.sin (by push_cast; ring)).trans Real.sin_pi_div_six
  interval_cases m
  · simp [mono, expo]
  · rw [h1, h2]
    simp [mono, expo]
  · rw [h1, h3]
    simp [mono, expo, zpow_ofNat]
  · rw [h1, h4]
    simp [mono, expo]
  · rw [h1, h5]
    simp [mono, expo]

/-- The quantum factorials at the level `6`. -/
theorem sineFactorial_six {n : ℕ} (hn : n ≤ 5) :
    sineFactorial 6 n = mono (2 * expo 3 n) (expo 2 n) := by
  induction n with
  | zero => simp [sineFactorial, mono, expo]
  | succ n ih =>
    have h := ih (by omega)
    rw [sineFactorial] at h ⊢
    rw [prod_range_succ, h, sin_div_sin (by omega), mono_mul]
    congr 1 <;> ring

theorem sineFactorial_six_eq_zero {n : ℕ} (hn : 6 ≤ n) : sineFactorial 6 n = 0 := by
  refine prod_eq_zero (mem_range.2 hn : 5 ∈ range n) ?_
  norm_num

/-- The quantum dimensions at the level `6`. -/
theorem su2Dim_four (a : Fin 5) : AnyonModel.su2Dim 4 a =
    mono (2 * (expo 3 (a + 1) - expo 3 a)) (expo 2 (a + 1) - expo 2 a) := by
  rw [← sin_div_sin (by omega), AnyonModel.su2Dim]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

/-- The exponents in the square of the factor of a face. -/
def faceExpo (d a b c : ℕ) : ℤ :=
  expo d ((a + b - c) / 2) + expo d ((a + c - b) / 2) + expo d ((b + c - a) / 2) -
    expo d ((a + b + c) / 2 + 1)

/-- The square of the factor of a face. -/
theorem face_six {a b c : ℕ} (h : TuraevViro.Admissible 6 a b c) :
    face (sineFactorial 6) (a / 2) (b / 2) (c / 2) =
      √(mono (2 * faceExpo 3 a b c) (faceExpo 2 a b c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e1 : ⌊(a : ℚ) / 2 - b / 2 + c / 2⌋₊ = (a + c - b) / 2 := by
    rw [← floor_half_add_sub]
    congr 1
    ring
  have e2 : ⌊-((a : ℚ) / 2) + b / 2 + c / 2⌋₊ = (b + c - a) / 2 := by
    rw [← floor_half_add_sub]
    congr 1
    ring
  have e3 : ⌊(a : ℚ) / 2 + b / 2 + c / 2⌋₊ = (a + b + c) / 2 := by
    rw [show (a : ℚ) / 2 + b / 2 + c / 2 = ((a + b + c : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  rw [face, floor_half_add_sub, e1, e2, e3, sineFactorial_six (by omega),
    sineFactorial_six (by omega), sineFactorial_six (by omega), sineFactorial_six (by omega),
    mono_mul, mono_mul, mono_div, faceExpo, faceExpo]
  congr 2
  ring

/-- The exponents in the square of the factors of the faces and of the quantum dimensions. -/
def factorExpo (d a b c u e f : ℕ) : ℤ :=
  faceExpo d a b e + faceExpo d a u f + faceExpo d c b f + faceExpo d c u e +
    (expo d (e + 1) - expo d e) + (expo d (f + 1) - expo d f)

/-- The exponents in a term of the alternating sum of Racah's formula. -/
def termExpo (d a b c u e f z : ℕ) : ℤ :=
  expo d (z + 1) - (expo d (z - (a + b + e) / 2) + expo d (z - (a + u + f) / 2) +
    expo d (z - (c + b + f) / 2) + expo d (z - (c + u + e) / 2) +
      (expo d ((a + b + c + u) / 2 - z) + expo d ((a + e + c + f) / 2 - z) +
        expo d ((b + e + u + f) / 2 - z)))

/-- The range of the alternating sum of Racah's formula. -/
def inRange (a b c u e f z : ℕ) : Bool :=
  (Nat.ble ((a + b + e) / 2) z && (Nat.ble ((a + u + f) / 2) z && (Nat.ble ((c + b + f) / 2) z &&
    Nat.ble ((c + u + e) / 2) z))) && (Nat.ble z ((a + b + c + u) / 2) &&
      (Nat.ble z ((a + e + c + f) / 2) && Nat.ble z ((b + e + u + f) / 2)))

/-- The exponents of `√2` in six times a term of the official formula. -/
def expTwo (a b c u e f z : ℕ) : ℤ :=
  factorExpo 3 a b c u e f + 2 * termExpo 3 a b c u e f z + 2

/-- The exponents of `√3` in six times a term of the official formula. -/
def expThree (a b c u e f z : ℕ) : ℤ :=
  factorExpo 2 a b c u e f / 2 + termExpo 2 a b c u e f z + 2

/-- A power in `ℤ[√2, √3]`. -/
def pw (x : ZSqrt23) : ℕ → ZSqrt23
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => mul x (pw x n)

/-- Six times a term of the official formula. -/
def term (a b c u e f z : ℕ) : ZSqrt23 :=
  cond (inRange a b c u e f z) (mul (pw ⟨-1, 0, 0, 0⟩ ((a + b + c + u) / 2 + z))
    (mul (pw ⟨0, 1, 0, 0⟩ (expTwo a b c u e f z).toNat)
      (pw ⟨0, 0, 1, 0⟩ (expThree a b c u e f z).toNat))) ⟨0, 0, 0, 0⟩

/-- The test that the table agrees with the official formula, and that the exponents are integers
and not negative. -/
def tableCheck : Bool :=
  all5 fun a => all5 fun b => all5 fun e => cond (fusB a b e) (
  all5 fun c => all5 fun u => cond (fusB e c u) (
  all5 fun f => cond (fusB b c f && fusB a f u) (
    decide (factorExpo 2 a b c u e f % 2 = 0) && (all5 (fun z => cond (inRange a b c u e f z)
      (decide (0 ≤ expTwo a b c u e f z) && decide (0 ≤ expThree a b c u e f z)) true) &&
        beq (codeVal (fCode a b c u e f)) (sum5 (term a b c u e f)))) true) true) true

set_option maxHeartbeats 0 in
theorem tableCheck_eq : tableCheck = true := by
  decide +kernel

theorem ev_pw (x : ZSqrt23) (n : ℕ) : (pw x n).ev = x.ev ^ n := by
  induction n with
  | zero => simp [pw, ev]
  | succ n ih => rw [pw, ev_mul, ih, pow_succ']

/-- The range of the alternating sum. -/
theorem inRange_eq_true_iff {a b c u e f z : ℕ} : inRange a b c u e f z = true ↔
    z ∈ Icc (max (max ((a + b + e) / 2) ((a + u + f) / 2))
      (max ((c + b + f) / 2) ((c + u + e) / 2))) (min ((a + b + c + u) / 2)
        (min ((a + e + c + f) / 2) ((b + e + u + f) / 2))) := by
  simp only [inRange, Bool.and_eq_true, Nat.ble_eq, mem_Icc, max_le_iff, le_min_iff, and_assoc]

/-- A term of the alternating sum, times the other factors of the official formula and six. -/
theorem ev_term {a b c u e f z : ℕ} (h : inRange a b c u e f z = true)
    (h2 : 0 ≤ expTwo a b c u e f z) (h3 : 0 ≤ expThree a b c u e f z) :
    (term a b c u e f z).ev = 6 * ((-1) ^ ((a + b + c + u) / 2) *
      mono (factorExpo 3 a b c u e f) (factorExpo 2 a b c u e f / 2)) *
        ((-1) ^ z * mono (2 * termExpo 3 a b c u e f z) (termExpo 2 a b c u e f z)) := by
  have h6 : (6 : ℝ) = mono 2 2 := by
    norm_num [mono, zpow_ofNat]
  have hm : (√2 : ℝ) ^ (expTwo a b c u e f z).toNat * √3 ^ (expThree a b c u e f z).toNat =
      6 * mono (factorExpo 3 a b c u e f) (factorExpo 2 a b c u e f / 2) *
        mono (2 * termExpo 3 a b c u e f z) (termExpo 2 a b c u e f z) := by
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3, ← mono, h6,
      mono_mul, mono_mul, expTwo, expThree]
    congr 1 <;> ring
  rw [term, h, cond_true, ev_mul, ev_mul, ev_pw, ev_pw, ev_pw,
    show (⟨-1, 0, 0, 0⟩ : ZSqrt23).ev = -1 by simp [ev],
    show (⟨0, 1, 0, 0⟩ : ZSqrt23).ev = √2 by simp [ev],
    show (⟨0, 0, 1, 0⟩ : ZSqrt23).ev = √3 by simp [ev], hm, pow_add]
  ring

/-- The alternating sum of Racah's formula at the level `6`. -/
theorem raSum_six {a b c u e f : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hu : u ≤ 4)
    (he : e ≤ 4) (hf : f ≤ 4) :
    raSum (sineFactorial 6) ((a + b + e) / 2) ((a + u + f) / 2) ((c + b + f) / 2) ((c + u + e) / 2)
      ((a + b + c + u) / 2) ((a + e + c + f) / 2) ((b + e + u + f) / 2) =
        ∑ z : Fin 5, if inRange a b c u e f z = true then (-1) ^ (z : ℕ) *
          mono (2 * termExpo 3 a b c u e f z) (termExpo 2 a b c u e f z) else 0 := by
  rw [raSum, ← sum_filter_add_sum_filter_not _ (· < 5), add_eq_left.2, Fin.sum_univ_eq_sum_range
    (fun z => if inRange a b c u e f z = true then (-1) ^ z *
      mono (2 * termExpo 3 a b c u e f z) (termExpo 2 a b c u e f z) else 0), ← sum_filter]
  · refine sum_congr ?_ fun z hz => ?_
    · ext z
      rw [mem_filter, mem_filter, mem_range, inRange_eq_true_iff, and_comm]
    · rw [mem_filter, mem_range] at hz
      have h5 : z < 5 := hz.1
      have h0 : (a + b + e) / 2 ≤ z := by
        have h := hz.2
        simp only [inRange, Bool.and_eq_true, Nat.ble_eq] at h
        exact h.1.1
      rw [sineFactorial_six (by omega), sineFactorial_six (by omega), sineFactorial_six (by omega),
        sineFactorial_six (by omega), sineFactorial_six (by omega), sineFactorial_six (by omega),
        sineFactorial_six (by omega), sineFactorial_six (by omega), mul_div_assoc]
      simp only [mono_mul, mono_div, termExpo]
      congr 2
      ring
  · refine sum_eq_zero fun z hz => ?_
    rw [sineFactorial_six_eq_zero, mul_zero, zero_div]
    have := (mem_filter.1 hz).2
    omega

/-- The fusion rules of the proofs are the official ones. -/
theorem fusion_eq : fusion = AnyonModel.su2N 4 := by
  have h : ∀ a b c : Fin 5, fusion a b c ↔ AnyonModel.su2N 4 a b c := by decide
  exact funext fun a => funext fun b => funext fun c => propext (h a b c)

/-- The official F-symbols at allowed labels. -/
theorem su2F_four {a b c u e f : Fin 5} (h₁ : AnyonModel.su2N 4 a b e)
    (h₂ : AnyonModel.su2N 4 e c u) (h₃ : AnyonModel.su2N 4 b c f) (h₄ : AnyonModel.su2N 4 a f u)
    (h : factorExpo 2 a b c u e f % 2 = 0) :
    AnyonModel.su2F 4 a b c u e f = (((-1) ^ ((a + b + c + u : ℕ) / 2) *
      mono (factorExpo 3 a b c u e f) (factorExpo 2 a b c u e f / 2) *
        ∑ z : Fin 5, if inRange a b c u e f z = true then (-1) ^ (z : ℕ) *
          mono (2 * termExpo 3 a b c u e f z) (termExpo 2 a b c u e f z) else 0 : ℝ) : ℂ) := by
  have h3 (x y z : ℕ) : ⌊(x / 2 + y / 2 + z / 2 : ℚ)⌋₊ = (x + y + z) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 = ((x + y + z : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  have h4 (x y z w : ℕ) : ⌊(x / 2 + y / 2 + z / 2 + w / 2 : ℚ)⌋₊ = (x + y + z + w) / 2 := by
    rw [show (x : ℚ) / 2 + y / 2 + z / 2 + w / 2 = ((x + y + z + w : ℕ) : ℚ) / (2 : ℕ) by
      push_cast; ring, Nat.floor_div_eq_div]
  rw [AnyonModel.su2F, if_pos ⟨h₁, h₂, h₃, h₄⟩, unitarySixJ, racahFormula_eq]
  simp only [Matrix.cons_val]
  have hs : √(AnyonModel.su2Dim 4 e * AnyonModel.su2Dim 4 f) *
      (√(mono (2 * faceExpo 3 a b e) (faceExpo 2 a b e)) *
        √(mono (2 * faceExpo 3 a u f) (faceExpo 2 a u f)) *
          √(mono (2 * faceExpo 3 c b f) (faceExpo 2 c b f)) *
            √(mono (2 * faceExpo 3 c u e) (faceExpo 2 c u e))) =
      mono (factorExpo 3 a b c u e f) (factorExpo 2 a b c u e f / 2) := by
    rw [su2Dim_four, su2Dim_four, mono_mul, ← Real.sqrt_mul (mono_nonneg _ _), mono_mul,
      ← Real.sqrt_mul (mono_nonneg _ _), mono_mul, ← Real.sqrt_mul (mono_nonneg _ _), mono_mul,
      ← Real.sqrt_mul (mono_nonneg _ _), mono_mul, ← sqrt_mono (factorExpo _ _ _ _ _ _ _),
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h), factorExpo, factorExpo]
    congr 2 <;> ring
  rw [h3, h3, h3, h3, h4, h4, h4, face_six h₁, face_six h₄.swap_right,
    face_six h₃.swap_right.rotate.rotate, face_six h₂.rotate, ← hs,
    ← raSum_six (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  push_cast
  ring

/-- **The F-symbols of `SU(2)₄`.** The table of the proofs lists the official F-symbols of the anyon
model `SU(2)_k` for `k = 4`, for all labels. -/
theorem fSymbol_eq : fSymbol = AnyonModel.su2F 4 := by
  funext a b c u e f
  by_cases h : fusion a b e ∧ fusion e c u ∧ fusion b c f ∧ fusion a f u
  swap
  · rw [supported.eq_zero h, AnyonModel.su2F, if_neg (by rwa [← fusion_eq])]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have ht := all5_spec (all5_spec (all5_spec tableCheck_eq a) b) e
  simp only [show fusB a b e = true from h₁, cond_true] at ht
  have ht := all5_spec (all5_spec ht c) u
  simp only [show fusB e c u = true from h₂, cond_true] at ht
  have ht := all5_spec ht f
  simp only [show fusB b c f = true from h₃, show fusB a f u = true from h₄, Bool.and_self,
    cond_true, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨h2, hz, hsum⟩ := ht
  rw [fusion_eq] at h₁ h₂ h₃ h₄
  rw [su2F_four h₁ h₂ h₃ h₄ h2, fSymbol, fReal_eq, eq_of_beq hsum, ev_sum5,
    Complex.ofRealHom_eq_coe]
  congr 1
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  split_ifs with hr
  · have := all5_spec hz z
    rw [hr, cond_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    rw [ev_term hr this.1 this.2]
    ring
  · rw [term, Bool.eq_false_of_not_eq_true hr]
    simp [ev]

end Published2.Links.SU2Four
