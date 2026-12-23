/-
The sum over the box and the poles as the sum over the classes of flat connections.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Arithmetic
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Parameters
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Triangle
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Regrouping the leading sum by the classes of flat connections

The surgery formula gives a sum over `x i < p i` and `m < 2 D`, `D = ∏ p i`, of a function of the
numbers `m + 2 x i`, periodic modulo `2 p i` in each of them and weighted by `(-1) ^ m`. Folding
`l` to `2 p i - l` turns the sawtooth factor into its alternating sum, which is the triangle
condition, so what is left is the sum over the classes.

## Main results

* `Gauge.SeifertLeadingTerm.sum_boxTerm_eq`
-/

noncomputable section

open Finset
open scoped Real FourierTransform

namespace Gauge.SeifertLeadingTerm

variable (p : Fin 3 → ℕ) (q : Fin 3 → ℤ)

/-- The term of the leading sum at the numbers `l i`. -/
def boxTerm (r : ℕ) (l : Fin 3 → ℕ) : ℂ :=
  (𝐞 (-(∑ i, (q i : ℝ) * (l i : ℝ) ^ 2 / (4 * p i)) * r) : ℂ) *
    ((∏ i, Real.sin (π * l i / p i)) *
      (-2 * Int.sawtooth (-∑ i, (q i : ℝ) * l i / (2 * p i))) : ℝ)

variable {p q} (hp : ∀ i, 0 < p i)
include hp

/-- The term is periodic modulo twice the multiplicities. -/
theorem boxTerm_mod (r : ℕ) (l : Fin 3 → ℕ) :
    boxTerm p q r (fun i => l i % (2 * p i)) = boxTerm p q r l := by
  have hex : ∀ i, ∃ a b : ℕ, l i % (2 * p i) = a ∧ (l i : ℝ) = a + 2 * p i * b := fun i =>
    ⟨_, l i / (2 * p i), rfl, by exact_mod_cast (Nat.mod_add_div (l i) (2 * p i)).symm⟩
  choose a b ha hl using hex
  have hpR : ∀ i, (p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  simp only [boxTerm, ha]
  congr 1
  · have h : ∀ i, (q i : ℝ) * (l i : ℝ) ^ 2 / (4 * p i) =
        (q i : ℝ) * (a i : ℝ) ^ 2 / (4 * p i) +
          ((q i * (a i * b i + p i * (b i) ^ 2) : ℤ) : ℝ) := fun i => by
      have := hpR i
      rw [hl i]
      push_cast
      field_simp
      ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← Int.cast_sum, Real.fourierChar_apply,
      Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨(∑ i, q i * (a i * b i + p i * (b i) ^ 2)) * r, by push_cast; ring⟩
  · congr 1
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      have := hpR i
      rw [hl i, show π * ((a i : ℝ) + 2 * p i * b i) / p i = π * a i / p i + b i * (2 * π) by
        field_simp, Real.sin_add_nat_mul_two_pi]
    · have h : ∀ i, (q i : ℝ) * l i / (2 * p i) =
          (q i : ℝ) * a i / (2 * p i) + ((q i * b i : ℤ) : ℝ) := fun i => by
        have := hpR i
        rw [hl i]
        push_cast
        field_simp
      rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← Int.cast_sum, neg_add, ← Int.cast_neg,
        Int.sawtooth_add_intCast]

omit hp in
/-- An alternating sum of values that only see the parity. -/
theorem sum_range_two_mul (S : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ range (2 * n), (-1) ^ m * S (m % 2) = n * ∑ m ∈ range 2, (-1) ^ m * S m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      Nat.mul_mod_right, show (2 * n + 1) % 2 = 1 by omega, pow_succ, pow_mul]
    simp [sum_range_succ]
    ring

/-- The sum over the box at a fixed `m` is the sum over the residues of the parity of `m`. -/
theorem sum_box_eq (r m : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun i => range (p i)), boxTerm p q r (fun i => m + 2 * x i) =
      ∑ l ∈ Fintype.piFinset (fun i => (range (2 * p i)).filter fun l => l % 2 = m % 2),
        boxTerm p q r l := by
  refine sum_nbij (fun x i => (m + 2 * x i) % (2 * p i)) (fun x _ => ?_) (fun x hx y hy h => ?_)
    (fun l hl => ?_) fun x _ => (boxTerm_mod hp r _).symm
  · simp only [Fintype.mem_piFinset, mem_filter, mem_range]
    exact fun i => ⟨Nat.mod_lt _ (Nat.mul_pos two_pos (hp i)), by
      rw [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]⟩
  · simp only [mem_coe, Fintype.mem_piFinset, mem_range] at hx hy
    funext i
    exact ((Nat.ModEq.add_left_cancel' m (congrFun h i)).mul_left_cancel'
        two_ne_zero).eq_of_lt_of_lt
      (hx i) (hy i)
  · simp only [mem_coe, Fintype.mem_piFinset, mem_filter, mem_range] at hl
    refine ⟨fun i => (l i + 2 * p i * m - m) / 2 % p i, ?_, funext fun i => ?_⟩
    · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
      exact fun i => Nat.mod_lt _ (hp i)
    · obtain ⟨hlt, hpar⟩ := hl i
      have hle : m ≤ 2 * p i * m := Nat.le_mul_of_pos_left _ (by have := hp i; omega)
      have hev : (2 * p i * m) % 2 = 0 := by simp [mul_assoc]
      show (m + 2 * ((l i + 2 * p i * m - m) / 2 % p i)) % (2 * p i) = l i
      rw [← Nat.mul_mod_mul_left, Nat.add_mod_mod, Nat.mul_div_cancel' (by omega),
        show m + (l i + 2 * p i * m - m) = l i + 2 * p i * m by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- The residue of a number in `(0, p)` or its opposite. -/
theorem eight_terms (r : ℕ) (v : Fin 3 → ℕ) (hv : ∀ i, v i ≤ p i) :
    ∑ s : Bool × Bool × Bool,
        boxTerm p q r (fun i => if ![s.1, s.2.1, s.2.2] i then 2 * p i - v i else v i) =
      (𝐞 (-(∑ i, (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i)) * r) : ℂ) *
        ((∏ i, Real.sin (π * v i / p i)) *
          alternatingSawtooth ((q 0 : ℝ) * v 0 / (2 * p 0)) ((q 1 : ℝ) * v 1 / (2 * p 1))
            ((q 2 : ℝ) * v 2 / (2 * p 2)) : ℝ) := by
  set σ : Bool × Bool × Bool → Fin 3 → ℝ :=
    fun s i => if ![s.1, s.2.1, s.2.2] i then -1 else 1 with hσ
  have hterm : ∀ s : Bool × Bool × Bool,
      boxTerm p q r (fun i => if ![s.1, s.2.1, s.2.2] i then 2 * p i - v i else v i) =
        (𝐞 (-(∑ i, (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i)) * r) : ℂ) *
          ((∏ i, Real.sin (π * v i / p i)) *
            ((∏ i, σ s i) *
              (-2 * Int.sawtooth (-∑ i, σ s i * ((q i : ℝ) * v i / (2 * p i))))) : ℝ) := by
    intro s
    set l : Fin 3 → ℕ := fun i => if ![s.1, s.2.1, s.2.2] i then 2 * p i - v i else v i with hl
    have hcast : ∀ i, (l i : ℝ) = σ s i * v i + (1 - σ s i) * p i := fun i => by
      have := hv i
      simp only [hl, hσ]
      split_ifs
      · rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · ring
    have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = 1 - σ s i ∧ σ s i ^ 2 = 1 := fun i => by
      simp only [hσ]
      split_ifs
      · exact ⟨2, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    choose n hn hsq using hint
    have hpR : ∀ i, (p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
    have hev : ∀ i, ∃ k : ℤ, (k : ℝ) * 2 = n i := fun i => by
      have h := hn i
      simp only [hσ] at h
      split_ifs at h
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨0, by rw [h]; norm_num⟩
    choose k hk using hev
    rw [boxTerm]
    congr 1
    · apply congrArg
      apply Circle.ext
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(∑ i, q i * (k i * (v i * (1 - n i)) + k i ^ 2 * p i)) * r, ?_⟩
      have h : ∀ i, (q i : ℝ) * (l i : ℝ) ^ 2 / (4 * p i) =
          (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i) +
            ((q i * (k i * (v i * (1 - n i)) + k i ^ 2 * p i) : ℤ) : ℝ) := fun i => by
        have e : σ s i = 1 - n i := by linarith [hn i]
        have e2 := hsq i
        have := hpR i
        rw [hcast i, e] at *
        push_cast
        rw [← hk i] at e2 ⊢
        field_simp
        linear_combination (q i : ℝ) * (v i : ℝ) ^ 2 * e2
      rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← Int.cast_sum]
      push_cast
      ring
    · congr 1
      rw [← mul_assoc (∏ i, Real.sin (π * v i / p i)), ← prod_mul_distrib]
      congr 1
      · refine prod_congr rfl fun i _ => ?_
        have := hpR i
        rw [hcast i, ← hn i, ← hk i, show π * (σ s i * v i + (k i : ℝ) * 2 * p i) / p i =
          σ s i * (π * v i / p i) + (k i : ℤ) * (2 * π) by field_simp,
          Real.sin_add_int_mul_two_pi]
        simp only [hσ]
        split_ifs <;> simp [Real.sin_neg]
      · have h : ∀ i, (q i : ℝ) * l i / (2 * p i) =
            σ s i * ((q i : ℝ) * v i / (2 * p i)) + ((q i * k i : ℤ) : ℝ) := fun i => by
          have := hpR i
          rw [hcast i, ← hn i, ← hk i]
          push_cast
          field_simp
        rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← Int.cast_sum, neg_add,
          ← Int.cast_neg, Int.sawtooth_add_intCast]
  rw [sum_congr rfl fun s _ => hterm s, ← mul_sum, ← Complex.ofReal_sum, ← mul_sum]
  congr 3
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hσ, alternatingSawtooth, Fin.sum_univ_three,
    Fin.prod_univ_three]
  simp [← sub_eq_add_neg]
  ring_nf

/-- The sum over the residues of one parity is folded to the numbers in `(0, p i)`. -/
theorem sum_residues_eq (r m : ℕ) :
    ∑ l ∈ Fintype.piFinset (fun i => (range (2 * p i)).filter fun l => l % 2 = m), boxTerm p q r l =
      ∑ v ∈ Fintype.piFinset (fun i => (range (p i)).filter fun v => 0 < v ∧ v % 2 = m),
        ∑ s : Bool × Bool × Bool,
          boxTerm p q r (fun i => if ![s.1, s.2.1, s.2.2] i then 2 * p i - v i else v i) := by
  rw [← sum_product']
  refine Eq.trans (sum_subset (filter_subset (fun l => ∀ i, l i ≠ 0 ∧ l i ≠ p i) _)
    fun l hl hn => ?_).symm ?_
  · simp only [mem_filter, hl, true_and, not_forall] at hn
    obtain ⟨i, hi⟩ := hn
    have h0 : Real.sin (π * l i / p i) = 0 := by
      rcases eq_or_ne (l i) 0 with h | h
      · simp [h]
      · rw [not_not.1 fun e => hi ⟨h, e⟩, mul_div_cancel_right₀ _
          (Nat.cast_ne_zero.2 (hp i).ne'), Real.sin_pi]
    have hP : ∏ j, Real.sin (π * l j / p j) = 0 := prod_eq_zero (mem_univ i) h0
    simp only [boxTerm, hP]
    simp
  have hvec : ∀ (l : Fin 3 → ℕ) (i : Fin 3),
      ![decide (p 0 < l 0), decide (p 1 < l 1), decide (p 2 < l 2)] i = decide (p i < l i) :=
    fun l i => by fin_cases i <;> rfl
  refine sum_nbij' (fun l => (fun i => if p i < l i then 2 * p i - l i else l i,
      (decide (p 0 < l 0), decide (p 1 < l 1), decide (p 2 < l 2))))
    (fun x i => if ![x.2.1, x.2.2.1, x.2.2.2] i then 2 * p i - x.1 i else x.1 i)
    (fun l hl => ?_) (fun x hx => ?_) (fun l hl => ?_) (fun x hx => ?_) fun l hl => ?_
  all_goals simp only [mem_product, mem_univ, and_true, mem_filter, Fintype.mem_piFinset,
    mem_range] at *
  · intro i
    obtain ⟨⟨hlt, hpar⟩, h0, hne⟩ := hl.1 i, hl.2 i
    split_ifs <;> omega
  · obtain ⟨v, a, b, c⟩ := x
    simp only at *
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      obtain ⟨hlt, h0, hpar⟩ := hx i <;> split_ifs <;> omega
  · funext i
    obtain ⟨⟨hlt, hpar⟩, h0, hne⟩ := hl.1 i, hl.2 i
    simp only [hvec]
    by_cases h : p i < l i <;> simp [h]
    all_goals omega
  · obtain ⟨v, a, b, c⟩ := x
    simp only at *
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · obtain ⟨hlt, h0, hpar⟩ := hx i
      simp only
      split_ifs <;> omega
    all_goals cases a <;> cases b <;> cases c <;> simp <;> omega
  · congr 1
    funext i
    obtain ⟨⟨hlt, hpar⟩, h0, hne⟩ := hl.1 i, hl.2 i
    simp only [hvec]
    by_cases h : p i < l i <;> simp [h]
    all_goals omega

/-- A class as the alternating sawtooth: its summand up to a constant. -/
theorem sign_mul_triangleSign_eq (hco : ∀ i, IsCoprime (q i) (p i)) (r m : ℕ) {v : Fin 3 → ℕ}
    (hv : ∀ i, 0 < v i ∧ v i < p i)
    (hnd : ∑ i, halfTrace p q v i ^ 2 ≠ 1 + 2 * ∏ i, halfTrace p q v i) :
    (-1 : ℂ) ^ m * (2 * Complex.I * (-Complex.I) ^ (if 0 < eulerSum p q then (1 : ℤ) else 0) *
      ((𝐞 (-(∑ i, (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i)) * r) : ℂ) *
        ((∏ i, Real.sin (π * v i / p i)) *
          alternatingSawtooth ((q 0 : ℝ) * v 0 / (2 * p 0)) ((q 1 : ℝ) * v 1 / (2 * p 1))
            ((q 2 : ℝ) * v 2 / (2 * p 2)) : ℝ))) =
      (Real.sqrt (∏ i, p i : ℕ) : ℂ) *
        if ∑ i, halfTrace p q v i ^ 2 < 1 + 2 * ∏ i, halfTrace p q v i then
          summand p q (m, v) r else 0 := by
  have hdvd : ∀ i, ¬ (p i : ℤ) ∣ (v i : ℤ) := fun i h => by
    have := Int.le_of_dvd (by exact_mod_cast (hv i).1) h
    have := (hv i).2
    omega
  have hpR : ∀ i, (p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hp i).ne'
  have hcos : ∀ i, Real.cos (2 * π * ((q i : ℝ) * v i / (2 * p i))) = halfTrace p q v i :=
    fun i => by rw [halfTrace]; congr 1; have := hpR i; field_simp
  have hsin : ∀ i, Real.sin (2 * π * ((q i : ℝ) * v i / (2 * p i))) =
      Real.sin (π * ((v i : ℤ) * q i : ℤ) / (p i : ℤ)) :=
    fun i => by congr 1; have := hpR i; push_cast; field_simp
  have hne : ∀ i, Real.sin (2 * π * ((q i : ℝ) * v i / (2 * p i))) ≠ 0 := fun i h => by
    rw [hsin, Real.sin_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    have := hpR i
    push_cast at hn
    field_simp at hn
    exact hdvd i ((hco i).symm.dvd_of_dvd_mul_right ⟨n, by
      rify; linear_combination -hn⟩)
  rw [alternatingSawtooth_eq (hne 0) (hne 1) (hne 2) (by
    simpa [hcos, Fin.sum_univ_three, Fin.prod_univ_three] using hnd)]
  simp only [triangleSign, hcos]
  rw [show halfTrace p q v 0 ^ 2 + halfTrace p q v 1 ^ 2 + halfTrace p q v 2 ^ 2 =
    ∑ i, halfTrace p q v i ^ 2 by rw [Fin.sum_univ_three],
    show halfTrace p q v 0 * halfTrace p q v 1 * halfTrace p q v 2 =
      ∏ i, halfTrace p q v i by rw [Fin.prod_univ_three]]
  by_cases hlt : ∑ i, halfTrace p q v i ^ 2 < 1 + 2 * ∏ i, halfTrace p q v i
  · rw [if_pos hlt, if_pos hlt]
    set sq : Fin 3 → ℝ := fun i => Real.sin (2 * π * ((q i : ℝ) * v i / (2 * p i))) with hsq
    have hfib : ∀ i, (-Complex.I) ^ (1 + 2 * (m : ℤ) +
        2 * ((v i : ℤ) * q i / (p i : ℤ) + ((v i : ℤ) - 1) / (p i : ℤ))) *
          (|Real.sin (π * v i / p i)| : ℝ) =
        -Complex.I * (-1) ^ m * (Real.sign (sq i) * Real.sin (π * v i / p i) : ℝ) := fun i => by
      have h := SeifertFlow.neg_I_zpow_mul_abs_sin (q i) (a := (p i : ℤ))
        (by exact_mod_cast hp i) (v i : ℤ) m (hdvd i)
      rw [← hsin i] at h
      have hv' : Real.sin (π * ((v i : ℤ) : ℝ) / ((p i : ℤ) : ℝ)) =
          Real.sin (π * v i / p i) := by norm_num
      rw [hv', abs_mul] at h
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (abs_ne_zero.2 (hne i))) ?_
      rw [Complex.ofReal_mul] at h
      calc _ = _ := by ring
        _ = _ := h
        _ = _ := by
          push_cast
          rcases lt_or_gt_of_ne (hne i) with hs | hs
          · rw [hsq, abs_of_neg hs, Real.sign_of_neg hs]
            push_cast
            ring
          · rw [hsq, abs_of_pos hs, Real.sign_of_pos hs]
            push_cast
            ring
    have hflow : (-Complex.I) ^ flowValue p q (m, v) =
        (-Complex.I) ^ (if 0 < eulerSum p q then (1 : ℤ) else 0) *
          ∏ i, (-Complex.I) ^ (1 + 2 * (m : ℤ) +
            2 * ((v i : ℤ) * q i / (p i : ℤ) + ((v i : ℤ) - 1) / (p i : ℤ))) := by
      rw [flowValue, zpow_add₀ (neg_ne_zero.2 Complex.I_ne_zero), Fin.prod_univ_three,
        Fin.sum_univ_three, zpow_add₀ (neg_ne_zero.2 Complex.I_ne_zero),
        zpow_add₀ (neg_ne_zero.2 Complex.I_ne_zero)]
    have hamp : (amplitude p (m, v) : ℂ) =
        8 / (Real.sqrt (∏ i, p i : ℕ) : ℂ) * ∏ i, (|Real.sin (π * v i / p i)| : ℝ) := by
      simp only [amplitude, Fin.prod_univ_three]
      push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      push_cast
      ring
    have hmul : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → Real.sign (x * y) = Real.sign x * Real.sign y :=
      fun x y hx hy => by
        rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
        · rw [Real.sign_of_neg hx, Real.sign_of_neg hy,
            Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy), neg_mul_neg, one_mul]
        · rw [Real.sign_of_neg hx, Real.sign_of_pos hy,
            Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy), mul_one]
        · rw [Real.sign_of_pos hx, Real.sign_of_neg hy,
            Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy), one_mul]
        · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy), one_mul]
    have hsgn : Real.sign (sq 0 * sq 1 * sq 2) = ∏ i, Real.sign (sq i) := by
      rw [Fin.prod_univ_three, hmul _ _ (mul_ne_zero (hne 0) (hne 1)) (hne 2),
        hmul _ _ (hne 0) (hne 1)]
    have hsD : (Real.sqrt (∏ i, p i : ℕ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero', Nat.cast_pos]
      exact prod_pos fun i _ => hp i
    have key : (∏ i, (-Complex.I) ^ (1 + 2 * (m : ℤ) +
        2 * ((v i : ℤ) * q i / (p i : ℤ) + ((v i : ℤ) - 1) / (p i : ℤ)))) *
          ((∏ i, |Real.sin (π * v i / p i)| : ℝ) : ℂ) =
        Complex.I * (-1) ^ m *
          (((∏ i, Real.sign (sq i)) * ∏ i, Real.sin (π * v i / p i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, ← prod_mul_distrib, prod_congr rfl fun i _ => hfib i,
        prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Complex.ofReal_mul,
        Complex.ofReal_prod, Complex.ofReal_prod, ← prod_mul_distrib]
      simp only [← Complex.ofReal_mul]
      rw [mul_pow, neg_pow Complex.I, ← pow_mul, pow_mul' (-1 : ℂ) m 3]
      simp [pow_succ]
    rw [summand, hflow, hamp, Real.fourierChar_apply, csValue, hsgn]
    set E : ℂ := Complex.exp (2 * π * Complex.I *
      ((-∑ i, (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i) : ℝ) : ℂ) * r) with hE
    rw [show Complex.exp (↑(2 * π * (-(∑ i, (q i : ℝ) * (v i : ℝ) ^ 2 / (4 * p i)) * r)) *
      Complex.I) = E by rw [hE]; congr 1; push_cast; ring]
    field_simp
    push_cast at key ⊢
    linear_combination (-8 * E * (-Complex.I) ^ (if 0 < eulerSum p q then (1 : ℤ) else 0)) * key
  · rw [if_neg hlt, if_neg hlt]
    simp

/-- **The leading sum by classes.** -/
theorem sum_boxTerm_eq (hco : ∀ i, IsCoprime (q i) (p i))
    (hnd : ∀ (m : ℕ) (v : Fin 3 → ℕ), (∀ i, 0 < v i ∧ v i < p i ∧ v i % 2 = m) →
      ∑ i, halfTrace p q v i ^ 2 ≠ 1 + 2 * ∏ i, halfTrace p q v i) (r : ℕ) :
    2 * Complex.I * (-Complex.I) ^ (if 0 < eulerSum p q then (1 : ℤ) else 0) *
        ∑ x ∈ Fintype.piFinset (fun i => range (p i)), ∑ m ∈ range (2 * ∏ i, p i),
          (-1) ^ m * boxTerm p q r (fun i => m + 2 * x i) =
      (∏ i, (p i : ℂ)) * (Real.sqrt (∏ i, p i : ℕ) : ℂ) *
        ∑ d ∈ classes p q, summand p q d r := by
  rw [sum_comm]
  simp only [← mul_sum, sum_box_eq hp]
  rw [sum_range_two_mul (fun n => ∑ l ∈ Fintype.piFinset
    (fun i => (range (2 * p i)).filter fun l => l % 2 = n), boxTerm p q r l)]
  rw [classes, sum_filter, sum_product, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have hset : Fintype.piFinset (fun i => (range (p i)).filter fun v => 0 < v ∧ v % 2 = m) =
      (Fintype.piFinset fun i => range (p i)).filter fun v => ∀ i, 0 < v i ∧ v i % 2 = m := by
    ext v
    simp only [Fintype.mem_piFinset, mem_filter]
    exact forall_and
  rw [sum_residues_eq hp, hset, sum_filter, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  simp only [Fintype.mem_piFinset, mem_range] at hv
  by_cases hpar : ∀ i, 0 < v i ∧ v i % 2 = m
  · have h := sign_mul_triangleSign_eq hp hco r m (fun i => ⟨(hpar i).1, hv i⟩)
      (hnd m v fun i => ⟨(hpar i).1, hv i, (hpar i).2⟩)
    rw [if_pos hpar, eight_terms hp r v fun i => (hv i).le]
    simp only [hpar, implies_true, true_and] at h ⊢
    push_cast at h ⊢
    linear_combination (∏ i, (p i : ℂ)) * h
  · simp [hpar]

end Gauge.SeifertLeadingTerm

end
