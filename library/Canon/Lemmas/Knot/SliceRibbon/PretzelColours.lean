/-
Bounds on the signature defect of the coloured three-leg pretzel graph.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colours of the pretzel graph

For the double branched cover of the pretzel knot `P(p, q, -r)` a character of order `d` is given
by the values `a`, `b` on the meridians of the first two exceptional fibres and `c = a + b` on the
third.  Its signature invariant differs by less than one from `2 N / d²`, where
`N = r g(c) - p g(a) - q g(b)` and `g(x) = (x % d) (d - x % d)`.  This file proves the consequences
of the bound `|N| < d²` that a slice knot gives.

## Main statements

* `PretzelColour.sub_eq_zero_of_dvd`: a vanishing colour at a prime forces two equal parameters.
* `PretzelColour.abs_excess_le_five`: otherwise `r - p - q` is at most five in absolute value.
* `PretzelColour.le_thirtyOne`: at an order `d ≥ 5` one of `p` and `q` is at most `31`.
-/

open Finset

namespace PretzelColour

/-- The product of the least residue of `x` modulo `d` and its complement in `d`. -/
def residueProd (d : ℕ) (x : ℤ) : ℤ := (x % d) * (d - x % d)

/-- The numerator of the signature defect of the colours `a`, `b`, `a + b` of order `d`. -/
def defect (p q r : ℤ) (d : ℕ) (a b j : ℤ) : ℤ :=
  r * residueProd d (j * (a + b)) - p * residueProd d (j * a) - q * residueProd d (j * b)

/-- The colours `a`, `b`, `a + b` of order `d` have the common value on the regular fibre, and all
their multiples prime to `d` satisfy the bounds of a slice knot. -/
structure IsBounded (p q r : ℤ) (d : ℕ) (a b : ℤ) : Prop where
  /-- The first two fibres give the same value. -/
  dvd_first : (d : ℤ) ∣ p * a - q * b
  /-- The first and third fibres give the same value. -/
  dvd_third : (d : ℤ) ∣ p * a - r * (a + b)
  /-- The bound on the defect. -/
  abs_lt : ∀ j : ℤ, IsCoprime j (d : ℤ) → |defect p q r d a b j| < (d : ℤ) ^ 2

/-- The product depends only on the residue. -/
theorem residueProd_congr {d : ℕ} {x y : ℤ} (h : (d : ℤ) ∣ x - y) :
    residueProd d x = residueProd d y := by
  unfold residueProd
  rw [show x % (d : ℤ) = y % (d : ℤ) from (Int.emod_eq_emod_iff_emod_sub_eq_zero).2
    (Int.emod_eq_zero_of_dvd h)]

/-- The product vanishes on multiples of the modulus. -/
theorem residueProd_of_dvd {d : ℕ} {x : ℤ} (h : (d : ℤ) ∣ x) : residueProd d x = 0 := by
  simp [residueProd, Int.emod_eq_zero_of_dvd h]

/-- The sum of `x (P - x)` over an initial segment, in closed form. -/
theorem six_mul_sum_range (n : ℕ) (P : ℤ) :
    6 * ∑ x ∈ range n, (x : ℤ) * (P - x) =
      3 * P * ((n : ℤ) * (n - 1)) - ((n : ℤ) - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

variable {P : ℕ} [hP : Fact P.Prime]

/-- Six times the sum of the products over all multiples of a non-zero residue. -/
theorem six_mul_sum_residueProd {a : ℤ} (ha : ¬ (P : ℤ) ∣ a) :
    6 * ∑ x : ZMod P, residueProd P ((x.val : ℤ) * a) =
      ((P : ℤ) - 1) * P * (P + 1) := by
  have ha0 : (a : ZMod P) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a P).1 h)
  have hval : ∀ y : ZMod P, residueProd P (y.val : ℤ) = (y.val : ℤ) * (P - y.val) := fun y => by
    unfold residueProd
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ZMod.val_lt y)]
  have h1 : ∑ x : ZMod P, residueProd P ((x.val : ℤ) * a) =
      ∑ y : ZMod P, (y.val : ℤ) * (P - y.val) := by
    rw [← Equiv.sum_comp (Equiv.mulRight₀ (a : ZMod P) ha0) fun y : ZMod P =>
      (y.val : ℤ) * (P - y.val)]
    refine sum_congr rfl fun x _ => ?_
    rw [← hval]
    refine residueProd_congr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ P).1 ?_)
    push_cast
    simp [Equiv.mulRight₀]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.out.ne_zero
  rw [h1]
  calc 6 * ∑ y : ZMod (n + 1), (y.val : ℤ) * ((n + 1 : ℕ) - y.val)
      = 6 * ∑ x ∈ range (n + 1), (x : ℤ) * ((n + 1 : ℕ) - x) :=
        congrArg (6 * ·) (Fin.sum_univ_eq_sum_range (fun x => (x : ℤ) * ((n + 1 : ℕ) - x)) _)
    _ = _ := by rw [six_mul_sum_range]; push_cast; ring

/-- A bound below `P²` at every non-zero multiple bounds six times the sum. -/
theorem six_mul_abs_sum_le {F : ZMod P → ℤ} (h0 : F 0 = 0)
    (h : ∀ x ≠ 0, |F x| < (P : ℤ) ^ 2) :
    6 * |∑ x, F x| ≤ 6 * (((P : ℤ) - 1) * ((P : ℤ) ^ 2 - 1)) := by
  have h1 : (1 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP.out.one_le
  have hc : ((univ.erase (0 : ZMod P)).card : ℤ) = (P : ℤ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub hP.out.one_le]
    simp
  rw [← sum_erase (univ : Finset (ZMod P)) h0]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  calc ∑ x ∈ univ.erase 0, |F x| ≤ ∑ _x ∈ univ.erase (0 : ZMod P), ((P : ℤ) ^ 2 - 1) :=
        sum_le_sum fun x hx => by have := h x (mem_erase.1 hx).1; omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc]

variable {p q r a b : ℤ}

/-- The representative of a non-zero residue at a prime is prime to it. -/
theorem isCoprime_val {x : ZMod P} (hx : x ≠ 0) : IsCoprime (x.val : ℤ) (P : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_natCast]
  refine (hP.out.coprime_iff_not_dvd.2 fun h => hx ?_).symm
  have : x.val = 0 := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x)
  exact (ZMod.val_eq_zero x).1 this

/-- The averaged bound: `|e| < 6` for the coefficient `e` of the sum of the defects. -/
theorem abs_lt_six (hb : IsBounded p q r P a b) {e : ℤ}
    (he : 6 * ∑ x : ZMod P, defect p q r P a b x.val = e * (((P : ℤ) - 1) * P * (P + 1))) :
    |e| < 6 := by
  have h0 : defect p q r P a b ((0 : ZMod P).val : ℤ) = 0 := by simp [defect, residueProd]
  have h := six_mul_abs_sum_le (F := fun x : ZMod P => defect p q r P a b x.val) h0
    fun x hx => hb.abs_lt _ (isCoprime_val hx)
  have h2 : (2 : ℤ) ≤ P := by exact_mod_cast hP.out.two_le
  have hpos : (0 : ℤ) < ((P : ℤ) - 1) * P * (P + 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have habs : |6 * ∑ x : ZMod P, defect p q r P a b x.val| ≤
      6 * (((P : ℤ) - 1) * ((P : ℤ) ^ 2 - 1)) := by
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 6)]
  rw [he, abs_mul, abs_of_pos hpos] at habs
  by_contra hc
  have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hpos.le
  nlinarith

/-- The sum of the defects over all multiples when no colour vanishes. -/
theorem sum_defect (ha : ¬ (P : ℤ) ∣ a) (hb : ¬ (P : ℤ) ∣ b) (hc : ¬ (P : ℤ) ∣ a + b) :
    6 * ∑ x : ZMod P, defect p q r P a b x.val = (r - p - q) * (((P : ℤ) - 1) * P * (P + 1)) := by
  simp only [defect, sum_sub_distrib, ← mul_sum]
  linear_combination r * six_mul_sum_residueProd (P := P) hc -
    p * six_mul_sum_residueProd (P := P) ha - q * six_mul_sum_residueProd (P := P) hb

/-- The sum of the defects over all multiples when the first colour vanishes. -/
theorem sum_defect_left (ha : (P : ℤ) ∣ a) (hb : ¬ (P : ℤ) ∣ b) :
    6 * ∑ x : ZMod P, defect p q r P a b x.val = (r - q) * (((P : ℤ) - 1) * P * (P + 1)) := by
  have hc : ¬ (P : ℤ) ∣ a + b := fun h => hb (by simpa using dvd_sub h ha)
  have hz : ∀ x : ZMod P, residueProd P ((x.val : ℤ) * a) = 0 :=
    fun x => residueProd_of_dvd (ha.mul_left _)
  simp only [defect, hz, mul_zero, sub_zero, sum_sub_distrib, ← mul_sum]
  linear_combination r * six_mul_sum_residueProd (P := P) hc -
    q * six_mul_sum_residueProd (P := P) hb

/-- The defect is symmetric in the first two fibres. -/
theorem defect_swap (d : ℕ) (j : ℤ) : defect q p r d b a j = defect p q r d a b j := by
  unfold defect
  rw [add_comm b a]
  ring

/-- The roles of the first two fibres may be exchanged. -/
theorem IsBounded.swap {d : ℕ} (hb : IsBounded p q r d a b) : IsBounded q p r d b a where
  dvd_first := (dvd_neg.2 hb.dvd_first).trans (dvd_of_eq (by ring))
  dvd_third := (dvd_sub hb.dvd_third hb.dvd_first).trans (dvd_of_eq (by ring))
  abs_lt j hj := by rw [defect_swap]; exact hb.abs_lt j hj

/-- An even multiple of a prime `P ≥ 3` of absolute value below six is zero. -/
theorem eq_zero_of_abs_lt_six {e : ℤ} (h3 : 3 ≤ P) (hdvd : (P : ℤ) ∣ e) (h2 : Even e)
    (he : |e| < 6) : e = 0 := by
  have hodd : ¬ 2 ∣ P := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hP.out).1 h
    omega
  have hcop : IsCoprime (P : ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (Nat.prime_two.coprime_iff_not_dvd.2 hodd).symm
  obtain ⟨k, hk⟩ := hcop.mul_dvd hdvd (even_iff_two_dvd.1 h2)
  subst hk
  rw [abs_lt] at he
  have hP3 : (3 : ℤ) ≤ P := by exact_mod_cast h3
  rcases lt_trichotomy k 0 with hk | hk | hk <;> [skip; simp [hk]; skip] <;> nlinarith

/-- If the first colour vanishes at a prime then the second parameter equals the third. -/
theorem sub_eq_zero_of_dvd (h3 : 3 ≤ P) (hq : Odd q) (hr : Odd r) (hb : IsBounded p q r P a b)
    (ha : (P : ℤ) ∣ a) (hb0 : ¬ (P : ℤ) ∣ b) : r - q = 0 := by
  have hP' : Prime (P : ℤ) := Nat.prime_iff_prime_int.1 hP.out
  have hqd : (P : ℤ) ∣ q * b :=
    (dvd_sub (ha.mul_left p) hb.dvd_first).trans (dvd_of_eq (by ring))
  have hrd : (P : ℤ) ∣ r * b :=
    (dvd_sub (ha.mul_left (p - r)) hb.dvd_third).trans (dvd_of_eq (by ring))
  exact eq_zero_of_abs_lt_six h3
    (dvd_sub ((hP'.dvd_or_dvd hrd).resolve_right hb0) ((hP'.dvd_or_dvd hqd).resolve_right hb0))
    (hr.sub_odd hq) (abs_lt_six hb (sum_defect_left ha hb0))

/-- The third colour does not vanish at a prime when `p` and `q` are positive and odd. -/
theorem not_dvd_third (h3 : 3 ≤ P) (hp : 0 < p) (hq : 0 < q) (hpo : Odd p) (hqo : Odd q)
    (hb : IsBounded p q r P a b) (hne : ¬ ((P : ℤ) ∣ a ∧ (P : ℤ) ∣ b)) : ¬ (P : ℤ) ∣ a + b := by
  intro hc
  have hP' : Prime (P : ℤ) := Nat.prime_iff_prime_int.1 hP.out
  have ha : ¬ (P : ℤ) ∣ a := fun h => hne ⟨h, by simpa using dvd_sub hc h⟩
  have hb0 : ¬ (P : ℤ) ∣ b := fun h => ha (by simpa using dvd_sub hc h)
  have hsum : 6 * ∑ x : ZMod P, defect p q r P a b x.val =
      (-(p + q)) * (((P : ℤ) - 1) * P * (P + 1)) := by
    have hz : ∀ x : ZMod P, residueProd P ((x.val : ℤ) * (a + b)) = 0 :=
      fun x => residueProd_of_dvd (hc.mul_left _)
    simp only [defect, hz, mul_zero, zero_sub, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
    linear_combination -p * six_mul_sum_residueProd (P := P) ha -
      q * six_mul_sum_residueProd (P := P) hb0
  have hpd : (P : ℤ) ∣ p * a :=
    (dvd_add hb.dvd_third (hc.mul_left r)).trans (dvd_of_eq (by ring))
  have hqd : (P : ℤ) ∣ q * b := (dvd_sub hpd hb.dvd_first).trans (dvd_of_eq (by ring))
  have := eq_zero_of_abs_lt_six h3
    (dvd_neg.2 (dvd_add ((hP'.dvd_or_dvd hpd).resolve_right ha)
      ((hP'.dvd_or_dvd hqd).resolve_right hb0)))
    (hpo.add_odd hqo).neg (abs_lt_six hb hsum)
  omega

/-- When no colour vanishes the excess `r - p - q` is at most five in absolute value. -/
theorem abs_excess_le_five (hb : IsBounded p q r P a b) (ha : ¬ (P : ℤ) ∣ a)
    (hb0 : ¬ (P : ℤ) ∣ b) (hc : ¬ (P : ℤ) ∣ a + b) : |r - p - q| ≤ 5 := by
  have := abs_lt_six hb (sum_defect ha hb0 hc)
  omega

omit hP in
/-- With colours that are units of order `d ≥ 5` and excess at most five, one of `p` and `q` is at
most `31`. -/
theorem le_thirtyOne {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d)
    (hexc : |r - p - q| ≤ 5) (hb : IsBounded p q r d a b) (hca : IsCoprime a (d : ℤ))
    (hcb : IsCoprime b (d : ℤ)) (hcc : IsCoprime (a + b) (d : ℤ)) : p ≤ 31 ∨ q ≤ 31 := by
  obtain ⟨x, hx⟩ := hodd
  have hdx : (d : ℤ) = 2 * x + 1 := by exact_mod_cast hx
  obtain ⟨u, v, huv⟩ := hcc
  -- a multiple sending the third colour to the middle residue `x`
  have hxd : IsCoprime (x : ℤ) (d : ℤ) := ⟨-2, 1, by rw [hdx]; ring⟩
  have hud : IsCoprime u (d : ℤ) := ⟨a + b, v, by linear_combination huv⟩
  have hjd : IsCoprime ((x : ℤ) * u) (d : ℤ) := hxd.mul_left hud
  have hjc : (d : ℤ) ∣ (x : ℤ) * u * (a + b) - x :=
    ⟨-(x : ℤ) * v, by linear_combination (x : ℤ) * huv⟩
  set j := (x : ℤ) * u
  have hd0 : (d : ℤ) ≠ 0 := by omega
  set A := j * a % (d : ℤ) with hA
  set B := j * b % (d : ℤ) with hB
  have hA0 : 0 < A := lt_of_le_of_ne (Int.emod_nonneg _ hd0) fun h => by
    have : (d : ℤ) ∣ j * a := Int.dvd_of_emod_eq_zero h.symm
    have := Int.isUnit_iff_natAbs_eq.1 ((hjd.mul_left hca).isUnit_of_dvd' this dvd_rfl)
    simp at this
    omega
  have hB0 : 0 < B := lt_of_le_of_ne (Int.emod_nonneg _ hd0) fun h => by
    have : (d : ℤ) ∣ j * b := Int.dvd_of_emod_eq_zero h.symm
    have := Int.isUnit_iff_natAbs_eq.1 ((hjd.mul_left hcb).isUnit_of_dvd' this dvd_rfl)
    simp at this
    omega
  have hA1 : A < d := Int.emod_lt_of_pos _ (by omega)
  have hB1 : B < d := Int.emod_lt_of_pos _ (by omega)
  have hAB : A + B = x ∨ A + B = x + d := by
    obtain ⟨k, hk⟩ : (d : ℤ) ∣ A + B - x := by
      rw [hA, hB, Int.emod_def, Int.emod_def]
      exact (dvd_sub hjc (dvd_mul_right (d : ℤ) (j * a / d + j * b / d))).trans
        (dvd_of_eq (by ring))
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · subst h; left; linarith
    · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with h' | h'
      · subst h'; right; linarith
      · nlinarith
  have hC : residueProd d (j * (a + b)) = (x : ℤ) * (d - x) := by
    rw [residueProd_congr hjc, residueProd, Int.emod_eq_of_lt (by omega) (by omega)]
  have hN : defect p q r d a b j =
      r * ((x : ℤ) * (d - x)) - p * (A * (d - A)) - q * (B * (d - B)) := by
    rw [defect, hC, residueProd, residueProd]
  have hlt := (abs_lt.1 (hb.abs_lt j hjd)).2
  rw [hN] at hlt
  rw [abs_le] at hexc
  set U := 2 * A - (d : ℤ) with hU
  set V := 2 * B - (d : ℤ) with hV
  have hkey : p * (U ^ 2 - 1) + q * (V ^ 2 - 1) < 9 * (d : ℤ) ^ 2 := by
    have h4 : 4 * (r * ((x : ℤ) * (d - x)) - p * (A * (d - A)) - q * (B * (d - B))) =
        (r - p - q) * ((d : ℤ) ^ 2 - 1) + p * (U ^ 2 - 1) + q * (V ^ 2 - 1) := by
      rw [hU, hV, hdx]; ring
    have := mul_le_mul_of_nonneg_right hexc.1 (show (0 : ℤ) ≤ (d : ℤ) ^ 2 - 1 by nlinarith)
    linarith
  have hsum : (d : ℤ) - 1 ≤ |U| + |V| := by
    have := le_abs_self U
    have := neg_le_abs U
    have := le_abs_self V
    have := neg_le_abs V
    rcases hAB with h' | h' <;> omega
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have hd5 : (5 : ℤ) ≤ d := by exact_mod_cast hd
  have hU1 : 1 ≤ |U| := Int.one_le_abs (by omega)
  have hV1 : 1 ≤ |V| := Int.one_le_abs (by omega)
  have hU2 : (0 : ℤ) ≤ U ^ 2 - 1 := by nlinarith [sq_abs U]
  have hV2 : (0 : ℤ) ≤ V ^ 2 - 1 := by nlinarith [sq_abs V]
  have h32 : 32 * ((U ^ 2 - 1) + (V ^ 2 - 1)) ≤ p * (U ^ 2 - 1) + q * (V ^ 2 - 1) := by
    have := mul_le_mul_of_nonneg_right (show (32 : ℤ) ≤ p by omega) hU2
    have := mul_le_mul_of_nonneg_right (show (32 : ℤ) ≤ q by omega) hV2
    linarith
  rcases eq_or_lt_of_le hd5 with h5 | h5
  · have h3 : 3 ≤ |U| ∨ 3 ≤ |V| := by
      rcases abs_choice U with hu | hu <;> rcases abs_choice V with hv | hv <;>
        rw [hu, hv] at hsum ⊢ <;> omega
    have h8 : 8 ≤ (U ^ 2 - 1) + (V ^ 2 - 1) := by
      rcases h3 with h3 | h3 <;>
        have := mul_le_mul h3 h3 (by norm_num) (abs_nonneg _) <;>
        simp only [abs_mul_abs_self] at this <;> linarith
    have : (d : ℤ) ^ 2 = 25 := by rw [← h5]; norm_num
    linarith
  · have h7 : (7 : ℤ) ≤ d := by omega
    -- `U² + V² ≥ (d - 1)² / 2`
    have hsq : ((d : ℤ) - 1) ^ 2 ≤ 2 * (U ^ 2 + V ^ 2) := by
      have := mul_le_mul hsum hsum (by omega) (by positivity)
      nlinarith [sq_abs U, sq_abs V, sq_nonneg (|U| - |V|)]
    have := mul_le_mul_of_nonneg_right h7 (show (0 : ℤ) ≤ (d : ℤ) by omega)
    linarith

end PretzelColour
