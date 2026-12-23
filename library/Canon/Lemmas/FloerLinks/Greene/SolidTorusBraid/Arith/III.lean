/-
Parameters of one bridge braids for type III of the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.Basic
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.TorusCable
import Canon.Lemmas.Greene.BergeList
import Mathlib.Algebra.Group.Conj

/-!
# Braids of type III

For `k - 1 = d e` the segment of slope `2 / e` and for `k + 1 = d e` the one of slope
`(e - 2) / e`, each with winding `k` and `e` odd, pass outside the tunnel once in each period.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.isBraidData_three_sub`, `isBraidData_three_add`: the
  braids, with slopes `(2 k + 1) d` and `k ^ 2 - (2 k - 1) d`.
* `FloerLinks.Greene.SolidTorusBraid.exists_isBraidData_of_isBergeIII`: every pair of type III
  is the winding and, up to sign, the slope of a braid.
-/

namespace FloerLinks.Greene.SolidTorusBraid

open FreeGroup
open _root_.Greene (IsBergeIII)

/-- The passes of a segment which passes outside once in each period, at the residue `c`. -/
theorem letters_single {w n c : ℕ} {a b : ℤ} (hc : 0 < c) (hcn : c < n)
    (hac : a * c = 1 + n * b) (hw : residue a n w = 2) (j : ℕ) :
    (∀ l < c, letters w a n (j * n + l) =
        (of 0 ^ (c - 1) * of 1 * of 0 ^ (n - c)) ^ j * of 0 ^ l) ∧
      ∀ l, c + l ≤ n → letters w a n (j * n + (c + l)) =
        (of 0 ^ (c - 1) * of 1 * of 0 ^ (n - c)) ^ j * (of 0 ^ (c - 1) * of 1 * of 0 ^ l) := by
  have hn : 0 < n := by omega
  have hone : ∀ j : ℕ, letter w a n (j * n + c) = of 1 := fun j => by
    rw [letter, hw, residue_eq one_pos (by omega)
      ⟨j * a + b, by push_cast; linear_combination hac⟩, if_pos one_lt_two]
  have hzero : ∀ j t : ℕ, 0 < t → t ≤ n → t ≠ c → letter w a n (j * n + t) = of 0 := by
    intro j t t0 t1 t2
    rw [letter, hw, if_neg]
    intro hlt
    obtain ⟨hpos, -⟩ := residue_mem hn a (j * n + t)
    obtain ⟨q, hq⟩ := dvd_sub_residue hn a (j * n + t)
    rw [show residue a n (j * n + t) = 1 by omega] at hq
    push_cast at hq
    have hdvd : (n : ℤ) ∣ t - c := ⟨c * q - t * b - c * a * j, by
      linear_combination (c : ℤ) * hq - t * hac⟩
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  induction j with
  | zero =>
    have front : ∀ l < c, letters w a n l = of 0 ^ l := by
      intro l hl
      induction l with
      | zero => simp [letters]
      | succ l ih =>
        have := hzero 0 (l + 1) l.succ_pos (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.zero_add] at this
        rw [letters_succ', ih (by omega), this, pow_succ]
    refine ⟨by simpa using front, fun l hl => ?_⟩
    induction l with
    | zero =>
      have e := letters_succ' w a n (c - 1)
      rw [Nat.sub_add_cancel (show 1 ≤ c by omega), front (c - 1) (by omega)] at e
      simpa [e] using hone 0
    | succ l ih =>
      have h1 := hzero 0 (c + l + 1) (by omega) (by omega) (by omega)
      have h2 := ih (by omega)
      simp only [Nat.zero_mul, Nat.zero_add, pow_zero, one_mul] at h1 h2 ⊢
      rw [← Nat.add_assoc, letters_succ', h2, h1, pow_succ]
      simp only [mul_assoc]
  | succ j ih =>
    have front : ∀ l < c, letters w a n ((j + 1) * n + l) =
        (of 0 ^ (c - 1) * of 1 * of 0 ^ (n - c)) ^ (j + 1) * of 0 ^ l := by
      intro l hl
      induction l with
      | zero =>
        rw [show (j + 1) * n + 0 = j * n + (c + (n - c)) by rw [Nat.succ_mul]; omega,
          ih.2 _ (by omega), pow_succ]
        simp only [pow_zero, mul_one, mul_assoc]
      | succ l ih' =>
        rw [← Nat.add_assoc, letters_succ', ih' (by omega), Nat.add_assoc,
          hzero (j + 1) (l + 1) l.succ_pos (by omega) (by omega), pow_succ (of (0 : Fin 2)) l,
          mul_assoc]
    refine ⟨front, fun l hl => ?_⟩
    induction l with
    | zero =>
      rw [show (j + 1) * n + (c + 0) = (j + 1) * n + (c - 1) + 1 by omega, letters_succ',
        front (c - 1) (by omega), show (j + 1) * n + (c - 1) + 1 = (j + 1) * n + c by omega, hone]
      simp only [pow_zero, mul_one, mul_assoc]
    | succ l ih' =>
      rw [show (j + 1) * n + (c + (l + 1)) = (j + 1) * n + (c + l) + 1 by omega, letters_succ',
        ih' (by omega), show (j + 1) * n + (c + l) + 1 = (j + 1) * n + (c + l + 1) by omega,
        hzero (j + 1) (c + l + 1) (by omega) (by omega) (by omega), pow_succ (of (0 : Fin 2)) l]
      simp only [mul_assoc]

variable {d e m w : ℕ}

/-- **Type III, `k - 1 = d e`**: the braid and its slope. -/
theorem isBraidData_three_sub (he : e = 2 * m + 3) (hw : w = (d + 1) * e + 1) :
    IsBraidData w 2 e ∧ surfaceSlope w 2 e = (2 * w + 1) * (d + 1) := by
  have heq : (e : ℤ) = 2 * m + 3 := by exact_mod_cast he
  have hweq : (w : ℤ) = (d + 1) * e + 1 := by exact_mod_cast hw
  have hle : e ≤ (d + 1) * e := Nat.le_mul_of_pos_left e d.succ_pos
  have hres : residue 2 e w = 2 := residue_eq two_pos (by omega)
    ⟨2 * (d + 1), by push_cast; linear_combination 2 * hweq⟩
  have hac : (2 : ℤ) * (m + 2 : ℕ) = 1 + e * 1 := by push_cast; linear_combination -heq
  have key := fun j => letters_single (show 0 < m + 2 by omega) (show m + 2 < e by omega) hac hres j
  simp only [show m + 2 - 1 = m + 1 by omega, show e - (m + 2) = m + 1 by omega] at key
  set P : FreeGroup (Fin 2) := of 0 ^ (m + 1) * of 1 * of 0 ^ (m + 1) with hP
  have hpow : ∀ j, letters w 2 e (j * e) = P ^ j := fun j => by
    simpa using (key j).1 0 (by omega)
  have hW : knotWord w 2 e = of 0 * P ^ (d + 1) := by
    rw [knotWord, hw, Nat.add_sub_cancel, ← hw, hpow]
  refine ⟨⟨by omega, by omega, by omega, ⟨m + 2, -1, by linear_combination -heq⟩,
    ⟨of 0 * P * (of 0)⁻¹, ?_⟩, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord w 2 e, of 0 * P * (of 0)⁻¹} : Set (FreeGroup (Fin 2)))
    have h1 : of 0 * P ^ (d + 1) ∈ H := hW ▸ Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * P * (of 0)⁻¹ ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have hx : of (0 : Fin 2) ∈ H := by
      have := mul_mem (inv_mem (pow_mem h2 (d + 1))) h1
      rw [conj_pow] at this
      convert this using 1
      group
    refine eq_top_of_of_mem hx ?_
    have h3 : P ∈ H := (mul_mem_cancel_left hx).1 ((mul_mem_cancel_right (inv_mem hx)).1 h2)
    exact (mul_mem_cancel_left (pow_mem hx (m + 1))).1
      ((mul_mem_cancel_right (pow_mem hx (m + 1))).1 h3)
  · set H := Subgroup.closure (insert (knotWord w 2 e) (loopWords w 2 e))
    have h1 : of 0 * P ^ (d + 1) ∈ H := hW ▸ Subgroup.subset_closure (Or.inl rfl)
    have hA : of 1 * of 0 ^ (m + 1) ∈ H := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
      ⟨d * e + (m + 2), by
        rw [loopAhead, show w - 1 - (d * e + (m + 2)) = 0 * e + (m + 1) by
          rw [hw, Nat.succ_mul, Nat.zero_mul]; omega, (key 0).1 (m + 1) (by omega), pow_zero,
          one_mul],
        by omega, by rw [hw, Nat.succ_mul]; omega, by rw [hw, Nat.succ_mul]; omega,
        ⟨2 * d + 1, by push_cast; linear_combination -heq⟩⟩)))
    have hB : of 0 * P ^ d * of 0 * (of 1)⁻¹ ∈ H := Subgroup.subset_closure (Or.inr (Or.inl
      ⟨by rw [loopBehind, show w - 1 - e = d * e by rw [hw, Nat.succ_mul]; omega, hpow],
        by omega⟩))
    have hC : of 0 * P ^ d * of 0 ^ (m + 1) ∈ H := by
      refine (mul_mem_cancel_right hA).1 ?_
      convert h1 using 1
      rw [pow_succ P d, hP]
      simp only [mul_assoc]
    have hx : of (0 : Fin 2) ∈ H := by
      have := mul_mem (inv_mem hC) (mul_mem hB hA)
      convert this using 1
      group
    exact eq_top_of_of_mem hx ((mul_mem_cancel_right (pow_mem hx (m + 1))).1 hA)
  · rw [surfaceSlope, longitudeTurns, hres, outerCrossings_eq,
      show w - 1 = (d + 1) * e by omega, hpow, hP,
      show ((w : ℤ) * 2 - (2 : ℕ)) = (e : ℤ) * (2 * (d + 1)) by
        push_cast; linear_combination 2 * hweq,
      Int.mul_ediv_cancel_left _ (by omega)]
    simp [outerExponent]
    ring

/-- **Type III, `k + 1 = d e`** with `d ≥ 2`: the braid and its slope. -/
theorem isBraidData_three_add (he : e = 2 * m + 3) (hw : w + 1 = (d + 2) * e) :
    IsBraidData w (2 * m + 1) e ∧
      surfaceSlope w (2 * m + 1) e = (w : ℤ) ^ 2 - (2 * w - 1) * (d + 2) := by
  have heq : (e : ℤ) = 2 * m + 3 := by exact_mod_cast he
  have hweq : (w : ℤ) + 1 = (d + 2) * e := by exact_mod_cast hw
  have hle : (d + 2) * e = d * e + e + e := by ring
  have hres : residue (2 * m + 1) e w = 2 := residue_eq two_pos (by omega)
    ⟨(w : ℤ) - 2 * (d + 2), by push_cast; linear_combination (-2) * hweq - (w : ℤ) * heq⟩
  have hac : (2 * m + 1 : ℤ) * (m + 1 : ℕ) = 1 + e * m := by
    push_cast; linear_combination -(m : ℤ) * heq
  have key := fun j => letters_single (show 0 < m + 1 by omega) (show m + 1 < e by omega) hac hres j
  simp only [show m + 1 - 1 = m by omega, show e - (m + 1) = m + 2 by omega] at key
  set P : FreeGroup (Fin 2) := of 0 ^ m * of 1 * of 0 ^ (m + 2) with hP
  have hWl : letters w (2 * m + 1) e (w - 1) = P ^ (d + 1) * (of 0 ^ m * of 1 * of 0 ^ m) := by
    rw [show w - 1 = (d + 1) * e + (m + 1 + m) by rw [Nat.succ_mul]; omega]
    exact (key (d + 1)).2 m (by omega)
  refine ⟨⟨by omega, by omega, by omega,
    ⟨m + 1, -m, by linear_combination -(m : ℤ) * heq⟩,
    ⟨of 0 * P * (of 0)⁻¹, ?_⟩, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord w (2 * m + 1) e, of 0 * P * (of 0)⁻¹} :
      Set (FreeGroup (Fin 2)))
    have h1 : of 0 * (P ^ (d + 1) * (of 0 ^ m * of 1 * of 0 ^ m)) ∈ H :=
      hWl ▸ Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * P * (of 0)⁻¹ ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have hx : of (0 : Fin 2) ∈ H := by
      have := mul_mem (inv_mem h1) (pow_mem h2 (d + 2))
      rw [conj_pow] at this
      convert this using 1
      rw [pow_succ P (d + 1), hP, pow_add]
      group
    refine eq_top_of_of_mem hx ?_
    have h3 : P ∈ H := (mul_mem_cancel_left hx).1 ((mul_mem_cancel_right (inv_mem hx)).1 h2)
    exact (mul_mem_cancel_left (pow_mem hx m)).1
      ((mul_mem_cancel_right (pow_mem hx (m + 2))).1 h3)
  · set H := Subgroup.closure (insert (knotWord w (2 * m + 1) e) (loopWords w (2 * m + 1) e))
    have h1 : of 0 * (P ^ (d + 1) * (of 0 ^ m * of 1 * of 0 ^ m)) ∈ H :=
      hWl ▸ Subgroup.subset_closure (Or.inl rfl)
    have hA : of 1 * of 0 ^ m ∈ H := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
      ⟨(d + 1) * e + (m + 1), by
        rw [loopAhead, show w - 1 - ((d + 1) * e + (m + 1)) = 0 * e + m by
          rw [Nat.succ_mul, Nat.zero_mul]; omega, (key 0).1 m (by omega), pow_zero, one_mul],
        by omega, by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega,
        ⟨(d + 1) * (2 * m + 1) + m, by push_cast; linear_combination -(m : ℤ) * heq⟩⟩)))
    have hB : of 0 * (P ^ d * (of 0 ^ m * of 1 * of 0 ^ m)) * of 0 * (of 1)⁻¹ ∈ H :=
      Subgroup.subset_closure (Or.inr (Or.inl
        ⟨by rw [loopBehind, show w - 1 - e = d * e + (m + 1 + m) by omega,
          (key d).2 m (by omega)], by omega⟩))
    have hC : of 0 * P ^ (d + 1) * of 0 ^ m ∈ H := by
      refine (mul_mem_cancel_right hA).1 ?_
      convert h1 using 1
      simp only [mul_assoc]
    have hx : of (0 : Fin 2) ∈ H := by
      have := mul_mem (inv_mem (mul_mem hB hA)) hC
      convert this using 1
      rw [pow_succ P d, hP, pow_add]
      group
    exact eq_top_of_of_mem hx ((mul_mem_cancel_right (pow_mem hx m)).1 hA)
  · rw [surfaceSlope, longitudeTurns, hres, outerCrossings_eq, hWl, hP,
      show ((w : ℤ) * (2 * m + 1) - (2 : ℕ)) = (e : ℤ) * ((w : ℤ) - 2 * (d + 2)) by
        push_cast; linear_combination (-2) * hweq - (w : ℤ) * heq,
      Int.mul_ediv_cancel_left _ (by omega)]
    simp [outerExponent]
    ring

/-- A braid whose slope is `p` or `-p` modulo the square of the winding gives one of slope `p` or
`-p`. -/
theorem exists_of_dvd {k p : ℤ} {n : ℕ} {a : ℤ} (hk : (w : ℤ) = k) (h : IsBraidData w a n)
    (hp : k ^ 2 ∣ p - surfaceSlope w a n ∨ k ^ 2 ∣ p + surfaceSlope w a n) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  subst hk
  rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨w, a + t * n, n, rfl, h.add_mul t, .inl (by
      rw [surfaceSlope_add_mul h.period_pos]; linear_combination -ht)⟩
  · exact ⟨w, a + -t * n, n, rfl, h.add_mul (-t), .inr (by
      rw [surfaceSlope_add_mul h.period_pos]; linear_combination ht)⟩

/-- Every pair of type III is the winding and, up to sign, the slope of a braid. -/
theorem exists_isBraidData_of_isBergeIII {p k : ℤ} (h : IsBergeIII p k) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  obtain ⟨d, e, hk, hd, ⟨j, rfl⟩, hcase⟩ := h
  lift d to ℕ using hd.le
  lift k to ℕ using hk.le
  have hj : 0 ≤ j := by
    by_contra hlt
    rcases hcase with ⟨hde, -⟩ | ⟨hde, -⟩ <;> nlinarith
  lift j to ℕ using hj
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rcases hcase with ⟨hde, hp⟩ | ⟨hde, hp⟩ <;> push_cast at hde hp
  · -- `k + 1 = d e`
    rcases j with _ | m
    · -- `e = 1`: a torus knot
      obtain ⟨hb, hs⟩ := isBraidData_self (a := 1) (show 0 < k by omega) isCoprime_one_left
      refine exists_of_dvd rfl hb ?_
      have e1 : ((k : ℤ) ^ 2 * 2) + surfaceSlope k 1 k = (2 * k - 1) * (d + 1) := by
        rw [hs]; push_cast at hde; linear_combination (2 * (k : ℤ) - 1) * hde
      rw [← e1] at hp
      refine hp.imp (fun h => ?_) fun h => ?_
      · obtain ⟨t, ht⟩ := h
        exact ⟨t + 2, by linear_combination ht⟩
      · obtain ⟨t, ht⟩ := h
        exact ⟨t - 2, by linear_combination ht⟩
    · push_cast at hde
      rcases d with _ | d
      · -- `d = 1`: `k` is even and the knot a torus knot or a cable
        push_cast at hde hp
        obtain rfl : k = 2 * (m + 1) := by omega
        rcases m with _ | m
        · obtain ⟨hb, hs⟩ := isBraidData_self (k := 2) (a := -1) two_pos
            (isCoprime_one_left.neg_left)
          refine exists_of_dvd (by norm_num) hb ?_
          rw [hs]
          push_cast
          norm_num at hp ⊢
          exact hp.symm
        · obtain ⟨a, n, hb, hs⟩ := exists_isBraidData_cable (show 2 ≤ m + 2 by omega)
            (isCoprime_one_left.neg_left (y := ((m + 2 : ℕ) : ℤ)))
          refine exists_of_dvd rfl hb ?_
          rw [hs]
          push_cast at hp ⊢
          refine hp.symm.imp (fun h => ?_) fun h => ?_
          · convert h using 1; ring
          · convert h using 1; ring
      · obtain ⟨hb, hs⟩ := isBraidData_three_add (d := d) (m := m) (e := 2 * m + 3) (w := k) rfl
          (by push_cast at hde; zify; linear_combination hde)
        refine exists_of_dvd rfl hb ?_
        rw [hs]
        push_cast at hp
        refine hp.symm.imp (fun h => ?_) fun h => ?_
        · obtain ⟨t, ht⟩ := h
          exact ⟨t - 1, by linear_combination ht⟩
        · obtain ⟨t, ht⟩ := h
          exact ⟨t + 1, by linear_combination ht⟩
  · -- `k - 1 = d e`
    rcases j with _ | m
    · -- `e = 1`: a torus knot
      obtain ⟨hb, hs⟩ := isBraidData_self (a := -1) (show 0 < k by omega)
        isCoprime_one_left.neg_left
      refine exists_of_dvd rfl hb ?_
      have e1 : ((k : ℤ) ^ 2 * 2) + surfaceSlope k (-1) k = (2 * k + 1) * (d + 1) := by
        rw [hs]; push_cast at hde; linear_combination (2 * (k : ℤ) + 1) * hde
      rw [← e1] at hp
      refine hp.imp (fun h => ?_) fun h => ?_
      · obtain ⟨t, ht⟩ := h
        exact ⟨t + 2, by linear_combination ht⟩
      · obtain ⟨t, ht⟩ := h
        exact ⟨t - 2, by linear_combination ht⟩
    · obtain ⟨hb, hs⟩ := isBraidData_three_sub (d := d) (m := m) (e := 2 * m + 3) (w := k) rfl
        (by push_cast at hde; zify; linear_combination hde)
      refine exists_of_dvd rfl hb ?_
      rw [hs]
      exact hp

end FloerLinks.Greene.SolidTorusBraid
