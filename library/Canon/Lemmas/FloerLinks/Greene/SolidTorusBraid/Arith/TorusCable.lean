/-
Parameters of one bridge braids for types I and II of the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.Basic
import Canon.Lemmas.Greene.BergeList

/-!
# Braids of types I and II

For type I the braid has one period and is a torus knot.  For type II, with winding `2 h` and a
slope `a / n` with `a h = 1 + n b` and `h < n < 2 h`, the segment passes outside the tunnel only at
its middle crossing, and the slope of the surface is `4 b h + 1`.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.isBraidData_cable`: the braid of type II.
* `FloerLinks.Greene.SolidTorusBraid.exists_isBraidData_of_isBergeI`,
  `exists_isBraidData_of_isBergeII`: every pair of type I or II is the winding and, up to sign, the
  slope of a braid.
-/

namespace FloerLinks.Greene.SolidTorusBraid

open FreeGroup
open _root_.Greene (IsBergeI IsBergeII)

/-- Every pair of type I is the winding and, up to sign, the slope of a torus knot. -/
theorem exists_isBraidData_of_isBergeI {p k : ℤ} (h : IsBergeI p k) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  obtain ⟨i, -, hk, hco, hp⟩ := h
  lift k to ℕ using hk.le
  rcases hp with rfl | rfl
  · obtain ⟨hd, hs⟩ := isBraidData_self (a := -i) (show 0 < k by omega) hco.neg_left
    exact ⟨k, -i, k, rfl, hd, Or.inr (by rw [hs]; ring)⟩
  · obtain ⟨hd, hs⟩ := isBraidData_self (show 0 < k by omega) hco
    exact ⟨k, i, k, rfl, hd, Or.inl hs⟩

variable {h n : ℕ} {a b : ℤ}

/-- The passes of a braid of type II. -/
theorem letters_cable (h0 : 0 < h) (hn : h < n) (hna : a * h = 1 + n * b) :
    residue a n (2 * h) = 2 ∧
      (∀ j < h, letters (2 * h) a n j = of 0 ^ j) ∧
      letters (2 * h) a n (2 * h - 1) = of 0 ^ (h - 1) * of 1 * of 0 ^ (h - 1) := by
  have hw : residue a n (2 * h) = 2 := residue_eq two_pos (by omega)
    ⟨2 * b, by push_cast; linear_combination 2 * hna⟩
  have hmid : letter (2 * h) a n h = of 1 := by
    rw [letter, hw, residue_eq one_pos (by omega)
      ⟨b, by push_cast; linear_combination hna⟩, if_pos one_lt_two]
  have hinner : ∀ i, 0 < i → i < 2 * h → i ≠ h → letter (2 * h) a n i = of 0 := fun i i0 i1 i2 => by
    rw [letter, hw, if_neg]
    intro hlt
    obtain ⟨hpos, -⟩ := residue_mem (show 0 < n by omega) a i
    obtain ⟨q, hq⟩ := dvd_sub_residue (show 0 < n by omega) a i
    rw [show residue a n i = 1 by omega] at hq
    push_cast at hq
    have hdvd : (n : ℤ) ∣ i - h := ⟨h * q - i * b, by linear_combination (h : ℤ) * hq - i * hna⟩
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  have hfront : ∀ j < h, letters (2 * h) a n j = of 0 ^ j := by
    intro j hj
    induction j with
    | zero => simp [letters]
    | succ j ih =>
      rw [letters_succ', ih (by omega), hinner (j + 1) j.succ_pos (by omega) (by omega), pow_succ]
  refine ⟨hw, hfront, ?_⟩
  have hback : ∀ l < h,
      letters (2 * h) a n (h + l) = of 0 ^ (h - 1) * of 1 * of 0 ^ l := by
    intro l hl
    induction l with
    | zero =>
      have e := letters_succ' (2 * h) a n (h - 1)
      rw [Nat.sub_add_cancel (show 1 ≤ h by omega), hfront (h - 1) (by omega), hmid] at e
      simpa using e
    | succ l ih =>
      rw [← Nat.add_assoc, letters_succ', ih (by omega),
        hinner (h + l + 1) (by omega) (by omega) (by omega), pow_succ, mul_assoc]
  rw [show 2 * h - 1 = h + (h - 1) by omega]
  exact hback (h - 1) (by omega)

/-- **Type II**: the braid of winding `2 h` with one outer pass in the middle. -/
theorem isBraidData_cable (hn : h < n) (hn' : n < 2 * h) (hna : a * h = 1 + n * b) :
    IsBraidData (2 * h) a n ∧ surfaceSlope (2 * h) a n = 4 * b * h + 1 := by
  have h0 : 0 < h := by omega
  obtain ⟨hw, hfront, hall⟩ := letters_cable h0 hn hna
  have hW : knotWord (2 * h) a n = of 0 ^ h * of 1 * of 0 ^ (h - 1) := by
    rw [knotWord, hall, ← mul_assoc, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (show 1 ≤ h by omega)]
  refine ⟨⟨by omega, by omega, hn'.le, ⟨h, -b, by linear_combination hna⟩, ⟨of 0, ?_⟩, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord (2 * h) a n, of 0} : Set (FreeGroup (Fin 2)))
    have hx : of (0 : Fin 2) ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have h1 : of 0 ^ h * of 1 * of 0 ^ (h - 1) ∈ H := hW ▸ Subgroup.subset_closure (Or.inl rfl)
    exact eq_top_of_of_mem hx
      ((mul_mem_cancel_left (pow_mem hx h)).1 ((mul_mem_cancel_right (pow_mem hx _)).1 h1))
  · set H := Subgroup.closure (insert (knotWord (2 * h) a n) (loopWords (2 * h) a n))
    have h1 : of 0 ^ h * of 1 * of 0 ^ (h - 1) ∈ H := hW ▸ Subgroup.subset_closure (Or.inl rfl)
    have hahead : of 1 * of 0 ^ (h - 1) ∈ H := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
      ⟨h, by rw [loopAhead, show 2 * h - 1 - h = h - 1 by omega, hfront (h - 1) (by omega)],
        h0, by omega, by omega, ⟨b, by linear_combination hna⟩⟩)))
    have hbehind : of 0 ^ (2 * h + 1 - n) * (of 1)⁻¹ ∈ H := Subgroup.subset_closure (Or.inr
      (Or.inl ⟨by
        rw [loopBehind, hfront _ (by omega), ← pow_succ', ← pow_succ,
          show 2 * h - 1 - n + 1 + 1 = 2 * h + 1 - n by omega], hn'⟩))
    have hxh : of (0 : Fin 2) ^ (h : ℤ) ∈ H := by
      rw [mul_assoc] at h1
      exact_mod_cast (mul_mem_cancel_right hahead).1 h1
    have hxn : of (0 : Fin 2) ^ (3 * h - n : ℤ) ∈ H := by
      have := mul_mem hbehind hahead
      rw [mul_assoc, inv_mul_cancel_left, ← pow_add,
        show 2 * h + 1 - n + (h - 1) = 3 * h - n by omega, ← zpow_natCast,
        Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hx : of (0 : Fin 2) ∈ H := by
      have := mul_mem (zpow_mem hxh (a - 3 * b)) (zpow_mem hxn b)
      rwa [← zpow_mul, ← zpow_mul, ← zpow_add,
        show (h : ℤ) * (a - 3 * b) + (3 * h - n) * b = 1 by linear_combination hna,
        zpow_one] at this
    exact eq_top_of_of_mem hx ((mul_mem_cancel_right (pow_mem hx _)).1 hahead)
  · rw [surfaceSlope, longitudeTurns, hw, outerCrossings_eq, hall,
      show ((2 * h : ℕ) : ℤ) * a - (2 : ℕ) = (n : ℤ) * (2 * b) by
        push_cast; linear_combination 2 * hna,
      Int.mul_ediv_cancel_left _ (by omega)]
    simp [outerExponent]
    ring

/-- For `b` coprime to `c ≥ 2` some braid of winding `2 c` has slope `4 b c + 1`. -/
theorem exists_isBraidData_cable {c : ℕ} (hc : 2 ≤ c) {β : ℤ} (hβ : IsCoprime β (c : ℤ)) :
    ∃ (a : ℤ) (n : ℕ), IsBraidData (2 * c) a n ∧ surfaceSlope (2 * c) a n = 4 * β * c + 1 := by
  obtain ⟨u, v, huv⟩ := hβ
  set r := ((-u) % (c : ℤ)).toNat
  have hr : (r : ℤ) = (-u) % (c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrc : r < c := by
    have := Int.emod_lt_of_pos (-u) (show (0 : ℤ) < c by omega)
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have hd : (c : ℤ) ∣ 1 := by
      rw [← huv]
      refine dvd_add (Dvd.dvd.mul_right ?_ β) (dvd_mul_left _ v)
      exact (dvd_neg).1 (Int.dvd_of_emod_eq_zero (by omega))
    have := Int.le_of_dvd one_pos hd
    omega
  obtain ⟨q, hq⟩ : ∃ q, -u = r + (c : ℤ) * q :=
    ⟨-u / (c : ℤ), by rw [hr, Int.emod_def]; ring⟩
  exact ⟨v + β - q * β, c + r, isBraidData_cable (by omega) (by omega)
    (by push_cast; linear_combination huv + β * hq)⟩

/-- Every pair of type II is the winding and, up to sign, the slope of such a braid. -/
theorem exists_isBraidData_of_isBergeII {p k : ℤ} (h : IsBergeII p k) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  obtain ⟨i, -, hk, hgcd, hp⟩ := h
  obtain ⟨b, rfl⟩ : (2 : ℤ) ∣ i := by simpa [hgcd] using Int.gcd_dvd_left i k
  obtain ⟨c, rfl⟩ : (2 : ℤ) ∣ k := by simpa [hgcd] using Int.gcd_dvd_right (2 * b) k
  lift c to ℕ using by omega
  have hco : IsCoprime b (c : ℤ) := by
    rw [Int.gcd_mul_left] at hgcd
    exact Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hgcd)
  rcases hp with rfl | rfl
  · obtain ⟨a, n, hd, hs⟩ := exists_isBraidData_cable (show 2 ≤ c by omega) hco
    exact ⟨2 * c, a, n, by push_cast; rfl, hd, Or.inl (by rw [hs]; ring)⟩
  · obtain ⟨a, n, hd, hs⟩ := exists_isBraidData_cable (show 2 ≤ c by omega) hco.neg_left
    exact ⟨2 * c, a, n, by push_cast; rfl, hd, Or.inr (by rw [hs]; ring)⟩

end FloerLinks.Greene.SolidTorusBraid
