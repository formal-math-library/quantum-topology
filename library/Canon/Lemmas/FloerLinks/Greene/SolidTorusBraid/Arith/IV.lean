/-
Parameters of one bridge braids for type IV of the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.Basic
import Canon.Lemmas.Greene.BergeList
import Mathlib.Algebra.Group.Conj

/-!
# Braids of type IV

For `2 k + 1 = d e` the segment of slope `2 / e` and for `2 k - 1 = d e` the one of slope
`(e - 2) / e`, each with winding `k`, pass inside the tunnel at two residues of each period, so
the word of the knot is a power of one period followed by a part of it.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.isBraidData_four_add`, `isBraidData_four_sub`: the words
  are primitive and generate with those of the loops.
* `FloerLinks.Greene.SolidTorusBraid.exists_isBraidData_of_isBergeIV`: every pair of type IV is
  the winding and, up to sign, the slope of a braid.
* `FloerLinks.Greene.SolidTorusBraid.surfaceSlope_four_add`, `surfaceSlope_four_sub`: the
  slopes are `d (k - 1)` and `k ^ 2 - d (k + 1)`.
-/

namespace FloerLinks.Greene.SolidTorusBraid

open FreeGroup

section Four

/-- In a period the residue of a multiple of a slope with residue `e - 1` at the winding is below
it at all but two places. -/
theorem letter_eq_of_residue {w : ℕ} {a : ℤ} {e i r : ℕ}
    (hw : residue a e w = e - 1) (hr : residue a e i = r) :
    letter w a e i = if r < e - 1 then of 1 else of 0 := by
  rw [letter, hw, hr]

variable {h m k e : ℕ}

/-- The passes of slope `2 / e`. -/
theorem letters_four_add (he : e = 2 * m + 3) (hk : k = h * e + (m + 1)) :
    (∀ j l : ℕ, l ≤ m → letters k 2 e (j * e + l) =
      (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) ^ j * of 1 ^ l) ∧ residue 2 e k = e - 1 := by
  have hres : ∀ (j t r q : ℕ), 0 < r → r ≤ e → 2 * t = r + q * e →
      residue 2 e (j * e + t) = r := fun j t r q h0 h1 h2 => by
    refine residue_eq h0 h1 ⟨2 * j + q, ?_⟩
    have h3 : (2 : ℤ) * t = r + q * e := by exact_mod_cast h2
    push_cast
    linear_combination h3
  have hw : residue 2 e k = e - 1 := hk ▸ hres h (m + 1) (e - 1) 0 (by omega) (by omega) (by omega)
  have one : ∀ j t : ℕ, 1 ≤ t → t < e → t ≠ m + 1 → letter k 2 e (j * e + t) = of 1 :=
    fun j t h1 h2 h3 => by
    rcases (show t ≤ m ∨ m + 2 ≤ t by omega) with h' | h'
    · rw [letter_eq_of_residue hw (hres j t (2 * t) 0 (by omega) (by omega) (by omega)),
        if_pos (by omega)]
    · rw [letter_eq_of_residue hw
        (hres j t (2 * t - e) 1 (by omega) (by omega) (by omega)), if_pos (by omega)]
  have zero₁ : ∀ j : ℕ, letter k 2 e (j * e + (m + 1)) = of 0 := fun j => by
    rw [letter_eq_of_residue hw (hres j (m + 1) (e - 1) 0 (by omega) (by omega)
      (by omega)), if_neg (by omega)]
  have zero₂ : ∀ j : ℕ, letter k 2 e (j * e + e) = of 0 := fun j => by
    rw [letter_eq_of_residue hw (hres j e e 1 (by omega) le_rfl (by omega)),
      if_neg (by omega)]
  refine ⟨fun j => ?_, hw⟩
  have outer : ∀ (j b l : ℕ), (∀ t, b < t → t ≤ b + l → t < e ∧ t ≠ m + 1) →
      letters k 2 e (j * e + (b + l)) = letters k 2 e (j * e + b) * of 1 ^ l := fun j b l hbl => by
    rw [← Nat.add_assoc]
    refine letters_add_outer _ l fun i h1 h2 => ?_
    obtain ⟨ha, hb⟩ := hbl (i - j * e) (by omega) (by omega)
    rw [show i = j * e + (i - j * e) by omega]
    exact one j _ (by omega) ha hb
  induction j with
  | zero =>
    intro l hl
    simpa [letters] using outer 0 0 l (fun t h1 h2 => by omega)
  | succ j ih =>
    intro l hl
    have e1 := outer (j + 1) 0 l (fun t h1 h2 => by omega)
    have e2 : letters k 2 e ((j + 1) * e) =
        (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) ^ (j + 1) := by
      have s1 : letters k 2 e (j * e + (m + 1)) =
          (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) ^ j * of 1 ^ m * of 0 := by
        rw [← Nat.add_assoc, letters_succ', ih m le_rfl, Nat.add_assoc, zero₁]
      have s2 := outer j (m + 1) (m + 1) (fun t h1 h2 => by omega)
      rw [Nat.succ_mul, show j * e + e = j * e + (m + 1 + (m + 1)) + 1 by omega, letters_succ', s2,
        s1, show j * e + (m + 1 + (m + 1)) + 1 = j * e + e by omega, zero₂,
        pow_succ (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) j]
      simp only [mul_assoc]
    simp only [Nat.zero_add, Nat.add_zero] at e1
    rw [e1, e2]

/-- **Type IV, `2 k + 1 = d e`** with `d = 2 h + 1 ≥ 3` and `e = 2 m + 3`: the braid. -/
theorem isBraidData_four_add (he : e = 2 * m + 3) (hk : k = h * e + (m + 1)) (hh : 0 < h) :
    IsBraidData k 2 e := by
  obtain ⟨hlet, hw⟩ := letters_four_add he hk
  have hle : e ≤ h * e := Nat.le_mul_of_pos_left e hh
  have hW : knotWord k 2 e =
      of 0 * ((of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) ^ h * of 1 ^ m) := by
    rw [knotWord, show k - 1 = h * e + m by omega, hlet h m le_rfl]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  refine ⟨by omega, by omega, by omega, ⟨-(m + 1 : ℤ), 1, by rw [he]; push_cast; ring⟩,
    ⟨of 0 * (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) * (of 0)⁻¹, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord k 2 e,
      of 0 * (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) * (of 0)⁻¹} : Set (FreeGroup (Fin 2)))
    have h1 : knotWord k 2 e ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) * (of 0)⁻¹ ∈ H :=
      Subgroup.subset_closure (Or.inr rfl)
    have h3 : of 0 * of 1 ^ m ∈ H := by
      have := mul_mem (inv_mem (pow_mem h2 (h' + 1))) h1
      rw [hW, conj_pow] at this
      convert this using 1
      group
    have hy : of (1 : Fin 2) ∈ H := by
      have := mul_mem (inv_mem (mul_mem h3 h3)) h2
      convert this using 1
      rw [pow_succ]
      group
    have hx : of (0 : Fin 2) ∈ H := (mul_mem_cancel_right (pow_mem hy m)).1 h3
    exact eq_top_of_of_mem hx hy
  · set H := Subgroup.closure (insert (knotWord k 2 e) (loopWords k 2 e))
    have h1 : knotWord k 2 e ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * ((of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) ^ h' * of 1 ^ m) * of 0 *
        (of 1)⁻¹ ∈ H := by
      refine Subgroup.subset_closure (Or.inr (Or.inl ⟨?_, by omega⟩))
      rw [loopBehind, show k - 1 - e = h' * e + m by rw [Nat.succ_mul] at hk; omega,
        hlet h' m le_rfl]
    have h3 : of 1 * (of 1 ^ m * of 0 * of 1 ^ m) ∈ H := by
      have e1 : letters k 2 e (e - 2) = of 1 ^ m * of 0 * of 1 ^ m := by
        have e0 : letters k 2 e (m + 1) = of 1 ^ m * of 0 := by
          have h0 := hlet 0 m le_rfl
          simp only [Nat.zero_mul, Nat.zero_add, pow_zero, one_mul] at h0
          rw [letters_succ', h0, letter_eq_of_residue (r := e - 1) hw
            (residue_eq (by omega) (by omega) ⟨0, by omega⟩), if_neg (by omega)]
        rw [show e - 2 = m + 1 + m by omega, letters_add_outer (m + 1) m fun i h1 h2 => ?_, e0]
        rw [letter_eq_of_residue (r := 2 * i - e) hw
          (residue_eq (by omega) (by omega) ⟨1, by omega⟩), if_pos (by omega)]
      refine Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
        ⟨h' * e + (m + 2), ?_, by omega, ?_, ?_, ⟨2 * h' + 1, ?_⟩⟩)))
      · rw [loopAhead, show k - 1 - (h' * e + (m + 2)) = e - 2 by
          rw [Nat.succ_mul] at hk; omega, e1]
      · rw [Nat.succ_mul] at hk; omega
      · rw [Nat.succ_mul] at hk; omega
      · rw [he]; push_cast; ring
    have hy : of (1 : Fin 2) ∈ H := by
      have := mul_mem (mul_mem (inv_mem h2) h1) (inv_mem h3)
      convert this using 1
      rw [hW, pow_succ (of 1 ^ m * of 0 * of 1 ^ (m + 1) * of 0) h', pow_succ]
      group
    have hx : of (0 : Fin 2) ∈ H := by
      have := (mul_mem_cancel_left hy).1 h3
      exact (mul_mem_cancel_left (pow_mem hy m)).1
        ((mul_mem_cancel_right (pow_mem hy m)).1 this)
    exact eq_top_of_of_mem hx hy

/-- **Type IV, `2 k + 1 = d e`**: the slope is `d (k - 1)`. -/
theorem surfaceSlope_four_add (he : e = 2 * m + 3) (hk : k = h * e + (m + 1)) :
    surfaceSlope k 2 e = (2 * (h : ℤ) + 1) * ((k : ℤ) - 1) := by
  obtain ⟨hlet, hw⟩ := letters_four_add he hk
  have hturn : longitudeTurns k 2 e = 2 * h := by
    rw [longitudeTurns, hw, show (k : ℤ) * 2 - ((e - 1 : ℕ) : ℤ) = e * (2 * h) by
      rw [Nat.cast_sub (by omega), hk, he]; push_cast; ring]
    exact Int.mul_ediv_cancel_left _ (by omega)
  rw [surfaceSlope, hturn, outerCrossings_eq, show k - 1 = h * e + m by omega, hlet h m le_rfl]
  simp [outerExponent]
  rw [hk, he]
  push_cast
  ring

/-- The passes of slope `(e - 2) / e`. -/
theorem letters_four_sub (he : e = 2 * m + 3) (hk : k = h * e + (m + 2)) :
    (∀ j l : ℕ, l ≤ m + 1 → letters k ((e : ℤ) - 2) e (j * e + l) =
      (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) ^ j * of 1 ^ l) ∧
      residue ((e : ℤ) - 2) e k = e - 1 := by
  have hres : ∀ (j t r q : ℕ), 0 < r → r ≤ e → 2 * t + r = q * e →
      residue ((e : ℤ) - 2) e (j * e + t) = r := fun j t r q h0 h1 h2 => by
    refine residue_eq h0 h1 ⟨(j * e + t : ℕ) - 2 * j - q, ?_⟩
    have h3 : (2 : ℤ) * t + r = q * e := by exact_mod_cast h2
    push_cast
    linear_combination -h3
  have hw : residue ((e : ℤ) - 2) e k = e - 1 :=
    hk ▸ hres h (m + 2) (e - 1) 2 (by omega) (by omega) (by omega)
  have one : ∀ j t : ℕ, 1 ≤ t → t < e → t ≠ m + 2 →
      letter k ((e : ℤ) - 2) e (j * e + t) = of 1 := fun j t h1 h2 h3 => by
    rcases (show t ≤ m + 1 ∨ m + 3 ≤ t by omega) with h' | h'
    · rw [letter_eq_of_residue hw (hres j t (e - 2 * t) 1 (by omega) (by omega) (by omega)),
        if_pos (by omega)]
    · rw [letter_eq_of_residue hw (hres j t (2 * e - 2 * t) 2 (by omega) (by omega) (by omega)),
        if_pos (by omega)]
  have zero₁ : ∀ j : ℕ, letter k ((e : ℤ) - 2) e (j * e + (m + 2)) = of 0 := fun j => by
    rw [letter_eq_of_residue hw
      (hres j (m + 2) (e - 1) 2 (by omega) (by omega) (by omega)), if_neg (by omega)]
  have zero₂ : ∀ j : ℕ, letter k ((e : ℤ) - 2) e (j * e + e) = of 0 := fun j => by
    rw [letter_eq_of_residue hw (hres j e e 3 (by omega) le_rfl (by omega)),
      if_neg (by omega)]
  refine ⟨fun j => ?_, hw⟩
  have outer : ∀ (j b l : ℕ), (∀ t, b < t → t ≤ b + l → t < e ∧ t ≠ m + 2) →
      letters k ((e : ℤ) - 2) e (j * e + (b + l)) =
        letters k ((e : ℤ) - 2) e (j * e + b) * of 1 ^ l := fun j b l hbl => by
    rw [← Nat.add_assoc]
    refine letters_add_outer _ l fun i h1 h2 => ?_
    obtain ⟨ha, hb⟩ := hbl (i - j * e) (by omega) (by omega)
    rw [show i = j * e + (i - j * e) by omega]
    exact one j _ (by omega) ha hb
  induction j with
  | zero =>
    intro l hl
    simpa [letters] using outer 0 0 l (fun t h1 h2 => by omega)
  | succ j ih =>
    intro l hl
    have e1 := outer (j + 1) 0 l (fun t h1 h2 => by omega)
    have e2 : letters k ((e : ℤ) - 2) e ((j + 1) * e) =
        (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) ^ (j + 1) := by
      have s1 : letters k ((e : ℤ) - 2) e (j * e + (m + 2)) =
          (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) ^ j * of 1 ^ (m + 1) * of 0 := by
        rw [show j * e + (m + 2) = j * e + (m + 1) + 1 by omega, letters_succ', ih (m + 1) le_rfl,
          show j * e + (m + 1) + 1 = j * e + (m + 2) by omega, zero₁]
      have s2 := outer j (m + 2) m (fun t h1 h2 => by omega)
      rw [Nat.succ_mul, show j * e + e = j * e + (m + 2 + m) + 1 by omega, letters_succ', s2,
        s1, show j * e + (m + 2 + m) + 1 = j * e + e by omega, zero₂,
        pow_succ (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) j]
      simp only [mul_assoc]
    simp only [Nat.zero_add, Nat.add_zero] at e1
    rw [e1, e2]

/-- **Type IV, `2 k - 1 = d e`** with `d = 2 h + 1 ≥ 3` and `e = 2 m + 3`: the braid. -/
theorem isBraidData_four_sub (he : e = 2 * m + 3) (hk : k = h * e + (m + 2)) (hh : 0 < h) :
    IsBraidData k ((e : ℤ) - 2) e := by
  obtain ⟨hlet, hw⟩ := letters_four_sub he hk
  have hle : e ≤ h * e := Nat.le_mul_of_pos_left e hh
  have hW : knotWord k ((e : ℤ) - 2) e =
      of 0 * ((of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) ^ h * of 1 ^ (m + 1)) := by
    rw [knotWord, show k - 1 = h * e + (m + 1) by omega, hlet h (m + 1) le_rfl]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  refine ⟨by omega, by omega, by omega, ⟨(m + 1 : ℤ), -(m : ℤ), by rw [he]; push_cast; ring⟩,
    ⟨of 0 * (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) * (of 0)⁻¹, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord k ((e : ℤ) - 2) e,
      of 0 * (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) * (of 0)⁻¹} : Set (FreeGroup (Fin 2)))
    have h1 : knotWord k ((e : ℤ) - 2) e ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) * (of 0)⁻¹ ∈ H :=
      Subgroup.subset_closure (Or.inr rfl)
    have h3 : of 0 * of 1 ^ (m + 1) ∈ H := by
      have := mul_mem (inv_mem (pow_mem h2 (h' + 1))) h1
      rw [hW, conj_pow] at this
      convert this using 1
      group
    have hy : of (1 : Fin 2) ∈ H := by
      have := inv_mem (mul_mem (inv_mem (mul_mem h3 h3)) h2)
      convert this using 1
      rw [pow_succ]
      group
    have hx : of (0 : Fin 2) ∈ H := (mul_mem_cancel_right (pow_mem hy (m + 1))).1 h3
    exact eq_top_of_of_mem hx hy
  · set H := Subgroup.closure
      (insert (knotWord k ((e : ℤ) - 2) e) (loopWords k ((e : ℤ) - 2) e))
    have h1 : knotWord k ((e : ℤ) - 2) e ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * ((of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) ^ h' * of 1 ^ (m + 1)) * of 0 *
        (of 1)⁻¹ ∈ H := by
      refine Subgroup.subset_closure (Or.inr (Or.inl ⟨?_, by omega⟩))
      rw [loopBehind, show k - 1 - e = h' * e + (m + 1) by rw [Nat.succ_mul] at hk; omega,
        hlet h' (m + 1) le_rfl]
    have hy : of (1 : Fin 2) ∈ H := by
      refine Subgroup.subset_closure (Or.inr (Or.inr (Or.inr
        ⟨k - 1, ?_, by omega, by omega, by omega, ⟨(k : ℤ) - 2 * h' - 4, ?_⟩⟩)))
      · simp [loopAhead, letters]
      · rw [Nat.cast_sub (by omega), hk, he]
        push_cast
        ring
    have hx : of (0 : Fin 2) ∈ H := by
      have h4 : of 1 ^ m * of 0 * of 1 ^ (m + 1) ∈ H := by
        have := mul_mem (inv_mem (mul_mem h2 hy)) h1
        convert this using 1
        rw [hW, pow_succ (of 1 ^ (m + 1) * of 0 * of 1 ^ m * of 0) h']
        group
      exact (mul_mem_cancel_left (pow_mem hy m)).1
        ((mul_mem_cancel_right (pow_mem hy (m + 1))).1 h4)
    exact eq_top_of_of_mem hx hy

/-- **Type IV, `2 k - 1 = d e`**: the slope is `k ^ 2 - d (k + 1)`. -/
theorem surfaceSlope_four_sub (he : e = 2 * m + 3) (hk : k = h * e + (m + 2)) :
    surfaceSlope k ((e : ℤ) - 2) e =
      (k : ℤ) ^ 2 - (2 * (h : ℤ) + 1) * ((k : ℤ) + 1) := by
  obtain ⟨hlet, hw⟩ := letters_four_sub he hk
  have hturn : longitudeTurns k ((e : ℤ) - 2) e = (k : ℤ) - 2 * h - 2 := by
    rw [longitudeTurns, hw, show (k : ℤ) * ((e : ℤ) - 2) - ((e - 1 : ℕ) : ℤ) =
      e * ((k : ℤ) - 2 * h - 2) by rw [Nat.cast_sub (by omega), hk, he]; push_cast; ring]
    exact Int.mul_ediv_cancel_left _ (by omega)
  rw [surfaceSlope, hturn, outerCrossings_eq, show k - 1 = h * e + (m + 1) by omega,
    hlet h (m + 1) le_rfl]
  simp [outerExponent]
  rw [hk, he]
  push_cast
  ring

end Four

/-- **Type IV.**  Every pair of type IV is the winding and, up to sign, the slope of a braid. -/
theorem exists_isBraidData_of_isBergeIV {p k : ℤ} (h : _root_.Greene.IsBergeIV p k) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  obtain ⟨d, e, hk, hd, hde⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, k = w := ⟨k.toNat, by omega⟩
  have hw : 0 < w := by omega
  -- the degenerate pairs
  have small : ∀ s u : ℤ, (s = 1 ∨ s = -1) → (u = 1 ∨ u = -1) →
      (w : ℤ) ^ 2 ∣ p - s * (w + u) → ∃ (w' : ℕ) (a : ℤ) (n : ℕ), (w' : ℤ) = w ∧
        IsBraidData w' a n ∧ (surfaceSlope w' a n = p ∨ surfaceSlope w' a n = -p) := by
    rintro s u hs hu ⟨j, hj⟩
    have ha : IsCoprime (-u + -(s * u * j) * w) (w : ℤ) := by
      refine IsCoprime.add_mul_right_left ?_ _
      rcases hu with rfl | rfl <;> simp [isCoprime_one_left, IsCoprime.neg_left_iff]
    obtain ⟨h1, h2⟩ := isBraidData_self hw ha
    refine ⟨w, _, w, rfl, h1, ?_⟩
    rw [h2, show p = s * (w + u) + (w : ℤ) ^ 2 * j by linear_combination hj]
    rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
      first
        | left; ring1
        | right; ring1
  -- the divisor and cofactor
  have he : 0 < e := by rcases hde with ⟨h1, -⟩ | ⟨h1, -⟩ <;> nlinarith
  obtain ⟨h', hd'⟩ : ∃ h' : ℕ, d = 2 * h' + 1 ∧ e % 2 = 1 := by
    have h2 : (d * e) % 2 = 1 := by rcases hde with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have hdo : d % 2 = 1 ∧ e % 2 = 1 := by
      rw [Int.mul_emod] at h2
      rcases Int.emod_two_eq_zero_or_one d with a | a <;>
        rcases Int.emod_two_eq_zero_or_one e with b | b <;> simp [a, b] at h2 ⊢
    exact ⟨(d / 2).toNat, by omega, hdo.2⟩
  obtain ⟨rfl, heo⟩ := hd'
  rcases (show e = 1 ∨ 3 ≤ e by omega) with rfl | he3
  · rcases hde with ⟨h1, ⟨j, hj⟩ | ⟨j, hj⟩⟩ | ⟨h1, ⟨j, hj⟩ | ⟨j, hj⟩⟩
    · exact small (-1) 1 (Or.inr rfl) (Or.inl rfl) ⟨j + 2, by linear_combination hj -
        ((w : ℤ) - 1) * h1⟩
    · exact small 1 1 (Or.inl rfl) (Or.inl rfl) ⟨j - 2, by linear_combination hj +
        ((w : ℤ) - 1) * h1⟩
    · exact small 1 (-1) (Or.inl rfl) (Or.inr rfl) ⟨j + 2, by linear_combination hj -
        ((w : ℤ) + 1) * h1⟩
    · exact small (-1) (-1) (Or.inr rfl) (Or.inr rfl) ⟨j - 2, by linear_combination hj +
        ((w : ℤ) + 1) * h1⟩
  rcases Nat.eq_zero_or_pos h' with rfl | hh
  · rcases hde with ⟨-, ⟨j, hj⟩ | ⟨j, hj⟩⟩ | ⟨-, ⟨j, hj⟩ | ⟨j, hj⟩⟩
    · exact small 1 (-1) (Or.inl rfl) (Or.inr rfl) ⟨j, by push_cast at hj; linear_combination hj⟩
    · exact small (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        ⟨j, by push_cast at hj; linear_combination hj⟩
    · exact small 1 1 (Or.inl rfl) (Or.inl rfl) ⟨j, by push_cast at hj; linear_combination hj⟩
    · exact small (-1) 1 (Or.inr rfl) (Or.inl rfl) ⟨j, by push_cast at hj; linear_combination hj⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = 2 * m + 3 := ⟨((e - 3) / 2).toNat, by omega⟩
  rcases hde with ⟨h1, hp⟩ | ⟨h1, hp⟩
  · have hkn : w = h' * (2 * m + 3) + (m + 1) := by
      have : (2 * w + 1 : ℕ) = (2 * h' + 1) * (2 * m + 3) := by exact_mod_cast h1
      linarith
    have hb := isBraidData_four_add rfl hkn hh
    have hs := surfaceSlope_four_add rfl hkn
    rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨w, _, _, rfl, hb.add_mul j, Or.inl ?_⟩
      rw [surfaceSlope_add_mul (by omega), hs]
      linear_combination -hj
    · refine ⟨w, _, _, rfl, hb.add_mul (-j), Or.inr ?_⟩
      rw [surfaceSlope_add_mul (by omega), hs]
      linear_combination hj
  · have hkn : w = h' * (2 * m + 3) + (m + 2) := by
      have h2 : ((2 * w : ℕ) : ℤ) = ((2 * h' + 1) * (2 * m + 3) + 1 : ℕ) := by
        push_cast; linear_combination h1
      have h3 := Int.natCast_inj.1 h2
      linarith
    have hb := isBraidData_four_sub rfl hkn hh
    have hs := surfaceSlope_four_sub rfl hkn
    rcases hp with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨w, _, _, rfl, hb.add_mul (-j - 1), Or.inr ?_⟩
      rw [surfaceSlope_add_mul (by omega), hs]
      linear_combination hj
    · refine ⟨w, _, _, rfl, hb.add_mul (j - 1), Or.inl ?_⟩
      rw [surfaceSlope_add_mul (by omega), hs]
      linear_combination -hj

end FloerLinks.Greene.SolidTorusBraid
