/-
Common lemmas on the words of one bridge braids.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Words
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Words of one bridge braids: common lemmas

The passes are read off residues, the outer ones are counted by an exponent, whole turns about the
meridian change only the slope, and with one period the braid is a torus knot.

## Main definitions

* `FloerLinks.Greene.SolidTorusBraid.outerExponent`: the exponent of the outer pass.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.outerCrossings_eq`: the count of outer passes.
* `FloerLinks.Greene.SolidTorusBraid.IsBraidData.add_mul`, `surfaceSlope_add_mul`: whole turns.
* `FloerLinks.Greene.SolidTorusBraid.isBraidData_self`: one period.
-/

namespace FloerLinks.Greene.SolidTorusBraid

open FreeGroup

/-- The passes one after another. -/
theorem letters_succ' (w : ℕ) (a : ℤ) (n j : ℕ) :
    letters w a n (j + 1) = letters w a n j * letter w a n (j + 1) := by
  simp [letters, List.range_succ]

/-- A run of outer passes. -/
theorem letters_add_outer {w : ℕ} {a : ℤ} {n : ℕ} (j : ℕ) :
    ∀ l : ℕ, (∀ i, j < i → i ≤ j + l → letter w a n i = of 1) →
      letters w a n (j + l) = letters w a n j * of 1 ^ l
  | 0, _ => by simp
  | l + 1, h => by
    rw [← Nat.add_assoc, letters_succ', letters_add_outer j l fun i h1 h2 => h i h1 (by omega),
      h (j + l + 1) (by omega) (by omega), mul_assoc, pow_succ]

/-- The residue is the representative in `1, …, n`. -/
theorem residue_eq {a : ℤ} {n i r : ℕ} (h0 : 0 < r) (h1 : r ≤ n)
    (h : (n : ℤ) ∣ i * a - r) : residue a n i = r := by
  obtain ⟨q, hq⟩ := h
  have : (i * a - 1) % (n : ℤ) = (r : ℤ) - 1 := by
    rw [show i * a - 1 = (r : ℤ) - 1 + (n : ℤ) * q by linear_combination hq,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [residue, this]
  omega

/-- The exponent of the outer pass. -/
def outerExponent : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift ![1, Multiplicative.ofAdd 1]

/-- The outer passes are counted by the exponent of the word. -/
theorem outerCrossings_eq (w : ℕ) (a : ℤ) (n : ℕ) :
    (outerCrossings w a n : ℤ) = (outerExponent (letters w a n (w - 1))).toAdd := by
  have key : ∀ j : ℕ, (((Finset.Ico 1 (j + 1)).filter
      fun i => residue a n i < residue a n w).card : ℤ) =
      (outerExponent (letters w a n j)).toAdd := by
    intro j
    induction j with
    | zero => simp [letters]
    | succ j ih =>
      rw [Finset.card_filter] at ih ⊢
      push_cast at ih ⊢
      rw [Finset.sum_Ico_succ_top (by omega), ih, letters_succ', _root_.map_mul, toAdd_mul, letter]
      split_ifs <;> simp [outerExponent]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [outerCrossings, letters]
  · rw [outerCrossings, ← key (w - 1), show w - 1 + 1 = w by omega]

/-- A subgroup with both passes is everything. -/
theorem eq_top_of_of_mem {H : Subgroup (FreeGroup (Fin 2))} (hx : of 0 ∈ H) (hy : of 1 ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff, ← closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨hx, hy⟩

/-- Turning by whole meridians adds multiples of the square of the winding to the slope. -/
theorem surfaceSlope_add_mul {w n : ℕ} (hn : 0 < n) (a m : ℤ) :
    surfaceSlope w (a + m * n) n = surfaceSlope w a n + m * (w : ℤ) ^ 2 := by
  rw [surfaceSlope, surfaceSlope, longitudeTurns, longitudeTurns, outerCrossings, outerCrossings,
    show (w : ℤ) * (a + m * n) - residue (a + m * n) n w =
      (w : ℤ) * a - residue a n w + (w * m) * n by rw [residue_add_mul]; ring,
    Int.add_mul_ediv_right _ _ (by omega)]
  simp only [residue_add_mul]
  ring

/-- Turning by whole meridians keeps the data of a braid. -/
theorem IsBraidData.add_mul {w n : ℕ} {a : ℤ} (h : IsBraidData w a n) (m : ℤ) :
    IsBraidData w (a + m * n) n := by
  have hl : ∀ j, letters w (a + m * n) n j = letters w a n j := fun j => by
    simp [letters, letter, residue_add_mul]
  have hd : ∀ q : ℕ, ((n : ℤ) ∣ q * (a + m * n) - 1 ↔ (n : ℤ) ∣ q * a - 1) := fun q => by
    rw [show (q : ℤ) * (a + m * n) - 1 = q * a - 1 + (q * m) * n by ring, Int.dvd_add_mul_self]
  have hk : knotWord w (a + m * n) n = knotWord w a n := by simp [knotWord, hl]
  have hw : loopWords w (a + m * n) n = loopWords w a n := by
    simp [loopWords, loopBehind, loopAhead, hl, hd]
  exact ⟨h.pos, h.period_pos, h.period_le, h.coprime.add_mul_right_left m,
    hk ▸ h.primitive, by rw [hk, hw]; exact h.generates⟩

/-- With one period the braid is a torus knot: its data. -/
theorem isBraidData_self {k : ℕ} {a : ℤ} (hk : 0 < k) (ha : IsCoprime a (k : ℤ)) :
    IsBraidData k a k ∧ surfaceSlope k a k = a * k - 1 := by
  have hw : residue a k k = k := residue_eq hk le_rfl ⟨a - 1, by ring⟩
  have hlet : letters k a k (k - 1) = of 1 ^ (k - 1) ∧
      ∀ q, letters k a k (k - 1 - q) = of 1 ^ (k - 1 - q) := by
    have key : ∀ l, l < k → letters k a k l = of 1 ^ l := fun l hl => by
      rw [show l = 0 + l by omega, letters_add_outer 0 l fun i h1 h2 => ?_]
      · simp [letters]
      rw [letter, hw, if_pos]
      obtain ⟨-, hle⟩ := residue_mem hk a i
      refine lt_of_le_of_ne hle fun he => ?_
      have h3 := dvd_sub_residue hk a i
      rw [he] at h3
      have h4 : (k : ℤ) ∣ i * a := by simpa using dvd_add h3 (dvd_refl (k : ℤ))
      have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 (ha.symm.dvd_of_dvd_mul_right h4))
      omega
    exact ⟨key _ (by omega), fun q => key _ (by omega)⟩
  have hW : knotWord k a k = of 0 * of 1 ^ (k - 1) := by rw [knotWord, hlet.1]
  refine ⟨⟨hk, hk, le_rfl, ha, ⟨of 1, ?_⟩, ?_⟩, ?_⟩
  · set H := Subgroup.closure ({knotWord k a k, of 1} : Set (FreeGroup (Fin 2)))
    have h1 : knotWord k a k ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have hy : of (1 : Fin 2) ∈ H := Subgroup.subset_closure (Or.inr rfl)
    rw [hW] at h1
    exact eq_top_of_of_mem ((mul_mem_cancel_right (pow_mem hy (k - 1))).1 h1) hy
  · set H := Subgroup.closure (insert (knotWord k a k) (loopWords k a k))
    have h1 : knotWord k a k ∈ H := Subgroup.subset_closure (Or.inl rfl)
    have h2 : of 0 * (of 1)⁻¹ ∈ H := Subgroup.subset_closure (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    rw [hW] at h1
    have hyk : (of (1 : Fin 2)) ^ (k : ℤ) ∈ H := by
      have := mul_mem (inv_mem h2) h1
      convert this using 1
      rw [zpow_natCast, show k = k - 1 + 1 by omega, pow_succ', show k - 1 + 1 - 1 = k - 1 by omega]
      group
    obtain ⟨u, v, huv⟩ := ha
    have hy : of (1 : Fin 2) ∈ H := by
      rcases Nat.lt_or_ge 1 k with hk1 | hk1
      · set q := (u % (k : ℤ)).toNat with hq
        have hq' : (q : ℤ) = u % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have hdvd : (k : ℤ) ∣ q * a - 1 :=
          ⟨-(u / (k : ℤ)) * a - v, by rw [hq', Int.emod_def]; linear_combination huv⟩
        have hq0 : 0 < q := by
          by_contra h0
          rw [show q = 0 by omega] at hdvd
          simp only [Nat.cast_zero, zero_mul, zero_sub, dvd_neg] at hdvd
          have := Int.le_of_dvd one_pos hdvd
          omega
        have hqk : q < k := by
          have := Int.emod_lt_of_pos u (show (0 : ℤ) < k by omega)
          omega
        have h3 : of (1 : Fin 2) * of 1 ^ (k - 1 - q) ∈ H := Subgroup.subset_closure
          (Or.inr (Or.inr (Or.inr ⟨q, by rw [loopAhead, hlet.2 q], hq0, hqk, by omega, hdvd⟩)))
        rw [← pow_succ', show k - 1 - q + 1 = k - q by omega, ← zpow_natCast,
          Nat.cast_sub hqk.le] at h3
        obtain ⟨t, ht⟩ := hdvd
        have h4 := mul_mem (zpow_mem (mul_mem hyk (inv_mem h3)) a) (zpow_mem hyk (-t))
        rw [← zpow_neg, ← zpow_add, ← zpow_mul, ← zpow_mul, ← zpow_add,
          show ((k : ℤ) + -((k : ℤ) - q)) * a + (k : ℤ) * -t = 1 by linear_combination ht,
          zpow_one] at h4
        exact h4
      · obtain rfl : k = 1 := by omega
        simpa using hyk
    exact eq_top_of_of_mem ((mul_mem_cancel_right (pow_mem hy (k - 1))).1 h1) hy
  · rw [surfaceSlope, longitudeTurns, hw, outerCrossings_eq, hlet.1,
      show (k : ℤ) * a - k = k * (a - 1) by ring, Int.mul_ediv_cancel_left _ (by omega)]
    simp [outerExponent, Nat.cast_sub (show 1 ≤ k from hk)]
    ring

end FloerLinks.Greene.SolidTorusBraid
