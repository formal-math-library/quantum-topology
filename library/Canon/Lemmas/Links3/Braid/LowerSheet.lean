import Canon.Lemmas.Braid.Homological.FigureEightTorus
import Canon.Lemmas.Braid.Homological.Rel.Cells

/-!
# The sheet of the lower section of the Lawrence–Krammer cover

The lower section `Braid.LKCover.lowerSec` lifts the pairs of points of the lower half of the disc.
At the base points it differs from the base point of the cover by a power of `q`.
-/

open Braid Braid.LKCover Set

namespace Published3.LawrenceKrammer

variable {n : ℕ}

/-- The two values of `lowerLog` at points of the lower half plane that are mirror images in the
imaginary axis. -/
theorem lowerLog_add_lowerLog_neg_conj {z : ℂ} (hz : z.im < 0) :
    lowerLog z + lowerLog (-(starRingEnd ℂ) z) = (2 * Real.log ‖z‖ : ℝ) - Real.pi * Complex.I := by
  have h1 : Complex.I * -(starRingEnd ℂ) z = (starRingEnd ℂ) (Complex.I * z) := by
    rw [map_mul, Complex.conj_I]
    ring
  have h2 : (Complex.I * z).arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    have := h.1
    simp at this
    linarith
  rw [lowerLog, lowerLog, h1, Complex.log_conj _ h2]
  have h3 := Complex.add_conj (Complex.log (Complex.I * z))
  rw [Complex.log_re, norm_mul, Complex.norm_I, one_mul] at h3
  push_cast at h3 ⊢
  linear_combination h3

/-- The first logarithm of the lower section at the base points. -/
theorem lowerProdLog_base (n : ℕ) :
    lowerProdLog (standardPunctures n) baseWest baseEast =
      (∑ j : Fin n, 2 * Real.log ‖baseWest - standardCoord n j‖ : ℝ) - n * Real.pi * Complex.I := by
  have hrev (j : Fin n) : standardCoord n (Fin.rev j) = -standardCoord n j := by
    have h : ((Fin.rev j : ℕ) : ℝ) = n - 1 - (j : ℕ) := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [standardCoord, standardCoord, h, ← neg_div]
    ring
  have h1 : ∑ j : Fin n, lowerLog (baseEast - standardCoord n j) =
      ∑ j : Fin n, lowerLog (-(starRingEnd ℂ) (baseWest - standardCoord n j)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => congrArg lowerLog ?_
    rw [Fin.revPerm_apply, hrev, map_sub, Complex.conj_ofReal]
    apply Complex.ext
    · simp [baseWest, baseEast]
      ring
    · simp [baseWest, baseEast]
  rw [lowerProdLog, sum_standardPunctures n 
    fun p => lowerLog (baseWest - p) + lowerLog (baseEast - p),
    Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib]
  have h2 (j : Fin n) : (baseWest - standardCoord n j).im < 0 := by
    simp [baseWest]
    norm_num
  simp only [lowerLog_add_lowerLog_neg_conj (h2 _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The base points form a lower pair. -/
theorem isLowerPair_base (n : ℕ) : IsLowerPair (standardPunctures n) baseWest baseEast where
  norm_left := norm_baseWest.le
  norm_right := norm_baseEast.le
  left_off p hp h := by
    have h1 := h.2
    rw [Complex.sub_im, im_standardPuncture_eq_zero hp] at h1
    norm_num [baseWest] at h1
  right_off p hp h := by
    have h1 := h.2
    rw [Complex.sub_im, im_standardPuncture_eq_zero hp] at h1
    norm_num [baseEast] at h1
  re_ne := by norm_num [baseWest, baseEast]

/-- The base point of the covering space is the translate by `q ^ ⌈n / 2⌉` of the point of the lower
section. -/
theorem deck_lowerSec_base (n : ℕ) :
    deck (standardPunctures n) (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0))
      (lowerSec (isLowerPair_base n)) = base (standardPunctures n) := by
  have h := (isLowerPair_base n).isPairData
  have hk : (2 * ((n + 1) / 2 : ℕ) - n : ℝ) = 0 ∨ (2 * ((n + 1) / 2 : ℕ) - n : ℝ) = 1 := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left
      rw [show (2 * m + 1) / 2 = m by omega]
      push_cast
      ring
    · right
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      push_cast
      ring
  generalize (n + 1) / 2 = k at hk ⊢
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · show lowerProdLog (standardPunctures n) baseWest baseEast +
      ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        Complex.log (PairConfig.punctureProd (standardPunctures n) (PairConfig.base _))
    have he : PairConfig.punctureProd (standardPunctures n) (PairConfig.base _) =
        Complex.exp (lowerProdLog (standardPunctures n) baseWest baseEast +
          ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, h.exp_fst]
      rfl
    have hi : (lowerProdLog (standardPunctures n) baseWest baseEast +
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)).im = (2 * k - n : ℝ) * Real.pi := by
      rw [lowerProdLog_base]
      simp
      ring
    have hpi := Real.pi_pos
    rw [he, Complex.log_exp] <;> rw [hi] <;> rcases hk with hk | hk <;> rw [hk] <;> linarith
  · show sepLog baseWest baseEast + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
      Complex.log (PairConfig.sepSq (standardPunctures n) (PairConfig.base _))
    rw [Int.cast_zero, zero_mul, add_zero]
    rfl

/-- The imaginary parts of the logarithms of the differences of a point of an edge and the
punctures. -/
theorem sum_im_lowerLog (a : Fin (n - 1)) {x : ℝ}
    (hx : x ∈ Ioo (standardCoord n a) (standardCoord n (a + 1))) :
    ∑ j : Fin n, (lowerLog ((x : ℂ) - standardCoord n j)).im = ((a : ℕ) + 1 - n : ℝ) * Real.pi := by
  have ha : (a : ℕ) + 1 < n := by omega
  have h (j : Fin n) : (lowerLog ((x : ℂ) - standardCoord n j)).im =
      if (⟨a, by omega⟩ : Fin n) < j then -Real.pi else 0 := by
    rw [← Complex.ofReal_sub]
    split_ifs with hj
    · have h1 := standardCoord_le_standardCoord n (Nat.succ_le_of_lt (Fin.lt_def.1 hj))
      rw [lowerLog_ofReal_of_neg (by simp at h1; linarith [hx.2])]
      simp
    · have h1 := standardCoord_le_standardCoord n (Fin.le_def.1 (not_lt.1 hj))
      rw [lowerLog_ofReal_of_pos (by simp at h1; linarith [hx.1]), Complex.ofReal_im]
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi, nsmul_eq_mul]
  rw [Nat.cast_sub (by simp), Nat.cast_sub (by omega)]
  push_cast
  ring

end Published3.LawrenceKrammer
