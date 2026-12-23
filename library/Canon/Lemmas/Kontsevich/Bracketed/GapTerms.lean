import Canon.Lemmas.Kontsevich.Bracketed.GapSeries
import Canon.Lemmas.KZAssociator.Rescale

/-!
# The first terms of the series of the gaps of a bracketed word

The series of the gaps are natural for algebra maps, and the letters beyond the word do not matter.
The series of the gap on the left of the word is `1`, and the series of the gap `i` begins with `1`
and the sum of the first `i` letters.  So the lasso around a strand, the quotient of the series of
the gaps on its two sides, begins with `1` and the letter of the strand.

## Main definitions

* `Kontsevich.Bracketed.lasso`: the lasso around a strand.

## Main results

* `Kontsevich.Bracketed.map_gap`, `Kontsevich.Bracketed.gap_congr`
* `Kontsevich.Bracketed.gap_zero`
* `Kontsevich.Bracketed.constantCoeff_gap`, `Kontsevich.Bracketed.coeff_one_gap`
* `Kontsevich.Bracketed.constantCoeff_lasso`, `Kontsevich.Bracketed.coeff_one_lasso`
-/

open Associator PowerSeries

noncomputable section

namespace Kontsevich.Bracketed

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

theorem map_letterSum (h : A →ₐ[k] B) (a : ℕ → A) (s n : ℕ) :
    h (letterSum a s n) = letterSum (fun p => h (a p)) s n := by
  simp [letterSum]

theorem letterSum_congr {a b : ℕ → A} {s n : ℕ} (h : ∀ p < n, a (s + p) = b (s + p)) :
    letterSum a s n = letterSum b s n :=
  Finset.sum_congr rfl fun p hp => h p (Finset.mem_range.1 hp)

theorem letterSum_add (a : ℕ → A) (s n m : ℕ) :
    letterSum a s (n + m) = letterSum a s n + letterSum a (s + n) m := by
  simp only [letterSum, Finset.sum_range_add, add_assoc]

variable [Algebra ℚ k]

theorem map_treeGap (h : A →ₐ[k] B) (a : ℕ → A) : ∀ (t : FreeMagma Unit) (s i : ℕ),
    PowerSeries.map h.toRingHom (treeGap φ a t s i) = treeGap φ (fun p => h (a p)) t s i
  | .of _, s, i => by
    simp only [treeGap]
    split_ifs
    · exact map_one _
    · exact map_expSeries h 1 _
  | .mul u v, s, i => by
    simp only [treeGap]
    split_ifs <;> simp only [map_mul, map_eval, map_halfExp, map_treeGap h a u,
      map_treeGap h a v, map_sub, map_neg, map_letterSum]

/-- An algebra map carries the series of the gaps to those for the images of the letters. -/
theorem map_gap (h : A →ₐ[k] B) (a : ℕ → A) (w : NonAssocWord Unit) (i : ℕ) :
    PowerSeries.map h.toRingHom (gap φ a w i) = gap φ (fun p => h (a p)) w i := by
  cases w using WithOne.recOneCoe with
  | one => exact map_one _
  | coe t => exact map_treeGap h a t 0 i

theorem treeGap_congr {a b : ℕ → A} : ∀ {t : FreeMagma Unit} {s : ℕ}
    (_ : ∀ p < t.length, a (s + p) = b (s + p)) (i : ℕ), treeGap φ a t s i = treeGap φ b t s i
  | .of _, s, h, i => by simp only [treeGap, show a s = b s from h 0 Nat.one_pos]
  | .mul u v, s, h, i => by
    have hu : ∀ p < u.length, a (s + p) = b (s + p) := fun p hp => h p (Nat.lt_add_right _ hp)
    have hv : ∀ p < v.length, a (s + u.length + p) = b (s + u.length + p) := fun p hp => by
      rw [add_assoc]
      exact h _ (Nat.add_lt_add_left hp _)
    simp only [treeGap, letterSum_congr hu, letterSum_congr hv, treeGap_congr hu, treeGap_congr hv]

/-- The series of the gaps depend on the letters of the word only. -/
theorem gap_congr {a b : ℕ → A} {w : NonAssocWord Unit} (h : ∀ p < w.length, a p = b p) (i : ℕ) :
    gap φ a w i = gap φ b w i := by
  cases w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact treeGap_congr (fun p hp => by simpa using h p hp) i

theorem treeGap_zero {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) :
    ∀ (t : FreeMagma Unit) (s : ℕ), treeGap φ a t s 0 = 1
  | .of _, s => rfl
  | .mul u v, s => by
    simp only [treeGap, if_pos (Nat.zero_le _), treeGap_zero hφ a u, mul_one, hφ.eval_swap_mul]

/-- The series of the gap on the left of the word is `1`. -/
theorem gap_zero {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) (w : NonAssocWord Unit) :
    gap φ a w 0 = 1 := by
  cases w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact treeGap_zero hφ a t 0

theorem constantCoeff_eval {μ : k} (hφ : IsDrinfeldAssociator μ φ) (x y : A) :
    constantCoeff (eval φ x y) = 1 :=
  (coeff_zero_eq_constantCoeff_apply _).symm.trans (hφ.coeff_zero_eval x y)

theorem constantCoeff_halfExp (x : A) : constantCoeff (halfExp k x) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_halfExp]

theorem constantCoeff_treeGap {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) :
    ∀ (t : FreeMagma Unit) (s i : ℕ), constantCoeff (treeGap φ a t s i) = 1
  | .of _, s, i => by
    simp only [treeGap]
    split_ifs <;> simp [expSeries, ← coeff_zero_eq_constantCoeff_apply]
  | .mul u v, s, i => by
    simp only [treeGap]
    split_ifs <;> simp [constantCoeff_eval hφ, constantCoeff_halfExp, constantCoeff_treeGap hφ a]

/-- The series of the gaps have the constant term `1`. -/
theorem constantCoeff_gap {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A)
    (w : NonAssocWord Unit) (i : ℕ) : constantCoeff (gap φ a w i) = 1 := by
  cases w using WithOne.recOneCoe with
  | one => exact map_one _
  | coe t => exact constantCoeff_treeGap hφ a t 0 i

theorem coeff_one_mul_of_constantCoeff {x y : PowerSeries A} (hx : constantCoeff x = 1)
    (hy : constantCoeff y = 1) : coeff 1 (x * y) = coeff 1 x + coeff 1 y := by
  simp [coeff_mul, Finset.antidiagonal, hx, hy, add_comm]

theorem coeff_one_treeGap {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) :
    ∀ (t : FreeMagma Unit) (s i : ℕ) (_ : i ≤ t.length),
      coeff 1 (treeGap φ a t s i) = letterSum a s i
  | .of _, s, i, hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 hi
    · simp [treeGap, letterSum, coeff_one]
    · simp [treeGap, letterSum, expSeries]
  | .mul u v, s, i, hi => by
    have hs : ∀ x y : A, coeff 1 (eval φ x y) + coeff 1 (eval φ y x) = 0 := fun x y => by
      rw [← coeff_one_mul_of_constantCoeff (constantCoeff_eval hφ x y) (constantCoeff_eval hφ y x),
        hφ.eval_swap_mul]
      simp [coeff_one]
    have hh : ∀ x : A, coeff 1 (halfExp k x) + coeff 1 (halfExp k x) = x := fun x => by
      rw [coeff_halfExp, pow_one, ← add_smul, ← map_add]
      norm_num
    have hn : i - u.length ≤ v.length := by
      have : (FreeMagma.mul u v).length = u.length + v.length := rfl
      omega
    simp only [treeGap]
    split_ifs with h
    · simp only [coeff_one_mul_of_constantCoeff, constantCoeff_eval hφ, constantCoeff_treeGap hφ a,
        map_mul, mul_one, coeff_one_treeGap hφ a u s i h]
      rw [add_right_comm, hs, zero_add]
    · simp only [coeff_one_mul_of_constantCoeff, constantCoeff_eval hφ, constantCoeff_treeGap hφ a,
        constantCoeff_halfExp, map_mul, mul_one, coeff_one_treeGap hφ a v _ _ hn]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
      rw [letterSum_add, Nat.add_sub_cancel_left]
      set x := letterSum a s u.length
      set y := letterSum a (s + u.length) v.length
      calc _ = (coeff 1 (eval φ x (-x - y)) + coeff 1 (eval φ (-x - y) x)) +
            (coeff 1 (eval φ y x) + coeff 1 (eval φ x y)) +
            (coeff 1 (halfExp k x) + coeff 1 (halfExp k x)) + letterSum a (s + u.length) n := by
            abel
        _ = _ := by rw [hs, hs, hh, zero_add, zero_add]

/-- The series of the gap `i` begins with `1` and the sum of the first `i` letters. -/
theorem coeff_one_gap {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) (w : NonAssocWord Unit)
    {i : ℕ} (hi : i ≤ w.length) : coeff 1 (gap φ a w i) = ∑ p ∈ Finset.range i, a p := by
  cases w using WithOne.recOneCoe with
  | one =>
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp [gap, coeff_one]
  | coe t =>
    have := coeff_one_treeGap hφ a t 0 i hi
    simp only [letterSum, zero_add] at this
    exact this

/-- The lasso around the strand at the place `i` of a bracketed word: the inverse of the series of
the gap on its left, times that of the gap on its right. -/
def lasso (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (a : ℕ → A)
    (w : NonAssocWord Unit) (i : ℕ) : PowerSeries A :=
  invOfUnit (gap φ a w i) 1 * gap φ a w (i + 1)

theorem gap_mul_lasso {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) (w : NonAssocWord Unit)
    (i : ℕ) : gap φ a w i * lasso φ a w i = gap φ a w (i + 1) := by
  rw [lasso, ← mul_assoc, mul_invOfUnit _ _ (constantCoeff_gap hφ a w i), one_mul]

theorem constantCoeff_lasso {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A)
    (w : NonAssocWord Unit) (i : ℕ) : constantCoeff (lasso φ a w i) = 1 := by
  rw [lasso, map_mul, constantCoeff_invOfUnit, constantCoeff_gap hφ, inv_one, Units.val_one,
    one_mul]

/-- The lasso around a strand begins with `1` and the letter of the strand. -/
theorem coeff_one_lasso {μ : k} (hφ : IsDrinfeldAssociator μ φ) (a : ℕ → A) {w : NonAssocWord Unit}
    {i : ℕ} (hi : i < w.length) : coeff 1 (lasso φ a w i) = a i := by
  have h := congrArg (coeff 1) (gap_mul_lasso hφ a w i)
  rw [coeff_one_mul_of_constantCoeff (constantCoeff_gap hφ a w i) (constantCoeff_lasso hφ a w i),
    coeff_one_gap hφ a w hi.le, coeff_one_gap hφ a w hi, Finset.sum_range_succ] at h
  exact add_left_cancel h

end Kontsevich.Bracketed
