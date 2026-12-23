/-
The Burau determinant of a partially closed braid word.
-/
import Canon.Lemmas.Burau.Jump
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant of a cut braid and twists of the cut strands

Close a word of `m` strands through the upward jumps `Burau.upWord m m`, cutting the strands that
end in the highest `n` positions and those that start in the lowest `n`.  The determinant of the
shift `Burau.cutShift` of the other positions minus the Burau matrix is multiplied by
`(-x) ^ e` when a word of exponent sum `e` on the cut strands is inserted before the jumps
(`Burau.det_cutShift_sub_timeMat_twist`): that word fixes the vectors whose lowest `n` entries
agree, and the jumps send no other vector to one vanishing at the highest `n` positions.

## Main declarations

* `Burau.cutShift`, `Burau.upWord`, `Burau.det_cutShift_sub_timeMat_twist`.
-/

open Finset Matrix

namespace Burau

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The shift of the positions from `n` on to the lowest positions. -/
def cutShift (R : Type*) [CommRing R] (m n : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun a b => if (b : ℕ) = a + n then 1 else 0

/-- The jumps of the strands below position `j` to the top, the highest first. -/
def upWord (m j : ℕ) : List (Fin (m - 1) × Bool) :=
  ((List.range j).reverse.flatMap fun k =>
    (List.range (m - 1 - k)).map fun a => (k + a, false)).filterMap (letterOfNat m)

/-- One more jump comes first. -/
theorem upWord_succ (j : ℕ) : upWord m (j + 1) =
    ((List.range (m - 1 - j)).map fun a => (j + a, false)).filterMap (letterOfNat m) ++
      upWord m j := by
  simp [upWord, List.range_succ]

/-- A word on the lowest `n` strands fixes the vectors whose lowest `n` entries agree. -/
theorem timeMat_mulVec_of_eq (x : Rˣ) (v : List (Fin (m - 1) × Bool))
    (hv : ∀ l ∈ v, (l.1 : ℕ) + 1 < n) (y : Fin m → R) (c : R)
    (hy : ∀ k : Fin m, (k : ℕ) < n → y k = c) : (timeMat x v).mulVec y = y := by
  induction v with
  | nil => rw [timeMat_nil, Matrix.one_mulVec]
  | cons l v ih =>
    rw [timeMat_cons, ← Matrix.mulVec_mulVec]
    have hl := hv l List.mem_cons_self
    obtain ⟨i, b⟩ := l
    simp only at hl
    have h1 := hy (lo i) (by rw [lo_val]; omega)
    have h2 := hy (hi i) (by rw [hi_val]; omega)
    have hone : (timeMat x [(i, b)]).mulVec y = y := by
      cases b
      · rw [timeMat_singleton_false, blockMat_mulVec]
        funext a
        by_cases ha : a = lo i
        · subst ha
          simp [blockFun_lo, blockInv, h1, h2]
        · by_cases hb : a = hi i
          · subst hb
            simp [blockFun_hi, blockInv, h1, h2]
            ring
          · rw [blockFun_of_ne _ _ _ ha hb]
      · rw [timeMat_singleton_true, blockMat_mulVec]
        funext a
        by_cases ha : a = lo i
        · subst ha
          simp [blockFun_lo, block, h1, h2]
          ring
        · by_cases hb : a = hi i
          · subst hb
            simp [blockFun_hi, block, h1, h2]
          · rw [blockFun_of_ne _ _ _ ha hb]
    rw [hone]
    exact ih fun l hl => hv l (List.mem_cons_of_mem _ hl)

/-- The entries before the jumps below `j ≤ n` of a vector that ends with zeros at the highest
`n` positions. -/
theorem upWord_cut (x : Rˣ) (hnm : n ≤ m) {j : ℕ} (hj : j ≤ n) (y : Fin m → R)
    (hy : ∀ a : Fin m, m - n ≤ (a : ℕ) → (timeMat x (upWord m j)).mulVec y a = 0) :
    (∀ a : Fin m, j + (m - n) ≤ (a : ℕ) → y a = 0) ∧
      ∀ k : Fin m, (k : ℕ) < j → y k =
        (1 - (x : R)) * ∑ i : Fin (m - n), (x : R) ^ (i : ℕ) * y ⟨j + i, by omega⟩ := by
  induction j generalizing y with
  | zero =>
    refine ⟨fun a ha => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have h : upWord m 0 = [] := rfl
    have := hy a (by omega)
    rwa [h, timeMat_nil, Matrix.one_mulVec] at this
  | succ j ih =>
    obtain ⟨sh1, sh2⟩ := timeMat_up_mulVec x (p := j) (k := m - 1 - j) (by omega) y
    set jumpWord := ((List.range (m - 1 - j)).map fun a => (j + a, false)).filterMap (letterOfNat m)
    set s := (timeMat x jumpWord).mulVec y with hs
    obtain ⟨hz, hlow⟩ := ih (by omega) s fun a ha => by
      have := hy a ha
      rwa [upWord_succ, timeMat_append, ← Matrix.mulVec_mulVec] at this
    have hshift : ∀ i : ℕ, ∀ hi : j + 1 + i < m, s ⟨j + i, by omega⟩ = y ⟨j + 1 + i, hi⟩ :=
      fun i hi => sh2 _ _ (by simp) (by simp; omega) (by simp; omega)
    have hzero : ∀ a : Fin m, j + 1 + (m - n) ≤ (a : ℕ) → y a = 0 := fun a ha => by
      have ha' := a.isLt
      have h := hshift ((a : ℕ) - (j + 1)) (by omega)
      rw [hz _ (by simp; omega)] at h
      rw [show a = ⟨j + 1 + ((a : ℕ) - (j + 1)), by omega⟩ from Fin.ext (by simp; omega)]
      exact h.symm
    refine ⟨hzero, ?_⟩
    have hsum : ∀ i : Fin (m - n),
        (x : R) ^ (i : ℕ) * s ⟨j + i, by omega⟩ = (x : R) ^ (i : ℕ) * y ⟨j + 1 + i, by omega⟩ :=
      fun i => by rw [hshift i (by omega)]
    -- the pairing with the powers of `x`
    let Y : ℕ → R := fun a => if h : a < m then y ⟨a, h⟩ else 0
    let S : ℕ → R := fun a => if h : a < m then s ⟨a, h⟩ else 0
    have hpair : ∑ a ∈ range m, (x : R) ^ a * S a = ∑ a ∈ range m, (x : R) ^ a * Y a := by
      have h := fixedVec_dotProduct_timeMat_mulVec x jumpWord y
      rw [← hs] at h
      simp only [dotProduct, fixedVec] at h
      simp only [← Fin.sum_univ_eq_sum_range, S, Y, Fin.is_lt, dite_true, Fin.eta]
      exact h
    obtain ⟨r, hr⟩ : ∃ r, m = j + (r + 1) := ⟨m - j - 1, by omega⟩
    have hS0 : ∀ a, j + (m - n) ≤ a → S a = 0 := fun a ha => by
      simp only [S]
      split_ifs with h
      · exact hz _ ha
      · rfl
    have hY : ∀ i < r, Y (j + (i + 1)) = S (j + i) := fun i hi => by
      simp only [Y, S]
      rw [dif_pos (by omega), dif_pos (by omega), hshift i (by omega)]
      congr 1
      exact Fin.ext (by simp; omega)
    rw [show range m = range (j + (r + 1)) by rw [hr], sum_range_add,
      sum_range_add (fun a => (x : R) ^ a * Y a)] at hpair
    have hlowS : ∀ a ∈ range j, (x : R) ^ a * S a = (x : R) ^ a * Y a := fun a ha => by
      rw [mem_range] at ha
      simp only [S, Y]
      rw [dif_pos (by omega), dif_pos (by omega), sh1 _ (Or.inl ha)]
    rw [sum_congr rfl hlowS, add_right_inj, sum_range_succ, sum_range_succ',
      hS0 (j + r) (by omega), mul_zero, add_zero, add_zero] at hpair
    have hkey : (x : R) ^ j * Y j = (x : R) ^ j *
        ((1 - (x : R)) * ∑ i ∈ range r, (x : R) ^ i * S (j + i)) := by
      rw [mul_sum, mul_sum]
      have h1 : ∑ i ∈ range r, (x : R) ^ (j + (i + 1)) * Y (j + (i + 1)) =
          ∑ i ∈ range r, (x : R) ^ (j + (i + 1)) * S (j + i) :=
        sum_congr rfl fun i hi => by rw [hY i (mem_range.1 hi)]
      rw [h1] at hpair
      rw [eq_comm, ← eq_sub_iff_add_eq', ← sum_sub_distrib] at hpair
      rw [hpair]
      exact sum_congr rfl fun i _ => by rw [pow_add, pow_add, pow_succ]; ring
    have hyj : Y j = (1 - (x : R)) * ∑ i ∈ range r, (x : R) ^ i * S (j + i) :=
      ((x ^ j).isUnit.mul_right_inj).1 (by simpa using hkey)
    have hcut : ∑ i ∈ range r, (x : R) ^ i * S (j + i) =
        ∑ i : Fin (m - n), (x : R) ^ (i : ℕ) * s ⟨j + i, by omega⟩ := by
      rw [← sum_subset (s₁ := range (m - n)) (range_subset_range.2 (by omega)) fun i _ hi => by
        rw [hS0 _ (by rw [mem_range] at hi; omega), mul_zero], ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      simp only [S]
      rw [dif_pos (by omega)]
    intro k hk
    rw [← sum_congr rfl fun i _ => hsum i]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hk | hk
    · rw [← sh1 k (Or.inl hk)]
      exact hlow k hk
    · rw [← hcut, ← hyj]
      simp only [Y]
      rw [dif_pos (by omega)]
      congr 1
      exact Fin.ext hk

/-- A vector that the jumps send to one vanishing at the highest `n` positions has its lowest
`n` entries equal. -/
theorem exists_eq_of_upWord (x : Rˣ) (hnm : n ≤ m) {j : ℕ} (hnj : n ≤ j) (hjm : j ≤ m)
    (y : Fin m → R)
    (hy : ∀ a : Fin m, m - n ≤ (a : ℕ) → (timeMat x (upWord m j)).mulVec y a = 0) :
    ∃ c, ∀ k : Fin m, (k : ℕ) < n → y k = c := by
  induction j, hnj using Nat.le_induction generalizing y with
  | base => exact ⟨_, (upWord_cut x hnm le_rfl y hy).2⟩
  | succ j hnj ih =>
    obtain ⟨sh1, -⟩ := timeMat_up_mulVec x (p := j) (k := m - 1 - j) (by omega) y
    obtain ⟨c, hc⟩ := ih (by omega) _ fun a ha => by
      have := hy a ha
      rwa [upWord_succ, timeMat_append, ← Matrix.mulVec_mulVec] at this
    exact ⟨c, fun k hk => (sh1 k (Or.inl (by omega))).symm.trans (hc k hk)⟩

/-- **A twist of the cut strands.**  Inserting before the jumps a word on the lowest `n` strands
with exponent sum `e` multiplies the determinant by `(-x) ^ e`. -/
theorem det_cutShift_sub_timeMat_twist (x : Rˣ) (hnm : n ≤ m)
    (u v : List (Fin (m - 1) × Bool)) (hv : ∀ l ∈ v, (l.1 : ℕ) + 1 < n) :
    (cutShift R m n - timeMat x (u ++ v ++ upWord m m)).det =
      ((((-x) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
        (Braid.BraidGroup.mk m (FreeGroup.mk v)))) : Rˣ) : R) *
        (cutShift R m n - timeMat x (u ++ upWord m m)).det := by
  have hU : IsUnit (timeMat x (upWord m m)).det := by
    rw [timeMat, Matrix.det_transpose, det_rep]
    exact Units.isUnit _
  set U := timeMat x (upWord m m)
  set W := U⁻¹ * cutShift R m n
  have hUW : U * W = cutShift R m n := Matrix.mul_nonsing_inv_cancel_left _ _ hU
  have hfix : timeMat x v * W = W := by
    ext a b
    obtain ⟨c, hc⟩ := exists_eq_of_upWord x hnm hnm le_rfl (fun p => W p b) fun a ha => by
      have h : (U * W) a b = cutShift R m n a b := by rw [hUW]
      simp only [Matrix.mul_apply] at h
      simp only [Matrix.mulVec, dotProduct, U] at h ⊢
      rw [h]
      simp only [cutShift, Matrix.of_apply]
      rw [if_neg (by have := b.isLt; omega)]
    exact congrFun (timeMat_mulVec_of_eq x v hv _ c hc) a
  have h1 : cutShift R m n - timeMat x (u ++ v ++ upWord m m) =
      U * timeMat x v * (W - timeMat x u) := by
    rw [timeMat_append, timeMat_append, Matrix.mul_sub, Matrix.mul_assoc U _ W, hfix, hUW]
    simp only [Matrix.mul_assoc, U]
  have h2 : cutShift R m n - timeMat x (u ++ upWord m m) = U * (W - timeMat x u) := by
    rw [timeMat_append, Matrix.mul_sub, hUW]
  have hdet : (timeMat x v).det = ((((-x) ^ Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (Braid.BraidGroup.mk m (FreeGroup.mk v)))) : Rˣ) : R) := by
    rw [timeMat, Matrix.det_transpose, det_rep, one_mul]
  rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdet]
  ring

end Burau
