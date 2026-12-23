/-
The parameters of a column whose end splits in two halves.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.ParamScale
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Column

/-!
# A column that ends in two halves

In a category of type `D_{m+1}` the column `[1 ^ m]` has, besides the column before it and the
diagram to the side, two neighbours, the halves of `[1 ^ (m + 1)]`. The generating function at a
half is that of the column, so the parameters are those of the orthogonal group of `2 m + 2`
variables.

* `TubaWenzl.Column.eq_of_halves`: the parameters, and the quantum integers that do not vanish.
-/

namespace TubaWenzl

variable {k : Type*} [Field k]

namespace Param

variable (P : Param k)

/-- An identity between quantum integers of about twice the length and products of two. -/
theorem symplectic_end_identity (n : ℤ) :
    (1 - P.qz (2 * n + 1)) * (P.qz (n + 3) * P.qz (n + 1)) -
        (1 - P.qz (2 * n + 3)) * (P.qz n * P.qz (n + 2)) =
      -(P.qz 2 * P.qz n * P.qz (n + 1)) := by
  have hq := P.q.ne_zero
  have hn := zpow_ne_zero n hq
  have h := P.eta_mul_qz n
  have h3 : P.qz 3 = (P.q : k) ^ 2 + 1 + ((P.q : k) ^ 2)⁻¹ := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, qz_add, qz_one, qz_two]
    simp only [zpow_neg, zpow_one]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [eta, zpow_neg] at h
  rw [show 2 * n + 1 = 1 + (n + n) by ring, show 2 * n + 3 = 3 + (n + n) by ring, add_comm n 3,
    add_comm n 1, add_comm n 2, P.qz_add 1 (n + n), P.qz_add 3 (n + n), P.qz_add n n,
    P.qz_add 3 n, P.qz_add 1 n, P.qz_add 2 n, qz_one, qz_two, h3]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl]
  simp only [zpow_neg, zpow_one, zpow_add₀ hq, zpow_natCast]
  field_simp at h ⊢
  grobner

/-- Where `[y + (1 - n)]` vanishes, the step back has the eigenvalue zero. -/
theorem down_of_shifted_eq_zero {n : ℕ} (h : P.shifted (1 - n) = 0) : P.down n = 0 := by
  obtain ⟨s, hs, hr, hE⟩ := P.exists_sign_of_shifted_eq_zero h
  have e := P.side_sub_down n
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  rw [hE, show (2 : ℤ) - n - (1 - n) = 1 by ring, qz_one, hr, neg_sub, zpow_sub₀ hq, zpow_one] at e
  rcases hs with rfl | rfl <;>
  · field_simp at e
    linear_combination -e

/-- Where `[y + (1 - n)]` vanishes, the generating function has only one pole. -/
theorem colPoly_of_shifted_eq_zero {n : ℕ} (h : P.shifted (1 - n) = 0) (u : k) :
    P.colPoly n u = P.d * (u - P.q) * (u - P.up n) := by
  have hd := P.down_of_shifted_eq_zero h
  obtain ⟨s, hs, hr, -⟩ := P.exists_sign_of_shifted_eq_zero h
  have hq := P.q.ne_zero
  have hz := zpow_ne_zero (n : ℤ) hq
  rw [neg_sub, zpow_sub₀ hq, zpow_one] at hr
  rw [colPoly, h, hd, mul_zero, mul_zero, neg_zero, zero_add, hr]
  rcases hs with rfl | rfl <;>
  · field_simp
    ring

end Param

namespace Column

open Param

variable [CharZero k] {P : Param k} {m : ℕ} (C : Column P m) (h2 : P.qz 2 ≠ 0)
  (h1 : P.shifted 1 ≠ 0) {a a' c v : k}

include C h2 h1 in
/-- **A column that ends in two halves** determines the parameters of an even orthogonal group.
The hypotheses are on one half: the weight `a` of the step to it is not the whole weight, its
neighbours are the column and one vertex to the side, and the eigenvalues of the two paths from the
column to that vertex are equal or those of adjacent boxes. -/
theorem eq_of_halves (hsum : C.out m = a + a') (ha : a ≠ 0) (ha' : a' ≠ 0)
    (g : P.IsTriple (m + 1) a⁻¹ 0 c v) (hc : c ≠ 0) (hv : v ≠ P.up m)
    (hswap : v = C.val m ∨ P.Adjacent (P.up m) v) :
    (P.r : k) = (P.q : k) ^ (2 * m + 1) ∧ (∀ j, P.shifted j = P.qz (j + (2 * m + 1))) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * m + 1 → P.qz j ≠ 0 := by
  classical
  have hm := C.two_le
  obtain ⟨hE2, -⟩ := C.shifted_two_add_one_ne h2 h1
  have hqm := C.qz_ne_zero h2 h1 (show 1 ≤ m by omega) le_rfl
  obtain ⟨hqn, hEm⟩ := ne_zero_of_isTriple hE2 hqm (C.gen m (by omega) le_rfl) g
    (inv_ne_zero ha) fun _ => hv
  have hq := P.q.ne_zero
  have hr0 := P.r.ne_zero
  have hvm : C.val m = P.q := (C.gen m (by omega) le_rfl).val_eq (by
    rw [colPoly_side]
    simp [mul_eq_zero, hEm, hE2, hqm, hq, hr0])
  have hqn' : P.qz ((m + 1 : ℕ) : ℤ) ≠ 0 := by simpa using hqn
  have hEn : P.shifted (1 - ((m + 1 : ℕ) : ℤ)) ≠ 0 := by
    intro h0
    have hd := P.down_of_shifted_eq_zero h0
    have hup : ∀ j : ℕ, P.qz j ≠ 0 → P.up j ≠ 0 := fun j hj => by
      rw [up_eq]
      exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero (zpow_ne_zero _ hq)) hj)
    have hv0 : v = 0 := by
      obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({(P.q : k), P.up (m + 1)} : Finset k)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have e := g.identity u
      have hs := g.sum_eq
      rw [P.colPoly_of_shifted_eq_zero h0, hd] at e
      apply (mul_eq_zero.1 (?_ : c * ((u - P.q) * (u - P.up (m + 1))) * v = 0)).resolve_left
        (mul_ne_zero hc (mul_ne_zero (sub_ne_zero.2 hu.1) (sub_ne_zero.2 hu.2)))
      linear_combination e - (u - P.q) * (u - P.up (m + 1)) * (u - v) * hs
    subst hv0
    rcases hswap with h | h | h
    · exact hq (hvm.symm.trans h.symm)
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [P.up_succ, P.right_below] at h
      exact hup j (C.qz_ne_zero h2 h1 (by omega) (by omega)) h.symm
    · rw [← P.up_succ] at h
      exact hup (m + 1) hqn' h.symm
  have hP : P.colPoly (m + 1) P.q ≠ 0 := by
    rw [colPoly_side]
    simp only [ne_eq, mul_eq_zero, hEn, hE2, hqn', hq, inv_eq_zero, hr0, or_self, not_false_eq_true]
  rw [g.val_eq hP] at g
  have hqn1 : P.qz ((m + 1 : ℕ) + 1) ≠ 0 := fun hz => hP (g.colPoly_side_eq_zero_of_eq_up (by
    rw [eq_comm, ← sub_eq_zero, up_sub_side, hz, mul_zero, neg_zero]))
  have hm1 : P.shifted (-2 * ((m + 1 : ℕ) : ℤ)) = -1 := by
    have eY := g.eq_colPoly (P.up (m + 1))
    rw [sub_self, colPoly_up] at eY
    simp only [mul_zero, zero_mul, add_zero, eq_comm (a := (0 : k)), neg_eq_zero, mul_eq_zero,
      inv_eq_zero, hr0, zpow_ne_zero _ hq, hEn, or_false, false_or] at eY
    exact eq_neg_of_add_eq_zero_left eY
  have hcas := P.shifted_cassini (-2 * ((m + 1 : ℕ) : ℤ))
  rw [hm1, neg_one_sq, sub_self, eq_comm, mul_eq_zero] at hcas
  rcases hcas with h | h
  · exfalso
    obtain ⟨s, -, -, hE⟩ := P.exists_sign_of_shifted_eq_zero h
    have hs1 : s = -1 := by
      have := hE (-2 * ((m + 1 : ℕ) : ℤ))
      rw [hm1, sub_sub_cancel, qz_one, mul_one] at this
      exact this.symm
    subst hs1
    have hd : P.d = 1 - P.qz (2 * ((m + 1 : ℕ) : ℤ) + 1) := by
      have := hE 0
      rw [shifted_zero, show (0 : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = 2 * ((m + 1 : ℕ) : ℤ) + 1
        by ring] at this
      linear_combination this
    have h43 : P.qz 4 = P.qz 2 * (P.qz 3 - 1) := by
      rw [show (4 : ℤ) = 2 + 2 by norm_num, show (3 : ℤ) = 1 + 2 by norm_num, qz_add, P.qz_add 1,
        qz_one, qz_two, zpow_neg, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      field_simp
      ring
    have h4 : P.qz 4 ≠ 0 := by
      rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | h'
      · exact hqn1
      · exact hqn'
      · exact C.qz_ne_zero h2 h1 (j := 4) (by omega) h'
    have gm := C.gen m (by omega) le_rfl
    rw [hvm] at gm
    have eb := gm.eq_colPoly (P.up m)
    have eT := g.eq_colPoly (P.q : k)
    have hs := g.sum_eq
    have hK := P.symplectic_end_identity ((m + 1 : ℕ) : ℤ)
    have hz := zpow_ne_zero (m : ℤ) hq
    have hz1 := zpow_ne_zero (((m + 1 : ℕ)) : ℤ) hq
    rw [sub_self, mul_zero, mul_zero, zero_add, zero_add, colPoly_side, side_sub_down,
      show (P.q : k) - P.up (m + 1) =
        P.q / (P.q : k) ^ ((m + 1 : ℕ) : ℤ) * P.qz (((m + 1 : ℕ) : ℤ) + 1) by
          rw [← neg_sub, up_sub_side, neg_neg], hE, hE, hE,
      show 2 - ((m + 1 : ℕ) : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) + 3 by ring,
      show 2 - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = 2 * ((m + 1 : ℕ) : ℤ) + 3 by ring,
      show 1 - ((m + 1 : ℕ) : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) + 2 by ring]
      at eT
    rw [sub_self, mul_zero, mul_zero, zero_mul, zero_add, add_zero, colPoly_up, up_sub_down,
      up_sub_side, hE, hE, hE,
      show 1 - 2 * (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = 4 by push_cast; ring,
      show -2 * (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = 3 by push_cast; ring,
      show 1 - (m : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, h43] at eb
    have h3 : P.qz 3 - 1 ≠ 0 := fun h0 => h4 (by rw [h43, h0, mul_zero])
    rw [hd, add_zero] at hs
    generalize ((m + 1 : ℕ) : ℤ) = M at *
    have eT' : c * P.qz (M + 3) * P.qz (M + 1) =
        (1 - P.qz (2 * M + 3)) * P.qz M * P.qz (M + 2) := by
      field_simp at eT
      linear_combination -eT
    have eb' : C.out m * P.qz 2 * P.qz M = -P.qz (M + 3) := by
      apply mul_right_cancel₀ h3
      field_simp at eb
      linear_combination eb
    have ea : P.qz (M + 3) = -(a * P.qz 2 * P.qz M) := by
      have : a⁻¹ * (P.qz (M + 3) * P.qz (M + 1)) = -(P.qz 2 * P.qz M * P.qz (M + 1)) := by
        linear_combination P.qz (M + 3) * P.qz (M + 1) * hs - eT' + hK
      field_simp at this
      exact this
    refine ha' ?_
    apply (mul_eq_zero.1 (?_ : P.qz 2 * P.qz M * a' = 0)).resolve_left (mul_ne_zero h2 hqn')
    linear_combination eb' - ea - P.qz 2 * P.qz M * hsum
  · obtain ⟨s, -, hr, hE⟩ := P.exists_sign_of_shifted_eq_zero h
    have hs1 : s = 1 := by
      have := hE (-2 * ((m + 1 : ℕ) : ℤ))
      rw [hm1, show -2 * ((m + 1 : ℕ) : ℤ) - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = -1 by ring, qz_neg,
        qz_one] at this
      linear_combination this
    subst hs1
    have hE' : ∀ j, P.shifted j = P.qz (j + (2 * m + 1)) := fun j => by
      rw [hE, one_mul, show j - (-2 * ((m + 1 : ℕ) : ℤ) + 1) = j + (2 * m + 1) by push_cast; ring]
    refine ⟨?_, hE', fun j hj hjm hz => ?_⟩
    · rw [hr, one_mul, ← zpow_natCast,
        show -(-2 * ((m + 1 : ℕ) : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring]
    · rcases le_or_gt j (m + 1) with h' | h'
      · rcases Nat.lt_or_eq_of_le h' with h'' | rfl
        · exact C.qz_ne_zero h2 h1 hj (by omega) hz
        · exact hqn' hz
      · have key : P.shifted (1 - ((2 * m + 2 - j : ℕ) : ℤ)) = 0 := by
          rw [hE', show 1 - ((2 * m + 2 - j : ℕ) : ℤ) + (2 * m + 1) = j by omega, hz]
        rcases Nat.lt_or_eq_of_le (show 2 * m + 2 - j ≤ m by omega) with h'' | h''
        · exact (C.ne_zero_below h2 h1 (by omega) h'').2 key
        · exact hEm (by rw [h''] at key; exact key)

end Column

end TubaWenzl
