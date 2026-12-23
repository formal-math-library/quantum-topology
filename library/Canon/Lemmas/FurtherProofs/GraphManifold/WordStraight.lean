/-
Lines whose shifts are near those of a straight line.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordShifts
import Mathlib.Data.Int.LeastGreatest
import Mathlib.RingTheory.Int.Basic

/-!
# Recognising straight lines

A line of a reduced cyclic word of class `(p, q)`, `q ≠ 0`, is straight if `|q j - p l| < |q|` for
its shifts `(l, j)`: it never turns back, and the places of its horizontal steps are given by the
residues of the multiples of `p`.

## Main results

* `Words.IsLine.exists_isStraight`
-/

namespace FurtherProofs.GraphManifold.Words

variable {a : ℤ → ZMod 4}

/-- A line whose shifts are near those of a straight line does not turn back. -/
theorem IsReducedLine.eq_of_isLevel (hr : IsReducedLine a) (hw : IsWide a)
    (h0 : ∀ j, (0, j) ∈ shifts a → j = 0) {m n : ℤ} (hmn : m < n) (hm : IsLevel (a m))
    (hn : IsLevel (a n)) : a n = a m := by
  obtain ⟨d, rfl⟩ := Int.le.dest hmn.le
  induction d using Nat.strong_induction_on generalizing m with
  | _ d ih =>
  obtain ⟨k, hk, h1, h2⟩ := hw.exists_next m
  have h3 : a k = a m := by
    have key : ∀ d e : ZMod 4, IsLevel d → IsLevel e → e ≠ d + 2 → e = d := by
      unfold IsLevel
      decide
    refine key _ _ hm h1 fun h => ?_
    have h4 := hr.exists_turn hk h2 hm h fun j hj => by rw [h0 j hj]; decide
    have := h0 (lineY a k - lineY a m) ⟨m, k, hk, hm, h1, by rw [h4.1, sub_self]⟩
    omega
  rcases lt_trichotomy k (m + d) with h4 | rfl | h4
  · obtain ⟨d', hd'⟩ := Int.le.dest h4.le
    have := ih d' (by omega) h1 (by omega) (by rwa [hd'])
    rw [← hd', this, h3]
  · exact h3
  · exact absurd hn (h2 _ hmn h4)

/-- **A line whose shifts are near those of a straight line** is straight. -/
theorem IsLine.exists_isStraight {d : Fin 2 → ℤ} (ha : IsLine d a) (hw : IsWide a) (hd : d 1 ≠ 0)
    (h : ∀ l j, (l, j) ∈ shifts a → |d 1 * j - d 0 * l| < |d 1|) : ∃ v, IsStraight v a := by
  obtain ⟨hr, N, hN, hp, hy, hx⟩ := ha
  have hwalk := isWalk_line a
  -- the primitive direction
  obtain ⟨v0, v1, hv, e0, e1⟩ := Int.exists_gcd_one (m := d 0) (n := d 1)
    (Int.gcd_pos_iff.2 (Or.inr hd))
  set g : ℤ := (((d 0).gcd (d 1) : ℕ) : ℤ)
  have hg : 0 < g := by
    have : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    refine this.lt_of_ne fun h => hd ?_
    rw [e1, ← h, mul_zero]
  have hv1 : v1 ≠ 0 := fun h => hd (by rw [e1, h, zero_mul])
  have h : ∀ l j, (l, j) ∈ shifts a → |v1 * j - v0 * l| < |v1| := fun l j hlj => by
    have h1 := h l j hlj
    rw [e0, e1, show v1 * g * j - v0 * g * l = (v1 * j - v0 * l) * g by ring, abs_mul,
      abs_mul] at h1
    exact lt_of_mul_lt_mul_right h1 (abs_nonneg _)
  have h0 : ∀ j, (0, j) ∈ shifts a → j = 0 := fun j hj => by
    have h1 := h 0 j hj
    rw [mul_zero, sub_zero, abs_mul] at h1
    have h2 := abs_pos.2 hv1
    by_contra hj0
    have := le_mul_of_one_le_right h2.le (Int.one_le_abs hj0)
    omega
  refine ⟨![v0, v1], Int.isCoprime_iff_gcd_eq_one.2 hv, ?_⟩
  -- the horizontal steps
  have hlevel : ∀ n, IsLevel (a n) → a n = if 0 < v1 then 3 else 1 := by
    have heq : ∀ m n, IsLevel (a m) → IsLevel (a n) → a n = a m := fun m n hm hn => by
      rcases lt_trichotomy m n with h1 | rfl | h1
      · exact hr.eq_of_isLevel hw h0 h1 hm hn
      · rfl
      · exact (hr.eq_of_isLevel hw h0 h1 hn hm).symm
    have hx0 : lineX a 0 = 0 := rfl
    intro n hn
    have hstep : ∀ m, IsLevel (a m) ∧ a m = a n ∨ stepX (a m) = 0 := fun m => by
      by_cases hm : IsLevel (a m)
      · exact Or.inl ⟨hm, heq n m hn hm⟩
      · unfold IsLevel at hm
        refine Or.inr ?_
        revert hm
        generalize a m = d
        revert d
        decide
    rcases hn with hn | hn
    · have h2 : Antitone (lineX a) := antitone_int_of_succ_le fun m => by
        rw [hwalk.x_succ]
        rcases hstep m with h2 | h2
        · rw [h2.2, hn]
          exact (by omega : lineX a m + -1 ≤ lineX a m)
        · omega
      have h3 := h2 hN.le
      rw [hx0, hx, e1] at h3
      have h4 : v1 ≤ 0 := not_lt.1 fun h => (mul_pos h hg).not_ge h3
      rw [if_neg h4.not_gt, hn]
    · have h2 : Monotone (lineX a) := monotone_int_of_le_succ fun m => by
        rw [hwalk.x_succ]
        rcases hstep m with h2 | h2
        · rw [h2.2, hn]
          exact (by omega : lineX a m ≤ lineX a m + 1)
        · omega
      have h3 := h2 hN.le
      rw [hx0, hx, e1] at h3
      have h4 : 0 ≤ v1 := not_lt.1 fun h => (mul_neg_of_neg_of_pos h hg).not_ge h3
      rw [if_pos (h4.lt_of_ne hv1.symm), hn]
  have hs1 : v1.sign = 1 ∨ v1.sign = -1 := by
    rcases hv1.lt_or_gt with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have hcol : ∀ m n, IsLevel (a m) → IsLevel (a n) →
      column a n - column a m = lineX a n - lineX a m := fun m n hm hn => by
    have h1 := hlevel m hm
    have h2 := hlevel n hn
    split_ifs at h1 h2
    · rw [column_of_three h1, column_of_three h2]; ring
    · rw [column_of_one h1, column_of_one h2]
  -- the vertical steps
  have hvert : ∀ n, ¬ IsLevel (a n) → v0 ≠ 0 ∧ a n = if 0 < v0 then 2 else 0 := by
    intro n hn
    obtain ⟨m, hm, hm1, hm2⟩ := hw.exists_prev n
    obtain ⟨k, hk, hk1, hk2⟩ := hw.exists_next n
    have h1 : ∀ i, m < i → i < k → ¬ IsLevel (a i) := fun i hi hi' => by
      rcases lt_trichotomy i n with h | rfl | h
      exacts [hm2 i hi h, hn, hk2 i h hi']
    obtain ⟨h2, e, he, h3, h4⟩ := hr.run (by omega) h1
    have h5 := h _ _ ⟨m, k, by omega, hm1, hk1, rfl⟩
    rw [hcol m k hm1 hk1, h2, h4] at h5
    have h6 : lineX a (m + 1) = lineX a m + v1.sign ∧ lineY a (m + 1) = lineY a m := by
      have h7 := hlevel m hm1
      split_ifs at h7 with h8
      · rw [Int.sign_eq_one_of_pos h8]
        exact hwalk.of_three h7
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        exact hwalk.of_one h7
    rw [h6.1, h6.2, add_sub_cancel_left, add_sub_cancel_left] at h5
    rw [h3 n hm hk]
    have h7 : v1 * ((k - m - 1) * stepY e) - v0 * v1.sign =
        v1.sign * (|v1| * ((k - m - 1) * stepY e) - v0) := by
      linear_combination (-((k - m - 1) * stepY e)) * Int.sign_mul_abs v1
    have h8 : |v1.sign| = 1 := by rcases hs1 with h | h <;> rw [h] <;> rfl
    rw [h7, abs_mul, h8, one_mul, abs_lt] at h5
    have h9 : |v1| * 1 ≤ |v1| * (k - m - 1) := mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _)
    rcases he with rfl | rfl
    · rw [show stepY 0 = -1 from rfl, mul_neg_one, mul_neg] at h5
      have h10 : v0 < 0 := by omega
      exact ⟨h10.ne, by rw [if_neg h10.not_gt]⟩
    · rw [show stepY 2 = 1 from rfl, mul_one] at h5
      have h10 : 0 < v0 := by omega
      exact ⟨h10.ne', by rw [if_pos h10]⟩
  -- the residues
  have hN' : 0 < |v0| + |v1| := add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 hv1)
  set ρ : ℤ → ℤ := fun n => |v0| * n - (|v0| + |v1|) * (v0.sign * lineY a n) with hρ
  have hρ1 : ∀ n, IsLevel (a n) → ρ (n + 1) = ρ n + |v0| := fun n hn => by
    have h1 : lineY a (n + 1) = lineY a n := by
      rcases hn with h | h
      exacts [(hwalk.of_one h).2, (hwalk.of_three h).2]
    simp only [hρ, h1]
    ring
  have hρ2 : ∀ n, ¬ IsLevel (a n) → ρ (n + 1) = ρ n - |v1| := fun n hn => by
    obtain ⟨h1, h2⟩ := hvert n hn
    have h3 : v0.sign * lineY a (n + 1) = v0.sign * lineY a n + 1 := by
      split_ifs at h2 with h4
      · rw [(hwalk.of_two h2).2, Int.sign_eq_one_of_pos h4]
        ring
      · rw [(hwalk.of_zero h2).2, Int.sign_eq_neg_one_of_neg (by omega)]
        ring
    simp only [hρ, h3]
    ring
  have hsum : ∀ n, v1.sign * lineX a n + v0.sign * lineY a n = n := fun n => by
    have hstep : ∀ n, v1.sign * lineX a (n + 1) + v0.sign * lineY a (n + 1) =
        v1.sign * lineX a n + v0.sign * lineY a n + 1 := fun n => by
      by_cases hn : IsLevel (a n)
      · have h1 := hlevel n hn
        split_ifs at h1 with h2
        · rw [(hwalk.of_three h1).1, (hwalk.of_three h1).2, Int.sign_eq_one_of_pos h2]
          ring
        · rw [(hwalk.of_one h1).1, (hwalk.of_one h1).2,
            Int.sign_eq_neg_one_of_neg (by omega : v1 < 0)]
          ring
      · obtain ⟨h1, h2⟩ := hvert n hn
        split_ifs at h2 with h4
        · rw [(hwalk.of_two h2).1, (hwalk.of_two h2).2, Int.sign_eq_one_of_pos h4]
          ring
        · rw [(hwalk.of_zero h2).1, (hwalk.of_zero h2).2,
            Int.sign_eq_neg_one_of_neg (by omega : v0 < 0)]
          ring
    induction n using Int.induction_on with
    | zero => simp [lineX, lineY, primitive]
    | succ n ih => rw [hstep, ih]
    | pred n ih =>
      have := hstep (-n - 1)
      rw [sub_add_cancel, ih] at this
      omega
  have hρ3 : ∀ m n, IsLevel (a m) → IsLevel (a n) → |ρ n - ρ m| < |v1| := by
    have key : ∀ m n, IsLevel (a m) → IsLevel (a n) → m < n → |ρ n - ρ m| < |v1| := by
      intro m n hm hn hmn
      have h1 := h _ _ ⟨m, n, hmn, hm, hn, rfl⟩
      rw [hcol m n hm hn] at h1
      have h2 : ρ n - ρ m = -(v0.sign * v1.sign) *
          (v1 * (lineY a n - lineY a m) - v0 * (lineX a n - lineX a m)) := by
        have e0 := Int.sign_mul_self_eq_abs v0
        have e1 := Int.sign_mul_self_eq_abs v1
        simp only [hρ]
        linear_combination (-|v0|) * (hsum n - hsum m) -
          (v1.sign * (lineX a n - lineX a m)) * e0 + (v0.sign * (lineY a n - lineY a m)) * e1
      have h3 : |v0.sign * v1.sign| ≤ 1 := by
        rcases hs1 with h3 | h3 <;> rw [h3] <;> rcases Int.sign_trichotomy v0 with h4 | h4 | h4 <;>
          rw [h4] <;> decide
      rw [h2, abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans_lt h1
    intro m n hm hn
    rcases lt_trichotomy m n with h1 | rfl | h1
    · exact key m n hm hn h1
    · rw [sub_self, abs_zero]
      exact abs_pos.2 hv1
    · rw [abs_sub_comm]
      exact key n m hn hm h1
  obtain ⟨R, ⟨r, hr1, hr2⟩, hR⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ n, IsLevel (a n) ∧ ρ n = z) (by
      obtain ⟨n, -, hn, -⟩ := hw.exists_next 0
      refine ⟨ρ n - |v1|, ?_⟩
      rintro z ⟨m, hm, rfl⟩
      have := abs_lt.1 (hρ3 m n hm hn)
      omega) (by
      obtain ⟨n, -, hn, -⟩ := hw.exists_next 0
      exact ⟨_, n, hn, rfl⟩)
  have hlow : ∀ n, IsLevel (a n) → R ≤ ρ n ∧ ρ n < R + |v1| := fun n hn => by
    have h1 := abs_lt.1 (hρ3 r n hr1 hn)
    exact ⟨hR _ ⟨n, hn, rfl⟩, by omega⟩
  have hhigh : ∀ n, ¬ IsLevel (a n) → R + |v1| ≤ ρ n ∧ ρ n < R + (|v0| + |v1|) := fun n hn => by
    have hrun : ∀ (m : ℤ) (d : ℕ), (∀ i, m ≤ i → i < m + d → ¬ IsLevel (a i)) →
        ρ (m + d) = ρ m - d * |v1| := fun m d => by
      induction d with
      | zero => simp
      | succ d ih =>
        intro h1
        rw [Nat.cast_succ, ← add_assoc, hρ2 _ (h1 _ (by omega) (by push_cast; omega)),
          ih fun i hi hi' => h1 i hi (by push_cast; omega)]
        ring
    obtain ⟨m, hm, hm1, hm2⟩ := hw.exists_prev n
    obtain ⟨k, hk, hk1, hk2⟩ := hw.exists_next n
    obtain ⟨d, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt hm)
    obtain ⟨d', hd'⟩ := Int.le.dest hk.le
    have h1 := hrun (m + 1) d fun i hi hi' => hm2 i (by omega) hi'
    have h2 := hrun (m + 1 + d) d' fun i hi hi' => by
      rcases hi.lt_or_eq with h3 | rfl
      exacts [hk2 i h3 (by omega), hn]
    rw [hd'] at h2
    have h3 := hlow m hm1
    have h4 := hlow k hk1
    have h5 := hρ1 m hm1
    have h6 : 0 ≤ d * |v1| := by positivity
    have h7 : 1 * |v1| ≤ d' * |v1| := mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
    omega
  obtain ⟨m, s, hm⟩ := exists_mul_eq (v := ![v0, v1]) (Int.isCoprime_iff_gcd_eq_one.2 hv) (-R)
  refine ⟨m, fun n => ?_⟩
  have h1 : R ≤ ρ n ∧ ρ n < R + (|v0| + |v1|) := by
    by_cases hn : IsLevel (a n)
    · have := hlow n hn
      have := abs_nonneg v0
      omega
    · have := hhigh n hn
      have := abs_nonneg v1
      omega
  have h2 : |v0| * (n + m) % (|v0| + |v1|) = ρ n - R :=
    ((Int.ediv_emod_unique hN' (q := v0.sign * lineY a n + s)).2 ⟨by
      simp only [hρ]
      have hm : |v0| * m = -R + (|v0| + |v1|) * s := hm
      linarith, by omega, by omega⟩).2
  show a n = if |v0| * (n + m) % (|v0| + |v1|) < |v1| then if 0 < v1 then 3 else 1
    else if 0 < v0 then 2 else 0
  rw [h2]
  by_cases hn : IsLevel (a n)
  · rw [if_pos (by have := hlow n hn; omega), hlevel n hn]
  · rw [if_neg (by have := hhigh n hn; omega), (hvert n hn).2]

end FurtherProofs.GraphManifold.Words
