/-
Passages over straight lines.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordClasses
import Canon.Lemmas.FurtherProofs.GraphManifold.WordShifts

/-!
# Passages over straight lines

A line that never goes to the left is a graph over its columns.  A line passes over the straight
line that goes up by `p` while it goes to the right by `q` with the sign `σ` exactly when it has a
shift `(l, j)` with `|q| < σ (q j - p l)`.  So the directions without passages of one sign form a
convex cone.

## Main results

* `Words.exists_isGraph`: lines that never go to the left are graphs.
* `Words.IsWide.passes_ray_iff`, `Words.passes_up_iff`: passages over a straight line.
* `Words.IsLine.not_passes_ray`: the cone of the directions without passages of a sign.
* `Words.IsLine.exists_passes_ray`: lines of class zero.
-/

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {σ : ℤ}

/-! ### Graphs -/

/-- **A line that never goes to the left** is a graph. -/
theorem exists_isGraph (hr : IsReducedLine b) (hw : IsWide b) (h1 : ∀ n, b n ≠ 1) :
    ∃ c, IsGraph c b (lineX b) (lineY b) := by
  have hb := isWalk_line b
  have hmono : Monotone (lineX b) := monotone_int_of_le_succ fun n => by
    have key : ∀ d : ZMod 4, d ≠ 1 → 0 ≤ stepX d := by decide
    have := key _ (h1 n)
    rw [hb.x_succ]
    omega
  have hup : ∀ k : ℕ, ∃ n, (k : ℤ) ≤ lineX b n := fun k => by
    induction k with
    | zero => exact ⟨0, le_rfl⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, h2, -⟩ := hw.exists_next n
      have h3 := (hb.of_three (h2.resolve_left (h1 m))).1
      have h4 := hmono hm.le
      exact ⟨m + 1, by push_cast; omega⟩
  have hdown : ∀ k : ℕ, ∃ n, lineX b n ≤ -(k : ℤ) := fun k => by
    induction k with
    | zero => exact ⟨0, le_rfl⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm, h2, -⟩ := hw.exists_prev n
      have h3 := (hb.of_three (h2.resolve_left (h1 m))).1
      have h4 := hmono (Int.add_one_le_of_lt hm)
      exact ⟨m, by push_cast; omega⟩
  have hcol : ∀ k : ℤ, ∃ m, b m = 3 ∧ lineX b m + 1 = k := fun k => by
    obtain ⟨n', hn'⟩ := hup k.toNat
    obtain ⟨n, hn⟩ := hdown (-(k - 1)).toNat
    have h2 := Int.self_le_toNat k
    have h3 := Int.self_le_toNat (-(k - 1))
    have h4 : n ≤ n' := by
      by_contra h
      have := hmono (not_le.1 h).le
      omega
    obtain ⟨m, -, -, h5, h6⟩ := exists_three (a := b) h4 (by omega : lineX b n < k) (by omega)
    exact ⟨m, h5, by rw [← h6, column_of_three h5]⟩
  choose f hf hf' using hcol
  refine ⟨fun k => lineY b (f k), hb, hr, h1, fun m hm => ?_, fun k => ⟨_, hf k, hf' k⟩⟩
  have h2 := hf' (lineX b m + 1)
  congr 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h3 := hmono (Int.add_one_le_of_lt h)
    have h4 := (hb.of_three (hf (lineX b m + 1))).1
    omega
  · have h3 := hmono (Int.add_one_le_of_lt h)
    have h4 := (hb.of_three hm).1
    omega

section graph

variable {c : ℤ → ℤ} (h : IsGraph c b (lineX b) (lineY b))

include h

/-- The shifts of a graph. -/
theorem IsGraph.mem_shifts {l j : ℤ} :
    (l, j) ∈ shifts b ↔ 0 < l ∧ ∃ s, j = c (s + l) - c s := by
  have hb := h.isWalk
  constructor
  · rintro ⟨n, n', hn, h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have h1 := h1.resolve_left (h.ne_one n)
    have h2 := h2.resolve_left (h.ne_one n')
    have h4 := (hb.of_three h1).1
    have h5 := h.mono (Int.add_one_le_of_lt hn)
    rw [column_of_three h1, column_of_three h2, ← h.height n h1, ← h.height n' h2]
    exact ⟨by omega, lineX b n + 1, by congr 2; ring⟩
  · rintro ⟨hl, s, rfl⟩
    obtain ⟨n, h1, h2⟩ := h.exists_column s
    obtain ⟨n', h3, h4⟩ := h.exists_column (s + l)
    refine ⟨n, n', ?_, Or.inr h1, Or.inr h3, ?_⟩
    · by_contra hn
      have := h.mono (not_lt.1 hn)
      omega
    · rw [column_of_three h1, column_of_three h3, h2, h4, ← h.height n h1, ← h.height n' h3, h2, h4,
        add_sub_cancel_left]

/-- The heights of a periodic graph. -/
theorem IsGraph.periodic {N : ℤ} (hb : Function.Periodic b N) (k : ℤ) :
    c (k + lineX b N) = c k + lineY b N := by
  obtain ⟨m, h1, rfl⟩ := h.exists_column k
  have h2 := lineX_add_mul_period hb m 1
  have h3 := lineY_add_mul_period hb m 1
  rw [one_mul, one_mul] at h2 h3
  rw [h.height m h1, ← h3, ← h.height (m + N) (by rw [hb, h1]), h2]
  congr 1
  ring

end graph

/-- The heights of a periodic graph over several periods. -/
theorem add_mul_period {c : ℤ → ℤ} {p q : ℤ} (hc : ∀ s, c (s + q) = c s + p) (s k : ℤ) :
    c (s + k * q) = c s + k * p := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, hc, ih]; ring
  | pred k ih =>
    have := hc (s + (-k - 1) * q)
    rw [show s + (-k - 1) * q + q = s + -k * q by ring, ih] at this
    linarith

/-- A periodic graph does not everywhere rise faster than on the average. -/
theorem exists_average {c : ℤ → ℤ} {p q : ℤ} (hq : 0 < q) (hc : ∀ s, c (s + q) = c s + p)
    (σ l : ℤ) : ∃ s, σ * (q * (c (s + l) - c s)) ≤ σ * (p * l) := by
  by_contra h
  push Not at h
  have key : ∀ k : ℕ, k * (σ * (p * l) + 1) ≤ σ * (q * (c (k * l) - c 0)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k * l)
      push_cast
      rw [add_mul (k : ℤ), one_mul]
      rw [add_mul (k : ℤ), one_mul]
      linarith
  have h1 := key q.toNat
  have h2 := add_mul_period hc 0 l
  rw [Int.toNat_of_nonneg hq.le, mul_comm q l, ← zero_add (l * q), h2] at h1
  nlinarith

/-! ### Straight lines -/

section ray

variable {v : Fin 2 → ℤ}

/-- The shifts of a straight line. -/
theorem shifts_ray (hv : v ≠ 0) {l j : ℤ} (h : (l, j) ∈ shifts (ray v)) :
    |v 1 * j - v 0 * l| < |v 1| ∧ 0 < v 1 * l := by
  obtain ⟨n, n', hn, h1, h2, h3⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
  have hN := period_pos hv
  have hlevel : ∀ n, IsLevel (ray v n) → |v 0| * n % (|v 0| + |v 1|) < |v 1| ∧
      column (ray v) n = lineX (ray v) n + if 0 < v 1 then 1 else 0 := fun n h => by
    have h4 : |v 0| * n % (|v 0| + |v 1|) < |v 1| := by
      by_contra h4
      rw [ray, if_neg h4] at h
      revert h
      unfold IsLevel
      split_ifs <;> decide
    refine ⟨h4, ?_⟩
    split_ifs with h5
    · exact column_of_three (by rw [ray, if_pos h4, if_pos h5])
    · rw [add_zero]
      exact column_of_one (by rw [ray, if_pos h4, if_neg h5])
  obtain ⟨r1, c1⟩ := hlevel n h1
  obtain ⟨r2, c2⟩ := hlevel n' h2
  have r1' := Int.emod_nonneg (|v 0| * n) hN.ne'
  have r2' := Int.emod_nonneg (|v 0| * n') hN.ne'
  have d1 := Int.mul_ediv_add_emod (|v 0| * n) (|v 0| + |v 1|)
  have d2 := Int.mul_ediv_add_emod (|v 0| * n') (|v 0| + |v 1|)
  rw [c1, c2, lineX_ray hv, lineX_ray hv, lineY_ray hv, lineY_ray hv]
  set t := |v 0| * n / (|v 0| + |v 1|)
  set t' := |v 0| * n' / (|v 0| + |v 1|)
  set r := |v 0| * n % (|v 0| + |v 1|)
  set r' := |v 0| * n' % (|v 0| + |v 1|)
  have e1 : |v 1| * (t' - t) = |v 0| * (n' - t' - (n - t)) - (r' - r) := by linarith
  have h0 := abs_nonneg (v 0)
  have hH : 0 < n' - t' - (n - t) := by
    by_contra hH
    have h4 : |v 0| * (n' - t' - (n - t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.1 hH)
    have h5 : |v 1| * 1 ≤ |v 1| * (t' - t) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h1 : v 1 ≠ 0 := fun h => by
    have := abs_eq_zero.2 h
    omega
  have s1 : v 1 = (v 1).sign * |v 1| := (Int.sign_mul_abs _).symm
  have s1' : (v 1).sign = 1 ∨ (v 1).sign = -1 := by
    rcases h1.lt_or_gt with h | h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  have s0 : v 0 = (v 0).sign * |v 0| := (Int.sign_mul_abs _).symm
  have s0' : (v 0).sign = 1 ∨ (v 0).sign = -1 ∨ (v 0).sign = 0 := by
    rcases lt_trichotomy (v 0) 0 with h | h | h
    · exact Or.inr (Or.inl (Int.sign_eq_neg_one_of_neg h))
    · exact Or.inr (Or.inr (Int.sign_eq_zero_iff_zero.2 h))
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  constructor
  · have e2 : v 1 * ((v 0).sign * t' - (v 0).sign * t) - v 0 * ((v 1).sign * (n' - t') +
        (if 0 < v 1 then 1 else 0) - ((v 1).sign * (n - t) + if 0 < v 1 then 1 else 0)) =
        (v 1).sign * (v 0).sign * (r - r') := by
      linear_combination ((v 0).sign * (t' - t)) * s1 - ((v 1).sign * (n' - t' - (n - t))) * s0 +
        ((v 1).sign * (v 0).sign) * e1
    rw [e2, abs_lt]
    rcases s1' with s1' | s1' <;> rcases s0' with s0' | s0' | s0' <;> rw [s1', s0'] <;>
      constructor <;> omega
  · have e2 : v 1 * ((v 1).sign * (n' - t') + (if 0 < v 1 then 1 else 0) -
        ((v 1).sign * (n - t) + if 0 < v 1 then 1 else 0)) = |v 1| * (n' - t' - (n - t)) := by
      have : (v 1).sign * (v 1).sign = 1 := by rcases s1' with s1' | s1' <;> rw [s1'] <;> rfl
      linear_combination ((v 1).sign * (n' - t' - (n - t))) * s1 +
        (|v 1| * (n' - t' - (n - t))) * this
    rw [e2]
    exact mul_pos (abs_pos.2 h1) hH

/-- Straight lines that are not vertical change the column again and again. -/
theorem isWide_ray (h : v 1 ≠ 0) : IsWide (ray v) := by
  obtain ⟨-, N, hN, hr, -⟩ := isLine_ray (v := v) fun e => h (by rw [e]; rfl)
  refine isWide_of_periodic hN hr (m := 0) ?_
  rw [ray, mul_zero, Int.zero_emod, if_pos (abs_pos.2 h)]
  unfold IsLevel
  split_ifs <;> decide

/-- **Passages over a straight line** to the right. -/
theorem IsWide.passes_ray_iff_of_pos (hw : IsWide a) (hr : IsReducedLine a) (hv : 0 < v 1)
    (hσ : σ = 1 ∨ σ = -1) :
    Passes σ a (ray v) ↔ ∃ l j, (l, j) ∈ shifts a ∧ v 1 < σ * (v 1 * j - v 0 * l) := by
  have hv0 : v ≠ 0 := fun e => hv.ne' (by rw [e]; rfl)
  have hone : ∀ n, ray v n ≠ 1 := fun n => by
    rcases ray_cases v n with h | h <;> rw [h]
    · rw [if_pos hv]; decide
    · split_ifs <;> decide
  obtain ⟨c, hc⟩ := exists_isGraph (isReducedLine_ray v) (isWide_ray hv.ne') hone
  obtain ⟨-, N, hN, hper, h0, h1⟩ := isLine_ray hv0
  have hc' := hc.periodic hper
  rw [h0, h1] at hc'
  have hlt : ∀ s l, |v 1 * (c (s + l) - c s) - v 0 * l| < v 1 := fun s l => by
    have key : ∀ s l, 0 < l → |v 1 * (c (s + l) - c s) - v 0 * l| < v 1 := fun s l hl => by
      have := (shifts_ray hv0 (hc.mem_shifts.2 ⟨hl, s, rfl⟩)).1
      rwa [abs_of_pos hv] at this
    rcases lt_trichotomy l 0 with h | rfl | h
    · have := key (s + l) (-l) (by omega)
      rw [add_neg_cancel_right] at this
      rw [← abs_neg]
      convert this using 2
      ring
    · simpa
    · exact key s l h
  rw [hc.passes_iff_shifts hσ hr hw]
  refine exists_congr fun l => exists_congr fun j => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨s, hs⟩
    have h2 := abs_lt.1 (hlt s l)
    have h3 := mul_le_mul_of_nonneg_left hs hv.le
    rcases hσ with rfl | rfl <;> linarith
  · obtain ⟨s, hs⟩ := exists_average hv hc' σ l
    refine ⟨s, ?_⟩
    have h2 : v 1 * (σ * (c (s + l) - c s) + 1) < v 1 * (σ * j) := by linarith
    have := lt_of_mul_lt_mul_left h2 hv.le
    omega

/-- The sides of a vertical line. -/
theorem isSide_up (hb : ∀ n, b n = 2) (x₀ : ℤ) :
    IsSide (-1) (fun x _ f => if x < x₀ ∨ x = x₀ ∧ f = 1 then 1 else
      if x₀ < x ∨ x = x₀ ∧ f = 3 then -1 else 0) b (fun _ => x₀) id where
  isWalk := ⟨fun n => by rw [hb]; exact (add_zero _).symm, fun n => by rw [hb]; rfl⟩
  step x y f := by
    have e : (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 3 ∧ (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 3 ∧
      (1 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 1 := by decide
    rcases direction_cases f with rfl | rfl | rfl | rfl
    · rw [show stepX 0 = 0 from rfl, add_zero, show (0 : ZMod 4) + 2 = 2 from rfl]
      simp [e]
    · rw [show stepX 1 = -1 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl]
      simp only [e, and_true, and_false, or_false]
      split_ifs <;> omega
    · rw [show stepX 2 = 0 from rfl, add_zero, show (2 : ZMod 4) + 2 = 0 from rfl]
      simp [e]
    · rw [show stepX 3 = 1 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl]
      simp only [e, and_true, and_false, or_false]
      split_ifs <;> omega
  eq m f := by
    rw [hb, hb]
    simp only [lt_self_iff_false, true_and, false_or]
    revert f
    decide
  exists_eq {x y f g} h := by
    refine ⟨y, ?_, rfl⟩
    by_contra hx
    have hx' : x ≠ x₀ := fun e => hx e.symm
    simp [hx'] at h

/-- A passage over a vertical line leads to another column. -/
theorem IsPassage.exists_shift {e : ZMod 4} (he : e = 0 ∨ e = 2) (hb : ∀ n, b n = e)
    (hr : IsReducedLine a) (hσ : σ = 1 ∨ σ = -1) {n m : ℤ} {T : ℕ} (h : IsPassage σ a b n m T) :
    ∃ l j, (l, j) ∈ shifts a ∧ σ * stepY e * l < 0 := by
  have ha := isWalk_line a
  have h1 := h.start
  have h2 := h.finish
  rw [hb] at h1 h2
  have h3 : IsLevel (a n) ∧ a (n + T + 1) = a n ∧ σ * stepY e * stepX (a n) < 0 := by
    rcases T with - | T
    · rw [Nat.cast_zero, add_zero] at h2 ⊢
      generalize a (n + 1) = q at h1 h2 ⊢
      generalize a n = p at h1 h2 ⊢
      unfold IsLevel
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> revert p q <;> decide
    · have h4 := h.eq 0 T.succ_pos
      have h5 := h.eq T T.lt_succ_self
      rw [hb, Nat.cast_zero, add_zero] at h4
      rw [hb] at h5
      rw [h4] at h1
      rw [show n + ((T + 1 : ℕ) : ℤ) = n + 1 + T by push_cast; ring] at h2 ⊢
      rw [h5] at h2
      generalize a (n + 1 + T + 1) = q at h2 ⊢
      generalize a n = p at h1 ⊢
      unfold IsLevel
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> revert p q <;> decide
  obtain ⟨h3, h4, h5⟩ := h3
  have h6 := (hr.run (m := n) (n := n + T + 1) (by omega) fun i hi hi' => by
    obtain ⟨t, rfl⟩ := Int.le.dest (Int.add_one_le_of_lt hi)
    rw [h.eq t (by omega), hb]
    unfold IsLevel
    rcases he with rfl | rfl <;> decide).1
  refine ⟨_, _, ⟨n, n + T + 1, by omega, h3, by rwa [h4], rfl⟩, ?_⟩
  convert h5 using 2
  rcases h3 with h3 | h3
  · rw [column_of_one h3, column_of_one (h4.trans h3), h6, (ha.of_one h3).1, h3]
    exact sub_sub_cancel_left _ _
  · rw [column_of_three h3, column_of_three (h4.trans h3), h6, (ha.of_three h3).1, h3]
    exact (by ring : lineX a n + 1 + 1 - (lineX a n + 1) = 1)

/-- **Passages over a vertical line.** -/
theorem passes_up_iff (hb : ∀ n, b n = 2) (hr : IsReducedLine a) (hσ : σ = 1 ∨ σ = -1) :
    Passes σ a b ↔ ∃ l j, (l, j) ∈ shifts a ∧ σ * l < 0 := by
  constructor
  · rintro (⟨n, m, T, h⟩ | ⟨n, m, T, h⟩)
    · obtain ⟨l, j, h1, h2⟩ := h.exists_shift (Or.inr rfl) hb hr hσ
      exact ⟨l, j, h1, by rwa [show stepY 2 = 1 from rfl, mul_one] at h2⟩
    · obtain ⟨l, j, h1, h2⟩ := h.exists_shift (Or.inl rfl)
        (fun n => by rw [backwards, hb]; rfl) hr (by omega)
      exact ⟨l, j, h1, by rwa [show stepY 0 = -1 from rfl, mul_neg_one, neg_neg] at h2⟩
  · rintro ⟨l, j, ⟨n, n', hn, h1, h2, h3⟩, h4⟩
    have h5 := (Prod.mk.inj h3).1
    have h6 : ∀ x₀ n, IsLevel (a n) → (if lineX a n < x₀ ∨ lineX a n = x₀ ∧ a n = 1 then 1 else
        if x₀ < lineX a n ∨ lineX a n = x₀ ∧ a n = 3 then -1 else 0 : ℤ) =
          if column a n ≤ x₀ then 1 else -1 := fun x₀ n h => by
      have e : (1 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 1 := by decide
      rcases h with h | h
      · rw [column_of_one h, h]
        simp only [e, and_true, and_false, or_false]
        split_ifs <;> omega
      · rw [column_of_three h, h]
        simp only [e, and_true, and_false, or_false]
        split_ifs <;> omega
    obtain ⟨x₀, h7, h8⟩ : ∃ x₀, (if column a n ≤ x₀ then 1 else -1 : ℤ) = -1 * σ ∧
        (if column a n' ≤ x₀ then 1 else -1 : ℤ) = -(-1 * σ) := by
      rcases hσ with rfl | rfl
      · exact ⟨column a n - 1, by split_ifs <;> omega, by split_ifs <;> omega⟩
      · exact ⟨column a n, by split_ifs <;> omega, by split_ifs <;> omega⟩
    refine (isSide_up hb x₀).passes hσ (Or.inr rfl) (fun x y f => by split_ifs <;> simp)
      (isWalk_line a) hr (fun n => ?_) hn ((h6 x₀ n h1).trans h7) ((h6 x₀ n' h2).trans h8)
    rw [hb, hb]
    decide

/-- **Passages over a straight line.** -/
theorem IsWide.passes_ray_iff (hw : IsWide a) (hr : IsReducedLine a) (hv : IsCoprime (v 0) (v 1))
    (hσ : σ = 1 ∨ σ = -1) :
    Passes σ a (ray v) ↔ ∃ l j, (l, j) ∈ shifts a ∧ |v 1| < σ * (v 1 * j - v 0 * l) := by
  have hneg : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) → IsCoprime ((-v) 0) ((-v) 1) :=
    fun h => h.neg_neg
  have hup : ∀ {v : Fin 2 → ℤ} {σ : ℤ}, σ = 1 ∨ σ = -1 → v 1 = 0 → v 0 = 1 →
      (Passes σ a (ray v) ↔ ∃ l j, (l, j) ∈ shifts a ∧ |v 1| < σ * (v 1 * j - v 0 * l)) :=
    fun {v σ} hσ h1 h0 => by
      rw [passes_up_iff (fun n => by simp [ray, h1, h0]) hr hσ, h1, h0, abs_zero]
      refine exists_congr fun l => exists_congr fun j => and_congr_right fun _ => ?_
      rw [zero_mul, zero_sub, one_mul, mul_neg, Left.neg_pos_iff]
  rcases lt_trichotomy (v 1) 0 with h | h | h
  · rw [← neg_neg v, passes_ray_neg (hneg hv) hσ, hw.passes_ray_iff_of_pos hr (by simpa) (by omega),
      neg_neg, abs_of_neg h]
    refine exists_congr fun l => exists_congr fun j => and_congr_right fun _ => ?_
    rw [Pi.neg_apply, Pi.neg_apply,
      show -σ * (-v 1 * j - -v 0 * l) = σ * (v 1 * j - v 0 * l) by ring]
  · have h0 : v 0 = 1 ∨ v 0 = -1 := by
      rw [h, isCoprime_zero_right] at hv
      exact Int.isUnit_iff.1 hv
    rcases h0 with h0 | h0
    · exact hup hσ h h0
    · rw [← neg_neg v, passes_ray_neg (hneg hv) hσ, hup (by omega) (by simp [h]) (by simp [h0]),
        neg_neg]
      refine exists_congr fun l => exists_congr fun j => and_congr_right fun _ => ?_
      rw [Pi.neg_apply, Pi.neg_apply, abs_neg,
        show -σ * (-v 1 * j - -v 0 * l) = σ * (v 1 * j - v 0 * l) by ring]
  · rw [hw.passes_ray_iff_of_pos hr h hσ, abs_of_pos h]

/-- Straight lines pass over each other with the sign of their directions only. -/
theorem pos_of_passes_ray {w : Fin 2 → ℤ} (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1))
    (hσ : σ = 1 ∨ σ = -1) (h : Passes σ (ray v) (ray w)) : 0 < σ * (v 0 * w 1 - v 1 * w 0) := by
  have key : ∀ {v w : Fin 2 → ℤ} {σ : ℤ}, IsCoprime (v 0) (v 1) → IsCoprime (w 0) (w 1) →
      σ = 1 ∨ σ = -1 → v 1 ≠ 0 → Passes σ (ray v) (ray w) → 0 < σ * (v 0 * w 1 - v 1 * w 0) := by
    intro v w σ hv hw hσ h1 h
    obtain ⟨l, j, h2, h3⟩ :=
      ((isWide_ray h1).passes_ray_iff (isReducedLine_ray v) hw hσ).1 h
    obtain ⟨h4, h5⟩ := shifts_ray (ne_zero_of_isCoprime hv) h2
    have h6 : |σ * (w 1 * (v 1 * j - v 0 * l))| ≤ |w 1| * |v 1| := by
      rw [abs_mul, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> rfl, one_mul]
      exact mul_le_mul_of_nonneg_left h4.le (abs_nonneg _)
    rw [abs_le] at h6
    rcases h1.lt_or_gt with h1 | h1
    · have h7 : l < 0 := neg_of_mul_pos_right h5 h1.le
      have h8 := mul_lt_mul_of_neg_left h3 h1
      rw [abs_of_neg h1] at h6
      refine pos_of_mul_neg_right (b := σ * (v 0 * w 1 - v 1 * w 0)) (a := l) ?_ h7.le
      linarith
    · have h7 : 0 < l := pos_of_mul_pos_right h5 h1.le
      have h8 := mul_lt_mul_of_pos_left h3 h1
      rw [abs_of_pos h1] at h6
      refine pos_of_mul_pos_right (b := σ * (v 0 * w 1 - v 1 * w 0)) (a := l) ?_ h7.le
      linarith
  by_cases h1 : v 1 = 0
  · by_cases h2 : w 1 = 0
    · have h3 : ∀ l j, (l, j) ∉ shifts (ray v) := by
        rintro l j ⟨n, -, -, h3, -⟩
        revert h3
        rw [ray, if_neg (by rw [h1, abs_zero]; exact (Int.emod_nonneg _ (by
          have := period_pos (ne_zero_of_isCoprime hv)
          rw [h1, abs_zero] at this
          exact this.ne')).not_gt)]
        unfold IsLevel
        split_ifs <;> decide
      have h4 : ∀ n, ray w n = if 0 < w 0 then 2 else 0 := fun n => by
        rw [ray, if_neg (by rw [h2, abs_zero]; exact (Int.emod_nonneg _ (by
          have := period_pos (ne_zero_of_isCoprime hw)
          rw [h2, abs_zero] at this
          exact this.ne')).not_gt)]
      exfalso
      rcases h with ⟨n, m, T, h⟩ | ⟨n, m, T, h⟩
      · obtain ⟨l, j, h5, -⟩ := h.exists_shift (by split_ifs <;> simp) h4 (isReducedLine_ray v) hσ
        exact h3 l j h5
      · obtain ⟨l, j, h5, -⟩ := h.exists_shift (e := (if 0 < w 0 then 2 else 0) + 2)
          (by split_ifs <;> decide) (fun n => by rw [backwards, h4]) (isReducedLine_ray v)
          (by omega)
        exact h3 l j h5
    · have := key hw hv (by omega) h2 ((passes_symm hσ).1 h)
      linarith
  · exact key hv hw hσ h1 h

/-- If the shifts to one side are bounded, two of them over the same columns have heights that
differ by two. -/
theorem IsWide.exists_pair (hw : IsWide a) (hr : IsReducedLine a) {ε B : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hB : ∀ l j, (l, j) ∈ shifts a → ε * l ≤ B) (h : ∃ l j, (l, j) ∈ shifts a ∧ 0 < ε * l)
    (h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1) :
    ∃ l j, 0 < ε * l ∧ (l, j) ∈ shifts a ∧ (l, j + 2) ∈ shifts a := by
  have key : ∀ {a : ℤ → ZMod 4}, IsWide a → IsReducedLine a → (∀ l j, (l, j) ∈ shifts a → l ≤ B) →
      (∃ l j, (l, j) ∈ shifts a ∧ 0 < l) → (∀ j, (0, j) ∈ shifts a → |j| ≤ 1) →
      ∃ l j, 0 < l ∧ (l, j) ∈ shifts a ∧ (l, j + 2) ∈ shifts a := by
    rintro a hw hr hB ⟨l, j, h, hl⟩ h0
    obtain ⟨L, ⟨j', hj'⟩, hL⟩ := Int.exists_greatest_of_bdd (P := fun l => ∃ j, (l, j) ∈ shifts a)
      ⟨B, fun l ⟨j, hj⟩ => hB l j hj⟩ ⟨l, j, h⟩
    have hL' : 0 < L := hl.trans_le (hL l ⟨j, h⟩)
    obtain ⟨j, hj⟩ := exists_pair_of_max hr hw hL' hj' (fun l j h => hL l ⟨j, h⟩) h0
    exact ⟨L, j, hL', hj⟩
  rcases hε with rfl | rfl
  · simp only [one_mul] at hB h ⊢
    exact key hw hr hB h h0
  · have e : ∀ n, IsLevel ((-a) n) ↔ IsLevel (a n) := fun n => isLevel_neg
    have hw' : IsWide (-a) := fun n => by
      simpa only [e] using hw n
    have hr' : IsReducedLine (-a) := fun n h => hr n (by
      have key : ∀ d e : ZMod 4, -d = -e + 2 → d = e + 2 := by decide
      exact key _ _ h)
    obtain ⟨l, j, h1, h2, h3⟩ := key hw' hr' (fun l j h => by
      have := hB _ _ (mem_shifts_neg.1 h)
      linarith) (by
      obtain ⟨l, j, h1, h2⟩ := h
      exact ⟨-l, j, mem_shifts_neg.2 (by rwa [neg_neg]), by linarith⟩) fun j h =>
        h0 j (by simpa using mem_shifts_neg.1 h)
    exact ⟨-l, j, by linarith, mem_shifts_neg.1 h2, mem_shifts_neg.1 h3⟩

/-- **The directions without passages of one sign** form a convex cone. -/
theorem IsLine.not_passes_ray {d w x : Fin 2 → ℤ} (ha : IsLine d a) (hv : IsCoprime (v 0) (v 1))
    (hw : IsCoprime (w 0) (w 1)) (hx : IsCoprime (x 0) (x 1)) {k m n : ℤ} (hk : 0 < k) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (h : k • x = m • v + n • w) (hσ : σ = 1 ∨ σ = -1) (h1 : ¬ Passes σ a (ray v))
    (h2 : ¬ Passes σ a (ray w)) : ¬ Passes σ a (ray x) := by
  have e0 : k * x 0 = m * v 0 + n * w 0 := congrFun h 0
  have e1 : k * x 1 = m * v 1 + n * w 1 := congrFun h 1
  intro h3
  rcases ha.isWide_or with haw | ⟨u, -, hu⟩
  swap
  · -- a straight line
    rw [hu.passes_iff] at h1 h2 h3
    have h4 := pos_of_passes_ray hu.1 hx hσ h3
    have h5 : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) → ¬ Passes σ (ray u) (ray v) →
        σ * (u 0 * v 1 - u 1 * v 0) ≤ 0 := fun hv h => not_lt.1 fun h' =>
      h ((isLine_ray (ne_zero_of_isCoprime hu.1)).passes_of_pos
        (isLine_ray (ne_zero_of_isCoprime hv)) hσ h')
    have h6 := mul_nonpos_of_nonneg_of_nonpos hm (h5 hv h1)
    have h7 := mul_nonpos_of_nonneg_of_nonpos hn (h5 hw h2)
    have h8 := mul_pos hk h4
    have h9 : k * (σ * (u 0 * x 1 - u 1 * x 0)) = m * (σ * (u 0 * v 1 - u 1 * v 0)) +
        n * (σ * (u 0 * w 1 - u 1 * w 0)) := by
      linear_combination σ * u 0 * e1 - σ * u 1 * e0
    omega
  have har := ha.1
  rw [haw.passes_ray_iff har hv hσ] at h1
  rw [haw.passes_ray_iff har hw hσ] at h2
  rw [haw.passes_ray_iff har hx hσ] at h3
  push Not at h1 h2
  obtain ⟨l, j, hlj, h3⟩ := h3
  have key : ∀ {v w : Fin 2 → ℤ} {m n : ℤ}, 0 ≤ m → 0 ≤ n → k * x 0 = m * v 0 + n * w 0 →
      k * x 1 = m * v 1 + n * w 1 →
      (∀ l j, (l, j) ∈ shifts a → σ * (v 1 * j - v 0 * l) ≤ |v 1|) →
      (∀ l j, (l, j) ∈ shifts a → σ * (w 1 * j - w 0 * l) ≤ |w 1|) → 0 < v 1 → ¬ w 1 < 0 := by
    intro v w m n hm hn e0 e1 h1 h2 hv1 hw1
    rw [abs_of_pos hv1] at h1
    rw [abs_of_neg hw1] at h2
    have h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1 := fun j hj => by
      have h4 := h1 0 j hj
      have h5 := h2 0 j hj
      rw [mul_zero, sub_zero] at h4 h5
      have h6 : σ * j ≤ 1 := le_of_mul_le_mul_left (by linarith) hv1
      have h7 : -(σ * j) ≤ 1 := le_of_mul_le_mul_left (by linarith) (neg_pos.2 hw1)
      rw [abs_le]
      rcases hσ with rfl | rfl <;> omega
    have hvw : 0 < v 1 * -w 1 := mul_pos hv1 (neg_pos.2 hw1)
    have hB : ∀ l j, (l, j) ∈ shifts a → -σ * (v 1 * w 0 - v 0 * w 1) * l ≤ 2 * (v 1 * -w 1) :=
      fun l j hj => by
        have h4 := mul_le_mul_of_nonneg_left (h1 l j hj) (neg_pos.2 hw1).le
        have h5 := mul_le_mul_of_nonneg_left (h2 l j hj) hv1.le
        linarith
    -- there are no passages over the vertical line between the two directions
    have hV : -σ * (v 1 * w 0 - v 0 * w 1) * l ≤ 0 := by
      by_contra hl
      rw [not_le] at hl
      obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          0 < ε * (-σ * (v 1 * w 0 - v 0 * w 1)) := by
        rcases (left_ne_zero_of_mul hl.ne').lt_or_gt with h | h
        · exact ⟨-1, Or.inr rfl, by omega⟩
        · exact ⟨1, Or.inl rfl, by omega⟩
      have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
      have e2 : ∀ l, -σ * (v 1 * w 0 - v 0 * w 1) * l =
          ε * (-σ * (v 1 * w 0 - v 0 * w 1)) * (ε * l) := fun l => by
        linear_combination (-(-σ * (v 1 * w 0 - v 0 * w 1) * l)) * hεε
      obtain ⟨l', j', h4, h5, h6⟩ := haw.exists_pair har hε (B := 2 * (v 1 * -w 1))
        (fun l j hj => by
          rcases le_or_gt (ε * l) 0 with h | h
          · omega
          · have h5 := hB l j hj
            rw [e2] at h5
            exact (le_mul_of_one_le_left h.le hε').trans h5) ⟨l, j, hlj, by
              rw [e2] at hl
              exact pos_of_mul_pos_right hl hε'.le⟩ h0
      have h7 := mul_pos hε' h4
      rw [← e2] at h7
      have f1 := mul_le_mul_of_nonneg_left (h1 _ _ h5) (neg_pos.2 hw1).le
      have f2 := mul_le_mul_of_nonneg_left (h1 _ _ h6) (neg_pos.2 hw1).le
      have f3 := mul_le_mul_of_nonneg_left (h2 _ _ h5) hv1.le
      have f4 := mul_le_mul_of_nonneg_left (h2 _ _ h6) hv1.le
      rcases hσ with rfl | rfl <;> linarith
    rcases le_or_gt 0 (x 1) with hx1 | hx1
    · rw [abs_of_nonneg hx1] at h3
      have f1 := mul_lt_mul_of_pos_left h3 (mul_pos hv1 hk)
      have f2 := mul_le_mul_of_nonneg_left (h1 _ _ hlj) (mul_nonneg hk.le hx1)
      have f3 := mul_nonpos_of_nonneg_of_nonpos hn hV
      have f4 : v 1 * k * (σ * (x 1 * j - x 0 * l)) = k * x 1 * (σ * (v 1 * j - v 0 * l)) +
          n * (-σ * (v 1 * w 0 - v 0 * w 1) * l) := by
        linear_combination (-v 1 * σ * l) * e0 + (σ * v 0 * l) * e1
      linarith
    · rw [abs_of_neg hx1] at h3
      have f1 := mul_lt_mul_of_pos_left h3 (mul_pos (neg_pos.2 hw1) hk)
      have f2 := mul_le_mul_of_nonneg_left (h2 _ _ hlj) (mul_nonneg hk.le (neg_pos.2 hx1).le)
      have f3 := mul_nonpos_of_nonneg_of_nonpos hm hV
      have f4 : -w 1 * k * (σ * (x 1 * j - x 0 * l)) = k * -x 1 * (σ * (w 1 * j - w 0 * l)) +
          m * (-σ * (v 1 * w 0 - v 0 * w 1) * l) := by
        linear_combination (w 1 * σ * l) * e0 - (σ * w 0 * l) * e1
      linarith
  have h4 := key hm hn e0 e1 h1 h2
  have h5 := key hn hm (by rw [e0, add_comm]) (by rw [e1, add_comm]) h2 h1
  have h6 : k * |x 1| = m * |v 1| + n * |w 1| := by
    have h7 : 0 ≤ v 1 ∧ 0 ≤ w 1 ∨ v 1 ≤ 0 ∧ w 1 ≤ 0 := by omega
    rw [← abs_of_pos hk, ← abs_mul, e1, (abs_add_eq_add_abs_iff _ _).2 ?_, abs_mul,
      abs_mul, abs_of_nonneg hm, abs_of_nonneg hn]
    exact h7.imp (fun h => ⟨mul_nonneg hm h.1, mul_nonneg hn h.2⟩) fun h =>
      ⟨mul_nonpos_of_nonneg_of_nonpos hm h.1, mul_nonpos_of_nonneg_of_nonpos hn h.2⟩
  have f1 := mul_le_mul_of_nonneg_left (h1 l j hlj) hm
  have f2 := mul_le_mul_of_nonneg_left (h2 l j hlj) hn
  have f3 := mul_lt_mul_of_pos_left h3 hk
  have f4 : k * (σ * (x 1 * j - x 0 * l)) = m * (σ * (v 1 * j - v 0 * l)) +
      n * (σ * (w 1 * j - w 0 * l)) := by
    linear_combination (σ * j) * e1 - (σ * l) * e0
  linarith

/-- Lines of class zero change the column. -/
theorem IsLine.isWide_of_zero (ha : IsLine 0 a) : IsWide a := by
  refine ha.isWide_or.resolve_right ?_
  rintro ⟨u, -, hu⟩
  obtain ⟨k, hk, h⟩ := hu.exists_eq_smul ha
  exact ne_zero_of_isCoprime hu.1 ((smul_eq_zero.1 h.symm).resolve_left hk.ne')

/-- **A line of class zero** that does not turn round a corner passes over one of two straight lines
with different slopes. -/
theorem IsLine.exists_passes_ray {w : Fin 2 → ℤ} (ha : IsLine 0 a) (h : ¬ IsTurning a)
    (hv : IsCoprime (v 0) (v 1)) (hw : IsCoprime (w 0) (w 1)) (hvw : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (Passes σ a (ray v) ∨ Passes σ a (ray w)) := by
  by_contra hno
  push Not at hno
  have hneg : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) → IsCoprime ((-v) 0) ((-v) 1) :=
    fun h => h.neg_neg
  -- no passages in any direction
  have hall : ∀ {x : Fin 2 → ℤ}, IsCoprime (x 0) (x 1) → ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 →
      ¬ Passes σ a (ray x) := by
    intro x hx σ hσ
    have hsign : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) →
        (∀ {σ : ℤ}, σ = 1 ∨ σ = -1 → ¬ Passes σ a (ray v)) → ∀ m : ℤ, ∃ v' : Fin 2 → ℤ,
          IsCoprime (v' 0) (v' 1) ∧ ¬ Passes σ a (ray v') ∧ m • v = |m| • v' := fun {v} hv h m => by
      rcases le_or_gt 0 m with hm | hm
      · exact ⟨v, hv, h hσ, by rw [abs_of_nonneg hm]⟩
      · exact ⟨-v, hneg hv, fun h' => h (by omega) ((passes_ray_neg hv hσ).1 h'), by
          rw [abs_of_neg hm, neg_smul_neg]⟩
    set D := v 0 * w 1 - v 1 * w 0 with hD
    obtain ⟨v', hv', h1, h2⟩ := hsign hv (fun hσ => (hno _ hσ).1) (D.sign * (x 0 * w 1 - x 1 * w 0))
    obtain ⟨w', hw', h3, h4⟩ := hsign hw (fun hσ => (hno _ hσ).2) (D.sign * (v 0 * x 1 - v 1 * x 0))
    have h5 : |D| • x = |D.sign * (x 0 * w 1 - x 1 * w 0)| • v' +
        |D.sign * (v 0 * x 1 - v 1 * x 0)| • w' := by
      rw [← h2, ← h4, ← Int.sign_mul_self_eq_abs]
      ext i
      fin_cases i
      · show D.sign * D * x 0 = D.sign * (x 0 * w 1 - x 1 * w 0) * v 0 +
          D.sign * (v 0 * x 1 - v 1 * x 0) * w 0
        rw [hD]
        ring
      · show D.sign * D * x 1 = D.sign * (x 0 * w 1 - x 1 * w 0) * v 1 +
          D.sign * (v 0 * x 1 - v 1 * x 0) * w 1
        rw [hD]
        ring
    exact ha.not_passes_ray hv' hw' hx (abs_pos.2 hvw) (abs_nonneg _) (abs_nonneg _) h5 hσ h1 h3
  have haw := ha.isWide_of_zero
  refine h (isTurning_of_shifts ha.1 haw fun l j hlj => ?_)
  have h1 : ∀ {x : Fin 2 → ℤ}, IsCoprime (x 0) (x 1) → ∀ {σ : ℤ}, σ = 1 ∨ σ = -1 →
      σ * (x 1 * j - x 0 * l) ≤ |x 1| := fun {x} hx {σ} hσ => by
    have := hall hx hσ
    rw [haw.passes_ray_iff ha.1 hx hσ] at this
    push Not at this
    exact this l j hlj
  have h2 := h1 (x := ![1, 0]) isCoprime_one_left (Or.inl rfl)
  have h3 := h1 (x := ![1, 0]) isCoprime_one_left (Or.inr rfl)
  have h4 := h1 (x := ![0, 1]) isCoprime_one_right (Or.inl rfl)
  have h5 := h1 (x := ![0, 1]) isCoprime_one_right (Or.inr rfl)
  simp at h2 h3 h4 h5
  exact ⟨by omega, by rw [abs_le]; omega⟩

end ray

end FurtherProofs.GraphManifold.Words
