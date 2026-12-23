/-
Passages over straight lines of a line that moves on by one column in each period.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.WordSlopes

/-!
# Lines that move on by one column

The curve of a knot exterior that passes over the meridian moves on by one column in each period, at
the same height.  If it passes over the meridian and over some steep lines in one direction only,
one number `r` tells over which lines it passes in both directions: in some column it comes down by
`r + 1`, and in none by more.

## Main results

* `Words.exists_drop`
-/

namespace FurtherProofs.GraphManifold.Words

open Function

variable {a : ℤ → ZMod 4} {N ρ : ℤ} (hN : 0 < N) (ha : Periodic a N) (hρ : ρ = 1 ∨ ρ = -1)
  (hx : lineX a N = ρ) (hy : lineY a N = 0)

include ha hρ hx hy

/-- Two places in different columns are in one column up to periods. -/
theorem zero_mem_shifts_or {l j : ℤ} (h : (l, j) ∈ shifts a) (hj : j ≠ 0) :
    (0, j) ∈ shifts a ∨ (0, -j) ∈ shifts a := by
  obtain ⟨n, n', hn, h1, h2, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  set b := ρ * (column a n' - column a n) with hb
  have h1' : IsLevel (a (n + b * N)) := by rwa [apply_add_mul_period ha]
  have e1 : column a (n + b * N) = column a n' := by
    rw [column_add_mul_period ha, hx, hb]
    rcases hρ with rfl | rfl <;> ring
  have e2 : lineY a (n + b * N) = lineY a n := by
    rw [lineY_add_mul_period ha, hy, mul_zero, add_zero]
  rcases lt_trichotomy (n + b * N) n' with h | h | h
  · exact Or.inl ⟨_, _, h, h1', h2, by rw [e1, e2, sub_self]⟩
  · rw [← h, e2, sub_self] at hj
    exact absurd rfl hj
  · exact Or.inr ⟨_, _, h, h2, h1', by rw [e1, e2, sub_self, neg_sub]⟩

/-- A way down in one column is a way up to the next one. -/
theorem mem_shifts_of_zero (hA : ∀ l j, (l, j) ∈ shifts a → 0 ≤ ρ * l) {j : ℤ}
    (h : (0, j) ∈ shifts a) : (ρ, -j) ∈ shifts a := by
  obtain ⟨n, n', hn, h1, h2, e⟩ := h
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  have h1' : IsLevel (a (n + N)) := by rwa [ha]
  have e2 : column a (n + N) = column a n + ρ := by
    have := column_add_mul_period ha n 1
    rwa [one_mul, one_mul, hx] at this
  have e3 : lineY a (n + N) = lineY a n := by
    have := lineY_add_mul_period ha n 1
    rwa [one_mul, one_mul, hy, add_zero] at this
  rcases lt_trichotomy n' (n + N) with h | h | h
  · exact ⟨_, _, h, h2, h1', by rw [e2, e3]; congr 1 <;> omega⟩
  · rw [← h] at e2
    omega
  · have := hA _ _ ⟨_, _, h, h1', h2, rfl⟩
    rw [e2, show column a n' - (column a n + ρ) = -ρ by omega] at this
    rcases hρ with rfl | rfl <;> omega

include hN in
/-- **The drop of a line.**  Let the line pass over the vertical line and over some steep line in
one direction only.  Then it passes in both directions over the lines with slope `-p / q` less steep
than `r`, for some `r`, and over the lines with positive slope unless `r = 0`. -/
theorem exists_drop (hr : IsReducedLine a) (hw : IsWide a)
    (hV : ¬ (Passes 1 a (ray ![1, 0]) ∧ Passes (-1) a (ray ![1, 0]))) {n : ℤ} (hn : 0 < n)
    (hL : ¬ (Passes 1 a (ray ![-n, 1]) ∧ Passes (-1) a (ray ![-n, 1]))) :
    ∃ r : ℕ, (r = 0 ∨ (0, ρ * (r + 1)) ∈ shifts a) ∧
      (∀ p q : ℤ, 0 < p → 0 < q → IsCoprime p q →
        (Passes 1 a (ray ![-p, q]) ∧ Passes (-1) a (ray ![-p, q]) ↔ p < r * q)) ∧
      ∀ p : ℤ, 0 < p → (Passes 1 a (ray ![p, 1]) ∧ Passes (-1) a (ray ![p, 1]) ↔ 0 < r) := by
  have hσ' : -ρ = 1 ∨ -ρ = -1 := by omega
  have hρρ : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> rfl
  have hboth : ∀ b : ℤ → ZMod 4, Passes 1 a b ∧ Passes (-1) a b ↔ Passes ρ a b ∧ Passes (-ρ) a b :=
    fun b => by rcases hρ with rfl | rfl <;> simp [and_comm]
  have hper : ∀ k : ℕ, 0 < k → (k * ρ, 0) ∈ shifts a := fun k hk => by
    obtain ⟨d, hd⟩ := (hw 0).1
    refine ⟨0 + d, 0 + d + k * N, by nlinarith, hd, by rwa [apply_add_mul_period ha], ?_⟩
    rw [column_add_mul_period ha, lineY_add_mul_period ha, hx, hy]
    congr 1 <;> ring
  have hA : ∀ l j, (l, j) ∈ shifts a → 0 ≤ ρ * l := by
    by_contra! h
    obtain ⟨l, j, h, hl⟩ := h
    refine hV ((hboth _).2 ⟨(hw.passes_ray_iff hr isCoprime_one_left hρ).2 ⟨l, j, h, ?_⟩,
      (hw.passes_ray_iff hr isCoprime_one_left hσ').2 ⟨_, _, hper 1 one_pos, ?_⟩⟩)
    · simpa using hl
    · simp [hρρ]
  have hB : ∀ j, (0, j) ∈ shifts a → -ρ * j ≤ 1 := by
    by_contra! h
    obtain ⟨j, h, hj⟩ := h
    refine hL ((hboth _).2 ⟨(hw.passes_ray_iff hr isCoprime_one_right hρ).2
      ⟨_, _, hper 2 two_pos, ?_⟩, (hw.passes_ray_iff hr isCoprime_one_right hσ').2 ⟨_, j, h, ?_⟩⟩)
    · simp
      nlinarith
    · simpa using hj
  obtain ⟨R, hR, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => z = 1 ∨ ∃ j, (0, j) ∈ shifts a ∧ z = ρ * j) (by
      obtain ⟨F, -, hF⟩ := exists_finset_shifts ha hN
      refine ⟨1 + ∑ v ∈ F, |v.2|, fun z hz => ?_⟩
      have h0 := Finset.sum_nonneg (s := F) fun v _ => abs_nonneg v.2
      rcases hz with rfl | ⟨j, hj, rfl⟩
      · omega
      · obtain ⟨v, hv, b, -, e⟩ := hF _ _ hj
        rw [hy, mul_zero, add_zero] at e
        have h1 := Finset.single_le_sum (f := fun v : ℤ × ℤ => |v.2|) (fun v _ => abs_nonneg _) hv
        have h2 := le_abs_self v.2
        have h3 := neg_abs_le v.2
        rcases hρ with rfl | rfl <;> omega) ⟨1, Or.inl rfl⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, R = r + 1 := ⟨(R - 1).toNat, by have := hmax 1 (Or.inl rfl); omega⟩
  have hr0 : r = 0 ∨ (0, ρ * (r + 1)) ∈ shifts a := by
    rcases hR with h | ⟨j, hj, h⟩
    · exact Or.inl (by omega)
    · refine Or.inr ?_
      rwa [h, ← mul_assoc, hρρ, one_mul]
  have hmax' : ∀ j, (0, j) ∈ shifts a → ρ * j ≤ r + 1 := fun j hj => hmax _ (Or.inr ⟨j, hj, rfl⟩)
  refine ⟨r, hr0, fun p q hp hq hpq => ?_, fun p hp => ?_⟩
  · have hv : IsCoprime ((![-p, q] : Fin 2 → ℤ) 0) ((![-p, q] : Fin 2 → ℤ) 1) := hpq.neg_left
    have h1 : Passes ρ a (ray ![-p, q]) := (hw.passes_ray_iff hr hv hρ).2
      ⟨_, _, hper (q.toNat + 1) (by omega), by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, abs_of_pos hq]
        push_cast
        rw [Int.toNat_of_nonneg hq.le, show ρ * (0 - -p * ((q + 1) * ρ)) = p * (q + 1) * (ρ * ρ) by
          ring, hρρ]
        nlinarith⟩
    rw [hboth, and_iff_right h1, hw.passes_ray_iff hr hv hσ']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos hq]
    constructor
    · rintro ⟨l, j, h, hlt⟩
      have h2 := hA l j h
      have h3 : 1 < -ρ * j := by nlinarith [mul_nonneg hp.le h2]
      rcases zero_mem_shifts_or ha hρ hx hy h (by rintro rfl; simp at h3) with h4 | h4
      · exact absurd (hB j h4) h3.not_ge
      · have h5 := hmax' _ h4
        have h6 : l ≠ 0 := by
          rintro rfl
          exact absurd (hB j h) h3.not_ge
        have h7 : 1 ≤ ρ * l := by rcases hρ with rfl | rfl <;> omega
        nlinarith
    · intro h
      have h0 : 0 < r := by
        by_contra! h0
        obtain rfl : r = 0 := by omega
        rw [Nat.cast_zero, zero_mul] at h
        omega
      refine ⟨_, _, mem_shifts_of_zero ha hρ hx hy hA (hr0.resolve_left h0.ne'), ?_⟩
      rw [show -ρ * (q * -(ρ * (r + 1)) - -p * ρ) = (q * (r + 1) - p) * (ρ * ρ) by ring, hρρ]
      linarith
  · have hv : IsCoprime ((![p, 1] : Fin 2 → ℤ) 0) ((![p, 1] : Fin 2 → ℤ) 1) := isCoprime_one_right
    have h1 : Passes (-ρ) a (ray ![p, 1]) := (hw.passes_ray_iff hr hv hσ').2
      ⟨_, _, hper 2 two_pos, by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, abs_one]
        push_cast
        nlinarith⟩
    rw [hboth, and_iff_left h1, hw.passes_ray_iff hr hv hρ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, one_mul]
    constructor
    · rintro ⟨l, j, h, hlt⟩
      have h2 := mul_nonneg hp.le (hA l j h)
      have h3 : 1 < ρ * j := by nlinarith
      rcases zero_mem_shifts_or ha hρ hx hy h (by rintro rfl; simp at h3) with h4 | h4
      · have := hmax' _ h4
        omega
      · have := hB _ h4
        rw [neg_mul_neg] at this
        omega
    · intro h
      refine ⟨_, _, hr0.resolve_left h.ne', ?_⟩
      rw [mul_zero, sub_zero, ← mul_assoc, hρρ]
      omega

end FurtherProofs.GraphManifold.Words
