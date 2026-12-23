/-
The least of the quantum degrees that bound the rank of the cables of the kinked diagram.
-/
import Canon.Lemmas.Khovanov.CableBound.Bound

/-!
# The least degrees

Of the quantum degrees that bound the rank of six full twists but some crossings on `2r + 1`
strands, all are at least `32 r + 9 + 5 (2r - i)`, one at most is that, at most `i + 1` lie four
above, and for the whole twists less than `C(2r+1, 2)` lie eight above.

## Main results

* `KhovanovB.PlatWord.le_of_mem_degrees`: the least degree.
* `KhovanovB.PlatWord.count_degrees_gap`: nothing two above it.
* `KhovanovB.PlatWord.count_degrees_least`, `count_degrees_second`, `count_degrees_third`: counts.
-/

namespace KhovanovB

namespace PlatWord

/-- No degree lies below the least. -/
theorem le_of_mem_degrees : ∀ r i : ℕ, i ≤ 2 * r →
    ∀ k ∈ degrees r i, 32 * (r : ℤ) + 9 + 5 * (2 * (r : ℤ) - i) ≤ k
  | 0, i, hi, k, hk => by
    obtain rfl : i = 0 := by omega
    simp [degrees] at hk
    omega
  | r + 1, 0, _, k, hk => by simp [degrees] at hk
  | r + 1, i + 1, hi, k, hk => by
    rw [degrees] at hk
    rcases Multiset.mem_add.1 hk with hk | hk
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
      have := le_of_mem_degrees (r + 1) i (by omega) a ha
      push_cast at this ⊢
      omega
    · split_ifs at hk with h
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
        have := le_of_mem_degrees r i h a ha
        push_cast at this ⊢
        omega
      · rcases Multiset.mem_add.1 hk with hk | hk <;> obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk <;>
          have := le_of_mem_degrees r (2 * r) le_rfl a ha <;>
          push_cast at this ⊢ <;> omega

/-- Nothing is counted below the least degree. -/
theorem count_degrees_eq_zero {r i : ℕ} (hi : i ≤ 2 * r) {k : ℤ}
    (hk : k < 32 * (r : ℤ) + 9 + 5 * (2 * (r : ℤ) - i)) : (degrees r i).count k = 0 :=
  Multiset.count_eq_zero.2 fun h => by have := le_of_mem_degrees r i hi k h; omega

theorem count_degrees_succ (r i : ℕ) (k : ℤ) :
    (degrees (r + 1) (i + 1)).count k = (degrees (r + 1) i).count (k + 1) +
      if i ≤ 2 * r then (degrees r i).count (k - 37)
      else (degrees r (2 * r)).count (k - 36) + (degrees r (2 * r)).count (k - 32) := by
  rw [degrees, Multiset.count_add, count_map_sub]
  split_ifs <;> simp [Multiset.count_add, count_map_add]

/-- The degrees differ from the least by multiples of four. -/
theorem emod_four_of_mem_degrees : ∀ r i : ℕ, i ≤ 2 * r →
    ∀ k ∈ degrees r i, k % 4 = (32 * (r : ℤ) + 9 + 5 * (2 * (r : ℤ) - i)) % 4
  | 0, i, hi, k, hk => by
    obtain rfl : i = 0 := by omega
    simp [degrees] at hk
    omega
  | r + 1, 0, _, k, hk => by simp [degrees] at hk
  | r + 1, i + 1, hi, k, hk => by
    rw [degrees] at hk
    rcases Multiset.mem_add.1 hk with hk | hk
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
      have := emod_four_of_mem_degrees (r + 1) i (by omega) a ha
      push_cast at this ⊢
      omega
    · split_ifs at hk with h
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk
        have := emod_four_of_mem_degrees r i h a ha
        push_cast at this ⊢
        omega
      · rcases Multiset.mem_add.1 hk with hk | hk <;> obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hk <;>
          have := emod_four_of_mem_degrees r (2 * r) le_rfl a ha <;>
          push_cast at this ⊢ <;> omega

/-- Nothing is counted two above the least degree of the whole twists. -/
theorem count_degrees_gap (r : ℕ) : (degrees r (2 * r)).count (32 * (r : ℤ) + 11) = 0 :=
  Multiset.count_eq_zero.2 fun h => by
    have := emod_four_of_mem_degrees r (2 * r) le_rfl _ h
    push_cast at this
    omega

/-- The least degree is simple. -/
theorem count_degrees_least : ∀ r i : ℕ, i ≤ 2 * r →
    (degrees r i).count (32 * (r : ℤ) + 9 + 5 * (2 * (r : ℤ) - i)) ≤ 1
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    simp [degrees]
  | r + 1, 0, _ => by simp [degrees]
  | r + 1, i + 1, hi => by
    rw [count_degrees_succ, count_degrees_eq_zero (r := r + 1) (i := i) (by omega)
      (by push_cast; omega), zero_add]
    split_ifs with h
    · convert count_degrees_least r i h using 2
      push_cast
      ring
    · obtain rfl : i = 2 * r + 1 := by omega
      rw [count_degrees_eq_zero (r := r) le_rfl (by push_cast; omega), zero_add]
      convert count_degrees_least r (2 * r) le_rfl using 2
      push_cast
      ring

/-- At most `i + 1` degrees lie four above the least. -/
theorem count_degrees_second : ∀ r i : ℕ, i ≤ 2 * r →
    (degrees r i).count (32 * (r : ℤ) + 13 + 5 * (2 * (r : ℤ) - i)) ≤ i + 1
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    simp [degrees]
  | r + 1, 0, _ => by simp [degrees]
  | r + 1, i + 1, hi => by
    rw [count_degrees_succ]
    have h0 : (degrees (r + 1) i).count
        (32 * ((r + 1 : ℕ) : ℤ) + 13 + 5 * (2 * ((r + 1 : ℕ) : ℤ) - (i + 1 : ℕ)) + 1) ≤ 1 := by
      convert count_degrees_least (r + 1) i (by omega) using 2
      push_cast
      ring
    split_ifs with h
    · have h1 := count_degrees_second r i h
      rw [show 32 * ((r + 1 : ℕ) : ℤ) + 13 + 5 * (2 * ((r + 1 : ℕ) : ℤ) - (i + 1 : ℕ)) - 37 =
        32 * (r : ℤ) + 13 + 5 * (2 * (r : ℤ) - i) by push_cast; ring]
      omega
    · obtain rfl : i = 2 * r + 1 := by omega
      have h1 := count_degrees_second r (2 * r) le_rfl
      have h2 := count_degrees_least r (2 * r) le_rfl
      simp only [Nat.cast_mul, Nat.cast_ofNat, sub_self, mul_zero, add_zero] at h1 h2
      push_cast at h0 ⊢
      ring_nf at h0 h1 h2 ⊢
      omega

/-- Eight above the least degree of the whole twists. -/
theorem count_degrees_third : ∀ r : ℕ, 1 ≤ r →
    (degrees r (2 * r)).count (32 * (r : ℤ) + 17) + 1 ≤ (2 * r + 1).choose 2
  | 0, h => by omega
  | 1, _ => by simp [degrees]
  | r + 2, _ => by
    have h1 := count_degrees_third (r + 1) (by omega)
    have h2 := count_degrees_second (r + 1 + 1) (2 * (r + 1) + 1) (by omega)
    have h3 := count_degrees_second (r + 1) (2 * (r + 1)) le_rfl
    have hch : ∀ n : ℕ, (n + 2).choose 2 = n.choose 2 + n + (n + 1) := fun n => by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
        Nat.choose_one_right]
      ring
    rw [show 2 * (r + 2) = 2 * (r + 1) + 1 + 1 by ring,
      show (2 * (r + 1) + 1 + 1 + 1).choose 2 = _ from hch (2 * (r + 1) + 1),
      count_degrees_succ, if_neg (by omega)]
    push_cast at h1 h2 h3 ⊢
    ring_nf at h1 h2 h3 ⊢
    omega

end PlatWord

end KhovanovB
