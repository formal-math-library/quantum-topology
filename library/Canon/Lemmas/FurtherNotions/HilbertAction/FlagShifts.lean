/-
The operators for the multiples of a list as operators for single lists.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagWords

/-!
# Multiples of a list with shifted exponents

## Main definitions

* `FurtherNotions.HilbertAction.shiftedExponents l k j`: the list `l`, repeated `k` times, with the
  exponents at the last `j` of the `k - 1` places between the copies shifted.

## Main results

* `FurtherNotions.HilbertAction.FlagSystem.D_shiftedExponents`: the operator of this list.
* `FurtherNotions.HilbertAction.FlagSystem.diagonal_eq_sum_D`: the sums over the multiples of a list.
-/

namespace FurtherNotions.HilbertAction

/-- The list `l`, repeated `k` times; at the last `j` of the `k - 1` places between the copies the
exponent before the place is made smaller by `1` and the one after it larger by `1`. -/
def shiftedExponents (l : List ℤ) (k j : ℕ) : List ℤ :=
  (List.range (k * l.length)).map fun p => l.getD (p % l.length) 0 +
    (if l.length ∣ p ∧ (k - j) * l.length ≤ p then 1 else 0) -
    (if l.length ∣ p + 1 ∧ (k - j) * l.length ≤ p + 1 ∧ p + 1 < k * l.length then 1 else 0)

theorem shiftedExponents_one (l : List ℤ) : shiftedExponents l 1 0 = l := by
  refine List.ext_getElem (by simp [shiftedExponents]) fun p h1 h2 => ?_
  have h3 : ¬ (l.length ≤ p) := not_le.2 h2
  have h4 (h : l.length ≤ p + 1) : ¬ (p + 1 < l.length) := not_lt.2 h
  simp +contextual [shiftedExponents, h3, h4, Nat.mod_eq_of_lt h2, h2]

theorem shiftedExponents_succ_of_lt (l : List ℤ) {k j : ℕ} (hj : j < k) :
    shiftedExponents l (k + 1) j = l ++ shiftedExponents l k j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have hi : j + i + 1 - j = i + 1 := by omega
  have hi' : j + i + 1 + 1 - j = i + 1 + 1 := by omega
  have hs (m : ℕ) : (m + 1) * l.length = l.length + m * l.length := by
    rw [Nat.succ_mul, Nat.add_comm]
  rw [shiftedExponents, shiftedExponents, hi, hi', hs (j + i + 1), hs (i + 1), List.range_add,
    List.map_append, List.map_map]
  congr 1
  · refine List.ext_getElem (by simp) fun p h1 h2 => ?_
    have h3 : ¬ (l.length + (i + 1) * l.length ≤ p + 1) := by
      rw [hs]
      omega
    have h4 : ¬ (l.length + (i + 1) * l.length ≤ p) := by omega
    simp [h3, h4, Nat.mod_eq_of_lt h2, h2]
  · refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Nat.add_mod_left, Nat.dvd_add_self_left, Nat.add_assoc,
      Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]

theorem shiftedExponents_ne_nil {l : List ℤ} (hl : l ≠ []) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    shiftedExponents l k j ≠ [] := by
  simp [shiftedExponents, hl, hk.ne']

section Word

variable {R : Type*} [Ring R] (z : Rˣ) (φ : R)

theorem word_map_sub_last (f : ℕ → ℤ) (n : ℕ) :
    word z φ ((List.range (n + 1)).map fun p => f p - if p = n then 1 else 0) =
      word z φ ((List.range (n + 1)).map f) * ↑z⁻¹ := by
  have h : (List.range n).map (fun p => f p - if p = n then 1 else 0) = (List.range n).map f :=
    List.map_congr_left fun p hp => by simp [(List.mem_range.1 hp).ne]
  rw [List.range_succ, List.map_append, List.map_append, h]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [zpow_sub_one]
  · have h' : (List.range n).map f ≠ [] := by simp [hn.ne']
    rw [word_append z φ h' (by simp), word_append z φ h' (by simp)]
    simp [zpow_sub_one, mul_assoc]

theorem word_map_add_first (f : ℕ → ℤ) (n : ℕ) :
    word z φ ((List.range (n + 1)).map fun p => f p + if p = 0 then 1 else 0) =
      z * word z φ ((List.range (n + 1)).map f) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [add_comm (f 0), zpow_one_add]
  · have h' (f : ℕ → ℤ) : (List.range n).map f ≠ [] := by simp [hn.ne']
    rw [word_cons z φ _ (h' _), word_cons z φ _ (h' _), if_pos rfl, add_comm, zpow_one_add]
    simp [mul_assoc, Function.comp_def]

end Word

namespace FlagSystem

variable {K : Type*} [Field K] {q t : K} {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (S : FlagSystem q t V₀ V₁ V₂)

theorem W_shiftedExponents_succ_self {l : List ℤ} (hl : l ≠ []) {k : ℕ} (hk : 0 < k) :
    S.W (shiftedExponents l (k + 1) k) = S.W l * S.ψ * S.W (shiftedExponents l k (k - 1)) := by
  have hs : (k + 1) * l.length = l.length + k * l.length := by rw [Nat.succ_mul, Nat.add_comm]
  have hpos := Nat.mul_pos hk (List.length_pos_iff.2 hl)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (List.length_pos_iff.2 hl).ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
  have h1 : l = (List.range (n + 1)).map fun p => l.getD p 0 :=
    List.ext_getElem (by simp [hn]) fun p h1 h2 => by simp [h1]
  have h2 : (List.range l.length).map (fun p => l.getD (p % l.length) 0 +
      (if l.length ∣ p ∧ l.length ≤ p then 1 else 0) - (if l.length ∣ p + 1 ∧ l.length ≤ p + 1 ∧
        p + 1 < l.length + k * l.length then 1 else 0)) =
      (List.range (n + 1)).map fun p => l.getD p 0 - if p = n then 1 else 0 := by
    rw [hn]
    refine List.map_congr_left fun p hp => ?_
    have hp := List.mem_range.1 hp
    rw [Nat.mod_eq_of_lt hp, if_neg (by omega), add_zero]
    congr 1
    refine if_congr ⟨fun h => by omega, fun h => ?_⟩ rfl rfl
    subst h
    exact ⟨dvd_rfl, le_rfl, Nat.lt_add_of_pos_right (hn ▸ hpos)⟩
  rw [shiftedExponents, shiftedExponents, Nat.add_sub_cancel_left, show k - (k - 1) = 1 by omega,
    one_mul, hs, List.range_add, List.map_append, List.map_map, h2]
  have h3 : (List.range (k * l.length)).map ((fun p => l.getD (p % l.length) 0 +
      (if l.length ∣ p ∧ l.length ≤ p then 1 else 0) - (if l.length ∣ p + 1 ∧ l.length ≤ p + 1 ∧
        p + 1 < l.length + k * l.length then 1 else 0)) ∘ fun x => l.length + x) =
      (List.range (k * l.length)).map fun p => (l.getD (p % l.length) 0 +
        (if l.length ∣ p ∧ l.length ≤ p then 1 else 0) - (if l.length ∣ p + 1 ∧ l.length ≤ p + 1 ∧
          p + 1 < k * l.length then 1 else 0)) + if p = 0 then 1 else 0 := by
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply, Nat.add_mod_left, Nat.dvd_add_self_left, Nat.add_assoc,
      Nat.add_lt_add_iff_left, Nat.le_add_right, and_true, true_and]
    have h4 : (l.length ∣ p + 1 ∧ l.length ≤ p + 1 ∧ p + 1 < k * l.length) ↔
        l.length ∣ p + 1 ∧ p + 1 < k * l.length :=
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Nat.le_of_dvd p.succ_pos h.1, h.2⟩⟩
    rw [if_congr h4 rfl rfl]
    rcases p.eq_zero_or_pos with rfl | hp
    · simp [hl, add_sub_right_comm]
    · have h5 : (l.length ∣ p ∧ l.length ≤ p) ↔ l.length ∣ p :=
        ⟨fun h => h.1, fun h => ⟨h, Nat.le_of_dvd hp h⟩⟩
      rw [if_congr h5 rfl rfl, if_neg hp.ne', add_zero]
  rw [h3, hm, S.W_append (by simp) (by simp), W, W, word_map_sub_last, word_map_add_first, ← h1]
  simp only [ψ, W, mul_assoc]

/-- **The operators for the multiples of a list** are operators for single lists. -/
theorem D_shiftedExponents {l : List ℤ} (hl : l ≠ []) {k j : ℕ} (hj : j < k) :
    S.D (shiftedExponents l k j) = S.term l (k - 1 - j) j := by
  have h : S.W (shiftedExponents l k j) =
      S.W l * (S.φ * S.W l) ^ (k - 1 - j) * (S.ψ * S.W l) ^ j := by
    induction k generalizing j with
    | zero => exact absurd hj j.not_lt_zero
    | succ k ih =>
      rcases k.eq_zero_or_pos with rfl | hk
      · obtain rfl : j = 0 := by omega
        rw [shiftedExponents_one]
        simp
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj | rfl
        · rw [shiftedExponents_succ_of_lt l hj, S.W_append hl (shiftedExponents_ne_nil hl hk j),
            ih hj, show k + 1 - 1 - j = k - 1 - j + 1 by omega, pow_succ']
          simp only [mul_assoc]
        · rw [S.W_shiftedExponents_succ_self hl hk, ih (by omega),
            show j - 1 - (j - 1) = 0 by omega, show j + 1 - 1 - j = 0 by omega, pow_zero, mul_one]
          conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          simp only [mul_assoc]
  rw [D, h, term]

/-- The sums over the multiples of a list as sums of operators for single lists. -/
theorem diagonal_eq_sum_D (c : K) {l : List ℤ} (hl : l ≠ []) (n : ℕ) :
    S.diagonal c l n = ∑ j ∈ Finset.range (n + 1), c ^ j • S.D (shiftedExponents l (n + 1) j) := by
  rw [diagonal, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [S.D_shiftedExponents hl (Finset.mem_range.1 hj), Nat.add_sub_cancel]
  rfl

end FlagSystem

end FurtherNotions.HilbertAction
