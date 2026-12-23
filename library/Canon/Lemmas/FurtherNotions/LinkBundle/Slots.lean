import Canon.CobordismSingularities.Bord
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Room for countably many placements

The body coordinates of `ℝ^∞` are divided into countably many copies of themselves, in a way that
respects the coordinates that the strata may use.  So countably many placements that agree in the
radial coordinates can be put side by side, each multiplied by a number.

## Main definitions

* `FurtherNotions.LinkBundle.slot`: the copies of the body coordinates.
* `FurtherNotions.LinkBundle.sideBySide k a r y`: the sequences `y` put side by side.

## Main results

* `FurtherNotions.LinkBundle.indicator_sideBySide`: the coordinates of the strata are respected.
-/

open CobordismSingularities

noncomputable section

namespace FurtherNotions.LinkBundle

/-- Every position is `2 ^ v * (2 * c + 1) - 1` for one pair `(v, c)`. -/
theorem bijective_dyadic : Function.Bijective fun p : ℕ × ℕ => 2 ^ p.1 * (2 * p.2 + 1) - 1 := by
  have hpos : ∀ p : ℕ × ℕ, 0 < 2 ^ p.1 * (2 * p.2 + 1) := fun p => by positivity
  constructor
  · intro p q h
    have h1 : 2 ^ p.1 * (2 * p.2 + 1) = 2 ^ q.1 * (2 * q.2 + 1) := by
      have := hpos p
      have := hpos q
      have h : 2 ^ p.1 * (2 * p.2 + 1) - 1 = 2 ^ q.1 * (2 * q.2 + 1) - 1 := h
      omega
    have hle : ∀ {a b c d : ℕ}, 2 ^ a * (2 * c + 1) = 2 ^ b * (2 * d + 1) → a ≤ b := by
      intro a b c d h
      by_contra hlt
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hlt)
      rw [pow_succ, pow_add] at h
      have h2 : 2 ^ e * 2 * (2 * c + 1) = 2 * d + 1 :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ b) (by rw [← h]; ring)
      have h3 : 2 * (2 ^ e * (2 * c + 1)) = 2 * d + 1 := by rw [← h2]; ring
      omega
    have hv : p.1 = q.1 := le_antisymm (hle h1) (hle h1.symm)
    rw [hv] at h1
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ q.1) h1
    exact Prod.ext hv (by omega)
  · intro b
    obtain ⟨v, m, hm, hb⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero b)
    obtain ⟨c, rfl⟩ := hm
    exact ⟨(v, c), by show 2 ^ v * (2 * c + 1) - 1 = b; omega⟩

/-- The position `2 ^ v * (2 * c + 1) - 1`. -/
def dyadic : ℕ × ℕ ≃ ℕ := Equiv.ofBijective _ bijective_dyadic

/-- The position of a pair, plus one. -/
theorem dyadic_add_one (p : ℕ × ℕ) : dyadic p + 1 = 2 ^ p.1 * (2 * p.2 + 1) := by
  have : 0 < 2 ^ p.1 * (2 * p.2 + 1) := by positivity
  show 2 ^ p.1 * (2 * p.2 + 1) - 1 + 1 = _
  omega

/-- The powers of two that divide a position plus one. -/
theorem two_pow_dvd_dyadic_add_one {j : ℕ} {p : ℕ × ℕ} : 2 ^ j ∣ dyadic p + 1 ↔ j ≤ p.1 := by
  rw [dyadic_add_one]
  refine ⟨fun h => ?_, fun h => (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)⟩
  have hc : Nat.Coprime (2 ^ j) (2 * p.2 + 1) := Nat.Coprime.pow_left _ (by simp)
  exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 (hc.dvd_of_dvd_mul_right h)

/-- The copy `m` of the body coordinate `b`: the copies fill the body coordinates. -/
def slot : ℕ × ℕ ≃ ℕ where
  toFun p := dyadic ((dyadic.symm p.2).1, Nat.pair p.1 (dyadic.symm p.2).2)
  invFun b := ((Nat.unpair (dyadic.symm b).2).1,
    dyadic ((dyadic.symm b).1, (Nat.unpair (dyadic.symm b).2).2))
  left_inv p := by simp
  right_inv b := by simp

/-- The copies respect the powers of two that divide a position plus one. -/
theorem two_pow_dvd_slot_add_one {j m b : ℕ} : 2 ^ j ∣ slot (m, b) + 1 ↔ 2 ^ j ∣ b + 1 := by
  show 2 ^ j ∣ dyadic _ + 1 ↔ _
  conv_rhs => rw [← dyadic.apply_symm_apply b]
  rw [two_pow_dvd_dyadic_add_one, two_pow_dvd_dyadic_add_one]

/-- The copy `m` does not begin before the position `m`. -/
theorem le_slot (m b : ℕ) : m ≤ slot (m, b) := by
  have h1 : slot (m, b) + 1 =
      2 ^ (dyadic.symm b).1 * (2 * Nat.pair m (dyadic.symm b).2 + 1) := dyadic_add_one _
  have h2 := Nat.le_mul_of_pos_left (2 * Nat.pair m (dyadic.symm b).2 + 1)
    (show 0 < 2 ^ (dyadic.symm b).1 by positivity)
  have h3 := Nat.left_le_pair m (dyadic.symm b).2
  omega

/-- The sequences `y m`, multiplied by the numbers `r m`, side by side in the body coordinates of
length `k`, after the radial coordinates of `a`. -/
def sideBySide (k : ℕ) (a : ℕ → ℝ) (r : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (c : ℕ) : ℝ :=
  if c < k then a c else
    r (slot.symm (c - k)).1 * y (slot.symm (c - k)).1 (k + (slot.symm (c - k)).2)

variable {k : ℕ} {a r : ℕ → ℝ} {y : ℕ → ℕ → ℝ}

/-- The radial coordinates stay. -/
theorem sideBySide_of_lt {c : ℕ} (hc : c < k) : sideBySide k a r y c = a c := if_pos hc

/-- The body coordinates are the copies. -/
theorem sideBySide_slot (m b : ℕ) :
    sideBySide k a r y (k + slot (m, b)) = r m * y m (k + b) := by
  rw [sideBySide, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
    slot.symm_apply_apply]

/-- Only the radial coordinates of `a` and the sequences with a factor count. -/
theorem sideBySide_congr {a' : ℕ → ℝ} {y' : ℕ → ℕ → ℝ} (ha : ∀ c < k, a c = a' c)
    (hy : ∀ m, r m ≠ 0 → y m = y' m) : sideBySide k a r y = sideBySide k a' r y' := by
  funext c
  simp only [sideBySide]
  split_ifs with hc
  · exact ha c hc
  · by_cases h : r (slot.symm (c - k)).1 = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hy _ h]

/-- A coordinate is radial or a copy. -/
theorem eq_or_exists_slot (k c : ℕ) : c < k ∨ ∃ m b, c = k + slot (m, b) := by
  rcases lt_or_ge c k with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(slot.symm (c - k)).1, (slot.symm (c - k)).2, ?_⟩
    rw [Prod.mk.eta, slot.apply_symm_apply]
    omega

/-- A copy is a coordinate of the strata of which the coordinate is one. -/
theorem add_slot_mem_stratumCoords {j m b : ℕ} :
    k + slot (m, b) ∈ stratumCoords k j ↔ k + b ∈ stratumCoords k j := by
  have h : ∀ c, k + c ∈ stratumCoords k j ↔ 2 ^ j ∣ c + 1 := fun c => by
    refine ⟨fun h => ?_, fun h => Or.inr ⟨Nat.le_add_right _ _, ?_⟩⟩
    · rcases h with h | h
      · omega
      · rw [Nat.add_sub_cancel_left] at h
        exact h.2
    · rw [Nat.add_sub_cancel_left]
      exact h
  rw [h, h, two_pow_dvd_slot_add_one]

/-- **The coordinates of the strata are respected**: restricting to them commutes with putting
sequences side by side. -/
theorem indicator_sideBySide (j : ℕ) :
    (stratumCoords k j).indicator (sideBySide k a r y) =
      sideBySide k ((stratumCoords k j).indicator a) r fun m =>
        (stratumCoords k j).indicator (y m) := by
  classical
  funext c
  rcases eq_or_exists_slot k c with hc | ⟨m, b, rfl⟩
  · rw [sideBySide_of_lt hc]
    simp only [Set.indicator, sideBySide_of_lt hc]
  · rw [sideBySide_slot]
    simp only [Set.indicator, sideBySide_slot, add_slot_mem_stratumCoords, mul_ite, mul_zero]

end FurtherNotions.LinkBundle
