import Canon.Lemmas.FurtherTheorems.ToricThreshold.Displacement
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Runs of at least two edges

A run of at least two edges is counted by its displacement alone: `y` to the number of steps, or
`y ^ 3` if there are fewer than two.  The sum over all displacements is at most
`((1 + y) / (1 - y)) ^ 3 - 1 - 6 * y + 7 * y ^ 3`.
-/

open Finset EdgeTrail TorusChain

namespace FurtherTheorems.ToricThreshold

/-- The bound for the weight of a run of at least two edges whose displacement has `n` steps. -/
def longWeight (y : ℝ) (n : ℕ) : ℝ := if n ≤ 1 then y ^ 3 else y ^ n

variable {y : ℝ}

/-- The bounds for long runs are non-negative. -/
theorem longWeight_nonneg (hy : 0 ≤ y) (n : ℕ) : 0 ≤ longWeight y n := by
  unfold longWeight
  split_ifs <;> positivity

/-- The sum of `y ^ |a|` over the integers between `-N` and `N`. -/
theorem sum_pow_natAbs_le (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    ∑ a ∈ Icc (-N : ℤ) N, y ^ a.natAbs ≤ (1 + y) / (1 - y) := by
  rw [sum_Icc_of_even_eq_range fun a => by simp]
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hy0 hy1
  simp only [Nat.Ico_zero_eq_range, pow_zero] at h
  simp only [Int.natAbs_natCast, Int.natAbs_zero, pow_zero, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 := sub_pos.mpr hy1
  have : (1 + y) / (1 - y) = 2 * (1 / (1 - y)) - 1 := by field_simp; ring
  linarith

/-- The displacements of fewer than two steps. -/
def shortSteps : Finset (ℤ × ℤ × ℤ) :=
  {(0, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}

/-- The bounds for long runs add up to a number that depends only on `y`. -/
theorem sum_box_longWeight_le (hy0 : 0 ≤ y) (hy1 : y < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ a ∈ Icc (-N : ℤ) N ×ˢ Icc (-N : ℤ) N ×ˢ Icc (-N : ℤ) N,
        longWeight y (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) ≤
      ((1 + y) / (1 - y)) ^ 3 - 1 - 6 * y + 7 * y ^ 3 := by
  set B := Icc (-N : ℤ) N ×ˢ Icc (-N : ℤ) N ×ˢ Icc (-N : ℤ) N with hB
  have hmem : ∀ a : ℤ × ℤ × ℤ, a ∈ shortSteps ↔ a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs ≤ 1 := by
    rintro ⟨a, b, c⟩
    simp only [shortSteps, mem_insert, mem_singleton, Prod.mk.injEq]
    omega
  have hsub : shortSteps ⊆ B := fun a ha => by
    have := (hmem a).mp ha
    simp only [hB, mem_product, mem_Icc]
    omega
  have hfull : ∑ a ∈ B, y ^ (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) ≤
      ((1 + y) / (1 - y)) ^ 3 := by
    have hF := sum_pow_natAbs_le hy0 hy1 N
    have hF0 : 0 ≤ ∑ a ∈ Icc (-N : ℤ) N, y ^ a.natAbs := sum_nonneg fun a _ => by positivity
    calc _ = (∑ a ∈ Icc (-N : ℤ) N, y ^ a.natAbs) ^ 3 := by
          simp only [hB, sum_product, pow_add, ← mul_sum, ← sum_mul, mul_assoc]
          ring
      _ ≤ _ := pow_le_pow_left₀ hF0 hF 3
  rw [← sum_sdiff hsub] at hfull ⊢
  have h1 : ∑ a ∈ B \ shortSteps, longWeight y (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) =
      ∑ a ∈ B \ shortSteps, y ^ (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) :=
    sum_congr rfl fun a ha => if_neg fun h => (mem_sdiff.mp ha).2 ((hmem a).mpr h)
  have h2 : ∑ a ∈ shortSteps, longWeight y (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) =
      7 * y ^ 3 := by
    refine (sum_congr rfl fun a ha => if_pos ((hmem a).mp ha)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    norm_num [shortSteps]
  have h3 : ∑ a ∈ shortSteps, y ^ (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) = 1 + 6 * y := by
    simp [shortSteps]
    ring
  rw [h1, h2]
  rw [h3] at hfull
  linarith

variable {L T : ℕ}

/-- The weight of a trail of at least two edges is at most the bound for its displacement. -/
theorem pow_length_le_longWeight (hL : 4 ≤ L) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    {x u : Site L × Fin (T + 1)} {l : List (History L T)}
    (h : IsWalk (histSrc src) (histTgt tgt) x l u) (hl : l.Nodup) (h2 : 2 ≤ l.length) :
    y ^ l.length ≤ longWeight y (numSteps (position u - position x)) := by
  have hlen := numSteps_le_length hL h
  match l, h, hl, h2, hlen with
  | [a, b], h, hl, _, _ =>
    rw [numSteps_of_pair hL h (by simpa using hl)]
    simp [longWeight]
  | a :: b :: c :: l, h, hl, _, hlen =>
    unfold longWeight
    split_ifs
    exacts [pow_le_pow_of_le_one hy0 hy1 (by simp), pow_le_pow_of_le_one hy0 hy1 hlen]

variable [NeZero L]

/-- The bounds for the long runs from a vertex of the history graph to all others add up to a
number that depends only on `y`. -/
theorem sum_longWeight_le (hy0 : 0 ≤ y) (hy1 : y < 1) (x : Site L × Fin (T + 1)) :
    ∑ u : Site L × Fin (T + 1), longWeight y (numSteps (position u - position x)) ≤
      ((1 + y) / (1 - y)) ^ 3 - 1 - 6 * y + 7 * y ^ 3 := by
  refine le_trans ?_ (sum_box_longWeight_le hy0 hy1 (N := L + T + 1) (by omega))
  let φ : Site L × Fin (T + 1) → ℤ × ℤ × ℤ := fun u =>
    ((position u - position x).1.valMinAbs, (position u - position x).2.1.valMinAbs,
      (position u - position x).2.2)
  have hφ : Function.Injective φ := fun u v h => by
    simp only [φ, Prod.mk.injEq, ZMod.valMinAbs_inj] at h
    exact position_injective (sub_left_injective (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)))
  calc _ = ∑ a ∈ univ.image φ, longWeight y (a.1.natAbs + a.2.1.natAbs + a.2.2.natAbs) :=
        (sum_image fun u _ v _ h => hφ h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => longWeight_nonneg hy0 _
  obtain ⟨u, -, rfl⟩ := mem_image.mp ha
  have h1 := ZMod.natAbs_valMinAbs_le (position u - position x).1
  have h2 := ZMod.natAbs_valMinAbs_le (position u - position x).2.1
  have h3 : (position u - position x).2.2 = (u.2 : ℕ) - (x.2 : ℕ) := rfl
  have h4 := u.2.isLt
  have h5 := x.2.isLt
  simp only [mem_product, mem_Icc, φ]
  omega

end FurtherTheorems.ToricThreshold
