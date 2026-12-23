/-
The quadratic form of a cycle.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Cartan
import Canon.Lemmas.Lie.FixedPointFreePair.Cycle

/-!
# The quadratic form of a cycle

The Cartan matrix of a cycle is the form `∑ (n i - n (i + 1)) ^ 2`.  An integral vector on which it
has the value two takes two consecutive values only, and the matrix has the constants as kernel.

## Main results

* `LieAlgebra.FixedPointFreePair.sum_cycleMatrix_mul`: the matrix as a second difference.
* `LieAlgebra.FixedPointFreePair.cycle_bound`: the vectors of value two.
* `LieAlgebra.FixedPointFreePair.cycle_kernel`: the kernel.
* `LieAlgebra.FixedPointFreePair.cycleMatrix_succ`: the chain inside a cycle is of type `A`.
-/

open Finset

namespace LieAlgebra.FixedPointFreePair

variable {N : ℕ}

/-- The index of a node of the chain left when the node zero is removed. -/
def node (k : Fin (N + 1)) : ZMod (N + 2) := ((k.val + 1 : ℕ) : ZMod (N + 2))

theorem val_node (k : Fin (N + 1)) : (node k).val = k.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

theorem node_injective : Function.Injective (node : Fin (N + 1) → ZMod (N + 2)) := fun a b h => by
  have := congrArg ZMod.val h
  rw [val_node, val_node] at this
  exact Fin.ext (by omega)

theorem node_ne_zero (k : Fin (N + 1)) : node k ≠ 0 := fun h => by
  have := val_node k
  rw [h, ZMod.val_zero] at this
  omega

theorem exists_node_eq {i : ZMod (N + 2)} (hi : i ≠ 0) : ∃ k : Fin (N + 1), node k = i := by
  have h0 : i.val ≠ 0 := fun h => hi ((ZMod.val_eq_zero i).1 h)
  have hlt := ZMod.val_lt i
  refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
  rw [node, show i.val - 1 + 1 = i.val by omega, ZMod.natCast_zmod_val]

/-- Two natural numbers below the order are equal modulo it only when equal. -/
theorem natCast_inj_of_lt {a b : ℕ} (ha : a < N + 2) (hb : b < N + 2) :
    (a : ZMod (N + 2)) = b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

/-- The cycle without the node zero is a chain. -/
theorem cycleMatrix_succ (i k : Fin (N + 1)) :
    cycleMatrix (node i) (node k) = CartanMatrix.A (N + 1) i k := by
  have hi := i.isLt
  have hk := k.isLt
  have h2 : node i = node k - 1 ↔ k.val = i.val + 1 := by
    rw [eq_sub_iff_add_eq, node, node, ← Nat.cast_one (R := ZMod (N + 2)), ← Nat.cast_add]
    rcases Nat.lt_or_ge (i.val + 2) (N + 2) with h | h
    · rw [natCast_inj_of_lt (by omega) (by omega)]
      omega
    · rw [show i.val + 1 + 1 = N + 2 by omega, ZMod.natCast_self, eq_comm,
        ← Nat.cast_zero (R := ZMod (N + 2)), natCast_inj_of_lt (by omega) (by omega)]
      omega
  have h1 : node i = node k + 1 ↔ i.val = k.val + 1 := by
    rw [node, node, ← Nat.cast_one (R := ZMod (N + 2)), ← Nat.cast_add]
    rcases Nat.lt_or_ge (k.val + 2) (N + 2) with h | h
    · rw [natCast_inj_of_lt (by omega) (by omega)]
      omega
    · rw [show k.val + 1 + 1 = N + 2 by omega, ZMod.natCast_self,
        ← Nat.cast_zero (R := ZMod (N + 2)), natCast_inj_of_lt (by omega) (by omega)]
      omega
  simp only [cycleMatrix, CartanMatrix.A, Matrix.of_apply, node_injective.eq_iff, h1, h2,
    Fin.ext_iff]
  split_ifs <;> omega

/-- The Cartan matrix of a cycle takes second differences. -/
theorem sum_cycleMatrix_mul {R : Type*} [CommRing R] (c : ZMod (N + 2) → R) (k : ZMod (N + 2)) :
    ∑ i, (cycleMatrix i k : R) * c i = 2 * c k - c (k + 1) - c (k - 1) := by
  simp only [cycleMatrix, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_mul, sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum,
    sum_ite_eq', mem_univ, if_true]

/-- The form of a cycle is the sum of the squares of the differences. -/
theorem sum_sum_cycleMatrix_mul (n : ZMod (N + 2) → ℤ) :
    ∑ i, ∑ k, n i * n k * cycleMatrix i k = ∑ i, (n i - n (i + 1)) ^ 2 := by
  have hinner : ∀ k, ∑ i, n i * n k * cycleMatrix i k = n k * (2 * n k - n (k + 1) - n (k - 1)) :=
    fun k => by
      rw [← sum_cycleMatrix_mul n k, mul_sum]
      exact sum_congr rfl fun i _ => by rw [Int.cast_id]; ring
  have h1 : ∑ k, n k * n (k - 1) = ∑ k, n (k + 1) * n k :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N + 2))) fun k => n k * n (k - 1)).symm.trans
      (sum_congr rfl fun k _ => by simp)
  have h2 : ∑ k, n (k + 1) ^ 2 = ∑ k, n k ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (N + 2))) fun k => n k ^ 2
  rw [sum_comm, sum_congr rfl fun k _ => hinner k,
    sum_congr rfl fun k _ => show n k * (2 * n k - n (k + 1) - n (k - 1)) =
      2 * n k ^ 2 - n k * n (k + 1) - n k * n (k - 1) by ring,
    sum_congr rfl fun i _ => show (n i - n (i + 1)) ^ 2 =
      n i ^ 2 - 2 * (n i * n (i + 1)) + n (i + 1) ^ 2 by ring]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2]
  rw [sum_congr rfl fun k _ => mul_comm (n (k + 1)) (n k)]
  ring

/-- An integral vector of value two on a cycle: the sum of the differences from one of its values
is not zero and is bounded below by minus the number of the other nodes. -/
theorem cycle_bound {n : ZMod (N + 2) → ℤ} (h : ∑ i, (n i - n (i + 1)) ^ 2 = 2) :
    (∑ i, (n i - n 0)) ≠ 0 ∧ -(N + 1 : ℤ) ≤ ∑ i, (n i - n 0) := by
  classical
  set d : ZMod (N + 2) → ℤ := fun i => n i - n (i + 1) with hd
  have hdsum : ∑ i, d i = 0 := by
    simp only [hd, sum_sub_distrib]
    exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N + 2))) n).symm
  have habs : ∑ i, |d i| ≤ 2 := h ▸ sum_le_sum fun i _ => (Int.le_self_sq |d i|).trans_eq (sq_abs _)
  have hS : ∀ S : Finset (ZMod (N + 2)), |∑ i ∈ S, d i| ≤ 1 := fun S => by
    have h2 : ∑ i ∈ Sᶜ, d i = -∑ i ∈ S, d i := by
      linear_combination (sum_compl_add_sum S d).trans hdsum
    have h3 := abs_sum_le_sum_abs d S
    have h4 := abs_sum_le_sum_abs d Sᶜ
    rw [h2, abs_neg] at h4
    have h5 := sum_compl_add_sum S fun i => |d i|
    omega
  have hdiff : ∀ i k : ZMod (N + 2), i.val ≤ k.val → |n i - n k| ≤ 1 := fun i k hik => by
    have himg := hS ((Ico i.val k.val).image fun a : ℕ => (a : ZMod (N + 2)))
    rw [sum_image fun a ha b hb e => (natCast_inj_of_lt
      ((mem_Ico.1 ha).2.trans (ZMod.val_lt k)) ((mem_Ico.1 hb).2.trans (ZMod.val_lt k))).1 e]
      at himg
    have htel : ∑ a ∈ Ico i.val k.val, d (a : ZMod (N + 2)) = n i - n k := by
      have := sum_Ico_sub (fun a : ℕ => -n (a : ZMod (N + 2))) hik
      simp only [ZMod.natCast_zmod_val] at this
      rw [← neg_sub_neg (n k) (n i), ← this]
      exact sum_congr rfl fun a _ => by rw [hd]; push_cast; ring
    rwa [htel] at himg
  have hdiff' : ∀ i k, |n i - n k| ≤ 1 := fun i k => by
    rcases le_total i.val k.val with h | h
    · exact hdiff i k h
    · rw [abs_sub_comm]; exact hdiff k i h
  refine ⟨fun h0 => ?_, ?_⟩
  · -- all differences from `n 0` have one sign, so they vanish
    have hsign : (∀ i, 0 ≤ n i - n 0) ∨ ∀ i, n i - n 0 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hcon
      have := (abs_le.1 (hdiff' b a)).2
      omega
    have hall : ∀ i, n i - n 0 = 0 := fun i => by
      rcases hsign with hs | hs
      · exact (sum_eq_zero_iff_of_nonneg fun k _ => hs k).1 h0 i (mem_univ i)
      · exact (sum_eq_zero_iff_of_nonpos fun k _ => hs k).1 h0 i (mem_univ i)
    have : ∀ i, n i = n 0 := fun i => sub_eq_zero.1 (hall i)
    simp [this] at h
  · rw [← add_sum_erase univ _ (mem_univ (0 : ZMod (N + 2))), sub_self, zero_add]
    have := card_nsmul_le_sum (univ.erase (0 : ZMod (N + 2))) (fun i => n i - n 0) (-1)
      fun i _ => (abs_le.1 (hdiff' i 0)).1
    simpa [card_erase_of_mem, ZMod.card] using this

/-- A vector annihilated by the chain rows that vanishes at the node zero is zero. -/
theorem cycle_kernel {K : Type*} [Field K] [CharZero K] {c : ZMod (N + 2) → K} (h0 : c 0 = 0)
    (h : ∀ k, k ≠ 0 → ∑ i, (cycleMatrix i k : K) * c i = 0) : c = 0 := by
  set d : ZMod (N + 2) → K := fun i => c (i + 1) - c i with hd
  have hstep : ∀ a : ℕ, a < N + 2 → d (a : ZMod (N + 2)) = d 0 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro ha
      have hne : ((a + 1 : ℕ) : ZMod (N + 2)) ≠ 0 := by
        rw [← Nat.cast_zero (R := ZMod (N + 2)), Ne, natCast_inj_of_lt ha (by omega)]
        omega
      have := h _ hne
      rw [sum_cycleMatrix_mul] at this
      rw [← ih (by omega)]
      simp only [hd, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this ⊢
      linear_combination -this
  have hconst : ∀ i, d i = d 0 := fun i => by
    rw [← ZMod.natCast_zmod_val i]
    exact hstep _ (ZMod.val_lt i)
  have hd0 : d 0 = 0 := by
    have hsum : ∑ i, d i = 0 := by
      simp only [hd, sum_sub_distrib]
      exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : ZMod (N + 2))) c)
    rw [sum_congr rfl fun i _ => hconst i, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      mul_eq_zero] at hsum
    exact hsum.resolve_left (Nat.cast_ne_zero.2 (by omega))
  funext i
  rw [Pi.zero_apply, ← ZMod.natCast_zmod_val i]
  induction i.val with
  | zero => simpa using h0
  | succ a ih =>
    have := hconst (a : ZMod (N + 2))
    rw [hd0] at this
    simp only [hd, ih, sub_zero] at this
    simpa using this

end LieAlgebra.FixedPointFreePair
