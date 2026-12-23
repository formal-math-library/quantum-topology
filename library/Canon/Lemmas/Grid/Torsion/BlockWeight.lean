/-
Weights on the squares of a grid diagram with vanishing sums over rows and columns.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights with vanishing line sums

For a function on the squares whose sums over all rows and columns vanish the total over a
rectangle is the change of a function of the state.  For a diagram of a knot any function on the
squares without markings extends to such weights, positive at the `O`s.

## Main definitions

* `Grid.weightPotential`: the function of the state.

## Main results

* `Grid.weightPotential_sub_swap`: its change along a rectangle.
* `Grid.Diagram.exists_lineSum_eq_zero`: the extension.
-/

namespace Grid

open Finset

variable {n : ℕ}

/-- The sum of the weights above and to the right of the points of a state. -/
def weightPotential (w : Fin n → Fin n → ℤ) (x : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, ∑ c, ∑ r, if i ≤ c ∧ x i ≤ r then w c r else 0

/-- **The change of the potential along a rectangle** is the total weight of its squares. -/
theorem weightPotential_sub_swap (w : Fin n → Fin n → ℤ) (hrow : ∀ r, ∑ c, w c r = 0)
    (hcol : ∀ c, ∑ r, w c r = 0) (x : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    weightPotential w x - weightPotential w (x * Equiv.swap a b) =
      ∑ c, ∑ r, if InArc a b c ∧ InArc (x a) (x b) r then w c r else 0 := by
  have hx : x a ≠ x b := fun h => hab (x.injective h)
  have harc : ∀ {a b : Fin n}, a ≠ b → ∀ c, (if InArc a b c then (1 : ℤ) else 0) =
      (if a ≤ c then 1 else 0) - (if b ≤ c then 1 else 0) + if b < a then 1 else 0 := by
    intro a b h c
    simp only [InArc]
    split_ifs <;> omega
  unfold weightPotential
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_add a b hab (fun i ⟨ha, hb⟩ => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb, sub_self])]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have key : ∀ c r, (if InArc a b c ∧ InArc (x a) (x b) r then w c r else 0) =
      ((if a ≤ c ∧ x a ≤ r then w c r else 0) - (if a ≤ c ∧ x b ≤ r then w c r else 0) +
        ((if b ≤ c ∧ x b ≤ r then w c r else 0) - (if b ≤ c ∧ x a ≤ r then w c r else 0))) +
        ((if b < a then (1 : ℤ) else 0) * ((if InArc (x a) (x b) r then 1 else 0) * w c r) +
          (if x b < x a then (1 : ℤ) else 0) *
            (((if a ≤ c then 1 else 0) - (if b ≤ c then 1 else 0)) * w c r)) := by
    intro c r
    have h1 := harc hab c
    have h2 := harc hx r
    have h : ∀ (p q : Prop) [Decidable p] [Decidable q], (if p ∧ q then w c r else 0) =
        (if p then (1 : ℤ) else 0) * (if q then (1 : ℤ) else 0) * w c r := by
      intro p q _ _
      split_ifs <;> simp_all
    simp only [h, h1, h2]
    ring
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => key c r]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun c r => (if InArc (x a) (x b) r then (1 : ℤ) else 0) * w c r)]
  simp [hrow, hcol]

/-- A function with total zero is a difference along a cycle through everything. -/
theorem exists_eq_sub_of_sameCycle [NeZero n] (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, p.SameCycle i j) (d : Fin n → ℤ) (hd : ∑ i, d i = 0) :
    ∃ a : Fin n → ℤ, ∀ i, a (p i) - a i = d i := by
  set N := Function.minimalPeriod p (0 : Fin n)
  have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts p.injective 0)
  have hbij : Function.Bijective fun j : Fin N => (⇑p)^[j] 0 := by
    refine ⟨fun i j h => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 h), fun i => ?_⟩
    obtain ⟨j, -, -, hj⟩ := (hp 0 i).exists_pow_eq'' 
    refine ⟨⟨j % N, Nat.mod_lt _ hN⟩, ?_⟩
    simp only [N, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hj]
  set e := Equiv.ofBijective _ hbij
  refine ⟨fun i => ∑ j ∈ range (e.symm i : ℕ), d ((⇑p)^[j] 0), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  have hpe : p (e j) = (⇑p)^[(j : ℕ) + 1] 0 := (Function.iterate_succ_apply' _ _ _).symm
  simp only [Equiv.symm_apply_apply]
  rcases Nat.lt_or_ge ((j : ℕ) + 1) N with h | h
  · have : p (e j) = e ⟨j + 1, h⟩ := hpe
    rw [this, Equiv.symm_apply_apply, Finset.sum_range_succ, add_sub_cancel_left]
    rfl
  · have hj : (j : ℕ) + 1 = N := le_antisymm j.2 h
    have : p (e j) = e ⟨0, hN⟩ := by
      rw [hpe, hj]
      exact Function.iterate_minimalPeriod
    rw [this, Equiv.symm_apply_apply, Finset.sum_range_zero, zero_sub, neg_eq_iff_add_eq_zero]
    have h2 := Finset.sum_range_succ (fun j => d ((⇑p)^[j] 0)) j
    rw [hj, ← Fin.sum_univ_eq_sum_range fun j => d ((⇑p)^[j] 0)] at h2
    exact h2.symm.trans ((e.sum_comp d).trans hd)

namespace Diagram

/-- **Weights with vanishing line sums** can be prescribed at all squares without markings, and
be positive at the `O`s. -/
theorem exists_lineSum_eq_zero (G : Diagram n) (hG : ∀ i j, G.next.SameCycle i j)
    (b : Fin n → Fin n → ℤ) :
    ∃ w : Fin n → Fin n → ℤ, (∀ r, ∑ c, w c r = 0) ∧ (∀ c, ∑ r, w c r = 0) ∧
      (∀ c r, r ≠ G.O c → r ≠ G.X c → w c r = b c r) ∧ ∀ c, 1 ≤ w c (G.O c) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨b, fun r => r.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  set b' : Fin n → Fin n → ℤ := fun c r => if r = G.O c ∨ r = G.X c then 0 else b c r
  obtain ⟨a, ha⟩ := exists_eq_sub_of_sameCycle G.next hG
    (fun c => ∑ r, b' (G.next c) r - ∑ c', b' c' (G.O c)) (by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp G.next fun c => ∑ r, b' c r,
        Equiv.sum_comp G.O fun r => ∑ c, b' c r, Finset.sum_comm, sub_self])
  set a' : Fin n → ℤ := fun c => (1 + ∑ i, |a i|) - a c
  refine ⟨fun c r => b' c r + (if r = G.O c then a' c else 0) -
    (if r = G.X c then a' c + ∑ r, b' c r else 0), fun r => ?_, fun c => ?_, fun c r h1 h2 => ?_,
    fun c => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    obtain ⟨c, rfl⟩ := G.O.surjective r
    rw [Finset.sum_eq_single c (fun i _ hi => if_neg fun h => hi (G.O.injective h).symm) (by simp),
      Finset.sum_eq_single (G.next c) (fun i _ hi => if_neg fun h => hi (by
        rw [Diagram.next, Equiv.Perm.mul_apply, h]
        simp)) (by simp), if_pos rfl, if_pos (by simp [Diagram.next])]
    simp only [a']
    linarith [ha c]
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' univ (G.O c),
      Finset.sum_ite_eq' univ (G.X c), if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    ring
  · simp only [b', if_neg h1, if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩)]
    ring
  · simp only [b', if_neg (G.O_ne_X c), true_or, if_true, a']
    have : |a c| ≤ ∑ i, |a i| := Finset.single_le_sum (f := fun i => |a i|)
      (fun i _ => abs_nonneg _) (mem_univ c)
    linarith [le_abs_self (a c)]

end Diagram

end Grid
