/-
Fewer symmetries, clearer classes.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fewer symmetries, clearer classes

A finite group `G` shifts the points of a finite group `A` through a homomorphism `d`, and a
positive weight on `A` is summed over the orbits of a subgroup `H` of `G`. For a point `z` of `A`
the share of the orbit of `a + z` in the weights of the orbits of `a` and `a + z`, averaged over
`a`, says how easily the two orbits are mistaken for each other. It can only fall when the subgroup
gets smaller.

## Main definitions

* `FurtherNotions.ToricCode.orbitWeight`: the weight of an orbit.

## Main results

* `FurtherNotions.ToricCode.sum_share_le`: the comparison of a subgroup with the whole group.
-/

open Finset
open scoped Classical

namespace FurtherNotions.ToricCode

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype G]

/-- The weight of the orbit of `a` under the subgroup `H`. -/
noncomputable def orbitWeight (ω : A → ℝ) (d : G →+ A) (H : AddSubgroup G) (a : A) : ℝ :=
  ∑ x with x ∈ H, ω (a + d x)

variable {ω : A → ℝ} (d : G →+ A) (H : AddSubgroup G)

/-- The weight of an orbit is positive. -/
theorem orbitWeight_pos (hω : ∀ a, 0 < ω a) (a : A) : 0 < orbitWeight ω d H a :=
  sum_pos (fun _ _ => hω _) ⟨0, by simp [H.zero_mem]⟩

/-- The weight of an orbit does not change along the orbit. -/
theorem orbitWeight_add (a : A) {x : G} (hx : x ∈ H) :
    orbitWeight ω d H (a + d x) = orbitWeight ω d H a :=
  sum_equiv (Equiv.addLeft x) (fun y => by simp [H.add_mem_cancel_left hx]) fun y _ => by
    simp [add_assoc]

/-- The weights of the orbits of `H` add up to a multiple of the weight of an orbit of `G`. -/
theorem sum_orbitWeight (a : A) :
    ∑ x, orbitWeight ω d H (a + d x) = #{x | x ∈ H} * orbitWeight ω d ⊤ a := by
  simp only [orbitWeight, AddSubgroup.mem_top, filter_true]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addRight y) _ _ fun x => by
    simp [add_assoc]

variable [Fintype A]

/-- A mean over points is a mean over orbits. -/
theorem card_mul_sum {φ : A → ℝ} (hφ : ∀ x ∈ H, ∀ a, φ (a + d x) = φ a) :
    #{x | x ∈ H} * ∑ a, ω a * φ a = ∑ a, orbitWeight ω d H a * φ a := by
  simp only [orbitWeight, sum_mul]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => (Fintype.sum_equiv (Equiv.addRight (d x)) _ _ fun a => by
    simp [hφ x (mem_filter.1 hx).2]).symm

/-- **Fewer symmetries keep orbits apart.** The share of the orbit of `a + z` in the weights of the
orbits of `a` and `a + z`, averaged over `a`, is at most as large for a subgroup as for the whole
group. -/
theorem sum_share_le (hω : ∀ a, 0 < ω a) (z : A) :
    ∑ a, ω a * (orbitWeight ω d H (a + z) / (orbitWeight ω d H a + orbitWeight ω d H (a + z))) ≤
      ∑ a, ω a *
        (orbitWeight ω d ⊤ (a + z) / (orbitWeight ω d ⊤ a + orbitWeight ω d ⊤ (a + z))) := by
  -- the weights of two orbits, joined
  set f : AddSubgroup G → A → ℝ := fun K a => orbitWeight ω d K a *
    (orbitWeight ω d K (a + z) / (orbitWeight ω d K a + orbitWeight ω d K (a + z))) with hf
  have hpos := fun K => orbitWeight_pos (ω := ω) d K hω
  have hf' : ∀ K a, f K a = orbitWeight ω d K a -
      orbitWeight ω d K a ^ 2 / (orbitWeight ω d K a + orbitWeight ω d K (a + z)) := fun K a => by
    have := (add_pos (hpos K a) (hpos K (a + z))).ne'
    simp only [hf]
    field_simp
    ring
  have hmean : ∀ K : AddSubgroup G, #{x | x ∈ K} * ∑ a, ω a * (orbitWeight ω d K (a + z) /
      (orbitWeight ω d K a + orbitWeight ω d K (a + z))) = ∑ a, f K a := fun K =>
    card_mul_sum d K fun x hx a => by
      rw [add_right_comm, orbitWeight_add d K _ hx, orbitWeight_add d K _ hx]
  have hstep : ∀ a, ∑ x, f H (a + d x) ≤ #{x | x ∈ H} * f ⊤ a := fun a => by
    have hc : (0 : ℝ) < #{x | x ∈ H} := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [H.zero_mem]⟩)
    have h1 := sum_orbitWeight (ω := ω) d H a
    have h2 := sum_orbitWeight (ω := ω) d H (a + z)
    have h := sq_sum_div_le_sum_sq_div (univ : Finset G)
      (fun x => orbitWeight ω d H (a + d x)) (g := fun x =>
        orbitWeight ω d H (a + d x) + orbitWeight ω d H (a + z + d x))
      fun x _ => add_pos (hpos H _) (hpos H _)
    rw [sum_add_distrib, h1, h2, ← mul_add, mul_pow, pow_two (#{x | x ∈ H} : ℝ), mul_assoc,
      mul_div_mul_left _ _ hc.ne', mul_div_assoc] at h
    simp only [hf', add_right_comm a _ z, sum_sub_distrib, h1, mul_sub]
    linarith
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hH : (0 : ℝ) < #{x | x ∈ H} := Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [H.zero_mem]⟩)
  have hsum : Fintype.card G * ∑ a, f H a ≤ #{x | x ∈ H} * ∑ a, f ⊤ a :=
    calc _ = ∑ x : G, ∑ a, f H (a + d x) := by
          rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addRight (d x)) (f H)).symm
      _ = ∑ a, ∑ x, f H (a + d x) := sum_comm
      _ ≤ ∑ a, #{x | x ∈ H} * f ⊤ a := sum_le_sum fun a _ => hstep a
      _ = _ := (mul_sum _ _ _).symm
  have h1 := hmean H
  have h2 := hmean ⊤
  simp only [AddSubgroup.mem_top, filter_true, card_univ] at h2
  rw [← h1, ← h2, mul_left_comm] at hsum
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hsum hH) hG

end FurtherNotions.ToricCode
