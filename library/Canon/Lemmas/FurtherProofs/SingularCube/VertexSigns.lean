/-
The signs of the edges of two cubes of resolutions.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Signs on the cube of resolutions

Along an edge of the cube `{0, 1}^N`, where the coordinate `i` of `v` is `1` and that of `u` is `0`,
Kronheimer and Mrowka use the sign of `∑ k ≥ i, v k`.  Khovanov uses the sign of the number of
`k < i` with `v k = 0`, if the two smoothings are exchanged.  The quotient of both signs is that of
a sign of `v` and one of `u`.

## Main definition

* `FurtherProofs.SingularCube.vertexExponent`: the exponents of these signs.

## Main result

* `FurtherProofs.SingularCube.neg_one_pow_vertexExponent`: the comparison.
-/

open Finset

namespace FurtherProofs.SingularCube

variable {N : ℕ}

/-- The number of the coordinates `1`, plus the number of the pairs of a coordinate `0` before a
coordinate `1`. -/
def vertexExponent (v : Fin N → Fin 2) : ℕ :=
  ∑ l, (v l : ℕ) * (1 + ∑ k ∈ Iio l, (1 - (v k : ℕ)))

/-- The exponents at both ends of an edge. -/
theorem vertexExponent_update {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    vertexExponent (Function.update u i 1) + ∑ l ∈ Ioi i, (u l : ℕ) =
      vertexExponent u + (1 + ∑ k ∈ Iio i, (1 - (u k : ℕ))) := by
  have h1 : ∑ l ∈ Ioi i, (u l : ℕ) = ∑ l, if i < l then (u l : ℕ) else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have h2 : (1 + ∑ k ∈ Iio i, (1 - (u k : ℕ))) =
      ∑ l, if l = i then 1 + ∑ k ∈ Iio l, (1 - (u k : ℕ)) else 0 := by simp
  rw [h1, h2, vertexExponent, vertexExponent, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy l i with hl | rfl | hl
  · rw [if_neg hl.not_gt, if_neg hl.ne, Function.update_of_ne hl.ne]
    congr 3
    exact sum_congr rfl fun k hk => by
      rw [Function.update_of_ne ((mem_Iio.1 hk).trans hl).ne]
  · rw [if_neg (lt_irrefl l), if_pos rfl, Function.update_self, h]
    simp only [Fin.val_one, one_mul, Fin.val_zero, zero_mul, zero_add, add_zero, add_right_inj]
    exact sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_Iio.1 hk).ne]
  · rw [if_pos hl, if_neg hl.ne', Function.update_of_ne hl.ne', add_zero]
    have h3 : ∑ k ∈ Iio l, (1 - (u k : ℕ)) =
        (∑ k ∈ Iio l, (1 - (Function.update u i 1 k : ℕ))) + 1 := by
      rw [← add_sum_erase _ _ (mem_Iio.2 hl), ← add_sum_erase _ (fun k => 1 -
        (Function.update u i 1 k : ℕ)) (mem_Iio.2 hl), h, Function.update_self]
      simp only [Fin.val_zero, Fin.val_one, Nat.sub_self, Nat.sub_zero, zero_add]
      rw [add_comm 1]
      exact congrArg (· + 1) <| sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (mem_erase.1 hk).1]
    rw [h3]
    ring

/-- **The two signs of an edge** differ by those of its ends. -/
theorem neg_one_pow_vertexExponent {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0) :
    (-1 : ℤ) ^ vertexExponent u *
        (-1) ^ (∑ k ∈ Ici i, (Function.update u i 1 k : ℕ)) =
      (-1) ^ vertexExponent (Function.update u i 1) * (-1) ^ (∑ k ∈ Iio i, (1 - (u k : ℕ))) := by
  have h1 : ∑ k ∈ Ici i, (Function.update u i 1 k : ℕ) = 1 + ∑ l ∈ Ioi i, (u l : ℕ) := by
    rw [← add_sum_erase _ _ (mem_Ici.2 le_rfl), Function.update_self, Fin.val_one]
    exact congrArg _ <| sum_congr (by ext; simp [lt_iff_le_and_ne, and_comm]) fun k hk => by
      rw [Function.update_of_ne (mem_Ioi.1 hk).ne']
  have h2 := vertexExponent_update h
  rw [h1, ← pow_add, ← pow_add]
  refine (neg_one_pow_congr ?_)
  rw [Nat.even_iff, Nat.even_iff]
  omega

end FurtherProofs.SingularCube
