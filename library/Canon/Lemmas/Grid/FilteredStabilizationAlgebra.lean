/-
The noncommutative algebra of the filtered stabilization maps: resolvents of rectangle counts.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The algebra of the filtered stabilization maps

In the proof that a stabilization does not change the filtered quasi-isomorphism type of the grid
complex (Section 3.2 of Manolescu, Ozsváth, Szabó and Thurston), the maps between the complex of
the stabilized diagram and that of the original diagram count domains of arbitrary complexity.
These maps are *resolvents* of counts of empty rectangles of the stabilized diagram, and that they
are chain maps follows, by noncommutative algebra, from the quadratic relations between these
counts.  This file contains the algebra; it does not mention grid diagrams.

## The setting

The four cells of the `2 × 2` block of the stabilization share a corner, *the point*: the cell
of the `O` of the new column, the cell of the `X` of the new column, the cell of the `X` next to
the `O`, and an empty cell.  The elements of a ring `R` (the endomorphisms of the free module on
the generators of the stabilized diagram) are

* `e`, an idempotent: the projection to the generators through the point;
* the counts of the empty rectangles according to the cells of the block that they contain:
  `D0` (none), `Oo` (only the `O`), `P` (only the `X` of the new column), `Xq` (only the other
  `X`), `Q` (only the empty cell), `To` (the `X` of the new column and the empty cell), `Bo` (the
  `O` and the other `X`), `Le` (the `O` and the `X` of the new column), `Ri` (the other `X` and
  the empty cell), `In` (all four); the variable of the `O` of the block is not recorded;
* `V1`, the variable of the `O` of the block, and `V2`, `W`, two other variables.

The differential of the stabilized diagram is
`D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In)`, and `Grid.StabRelations` lists the
relations between the ten counts that hold for both patterns of the block; `Grid.StabShape`
lists the shapes with respect to `e` that hold for both patterns.  A rectangle that joins a
generator through the point and another generator contains exactly one cell of the block, which
gives the shapes of `Q`, `Oo`, `P`, `Xq` with respect to `e`; they depend on the pattern
(`Grid.StabBlockOne`, `Grid.StabBlockTwo`), and the relations of the second pattern are those of
the first pattern in the opposite ring.

## Main results

* `Grid.StabBlockOne.mul_differential`, `Grid.StabBlockOne.differential_mul`: for the first
  pattern and the inverse `G` of `1 - Ri * Le`, the element `e - P * G * Bo` intertwines the
  differential of the stabilized diagram with `D0 * e - P * Bo * G * Q`, and `P * G`
  anticommutes with them up to the multiple `V2 - V1` of the former.
* `Grid.StabBlockOne.comp_differential`: hence a linear map `E` that identifies `V1` with `V2`
  and carries `D0 - P * Bo * G * Q`, on the generators through the point, to an endomorphism `d`
  gives the map `E ∘ P ∘ G`, which anticommutes with the differentials.
* `Grid.StabBlockTwo.differential_mul`, `Grid.StabBlockTwo.differential_comp`: for the second
  pattern and the inverse `G` of `1 - Le * Ri`, the map `(1 - Bo ∘ G ∘ P) ∘ s` is a chain map,
  for a linear map `s` into the generators through the point that carries `d` to
  `D0 - Q * Bo * G * P`.
-/

open Finset

namespace Grid

variable {R : Type*} [Ring R]

/-! ### Resolvents -/

/-- An element that commutes with `K` commutes with the inverse `G` of `1 - K`. -/
theorem resolvent_comm {K G T : R} (h1 : G - K * G = 1) (h2 : G - G * K = 1)
    (hT : T * K = K * T) : T * G = G * T := by
  linear_combination (norm := noncomm_ring) -h2 * (T * G) + (G * T) * h1 + G * hT * G

/-- An element that kills `K` from the left is not changed by the inverse `G` of `1 - K`. -/
theorem mul_resolvent_of_mul_eq_zero {K G T : R} (h1 : G - K * G = 1) (hT : T * K = 0) :
    T * G = T := by
  linear_combination (norm := noncomm_ring) T * h1 + hT * G

/-- An element that kills `K` from the right is not changed by the inverse `G` of `1 - K`. -/
theorem resolvent_mul_of_mul_eq_zero {K G T : R} (h2 : G - G * K = 1) (hT : K * T = 0) :
    G * T = T := by
  linear_combination (norm := noncomm_ring) h2 * T + G * hT

/-- The geometric sum of a nilpotent element `K` is a left inverse of `1 - K`. -/
theorem geom_sum_sub_mul_geom_sum {K : R} {m : ℕ} (hK : K ^ m = 0) :
    ∑ j ∈ range m, K ^ j - K * ∑ j ∈ range m, K ^ j = 1 := by
  have h := mul_neg_geom_sum K m
  rw [hK, sub_zero, sub_mul, one_mul] at h
  exact h

/-- The geometric sum of a nilpotent element `K` is a right inverse of `1 - K`. -/
theorem geom_sum_sub_geom_sum_mul {K : R} {m : ℕ} (hK : K ^ m = 0) :
    ∑ j ∈ range m, K ^ j - (∑ j ∈ range m, K ^ j) * K = 1 := by
  have h := geom_sum_mul_neg K m
  rw [hK, sub_zero, mul_sub, mul_one] at h
  exact h

/-- If `a * K ^ (j + 1) * b = 0` for all `j`, for a nilpotent element `K`, then the geometric sum
of `K` can be omitted from `a * (∑ j ∈ range m, K ^ j) * b`. -/
theorem mul_geom_sum_mul_eq {K a b : R} {m : ℕ} (hK : K ^ m = 0)
    (hab : ∀ j, a * K ^ (j + 1) * b = 0) : a * (∑ j ∈ range m, K ^ j) * b = a * b := by
  rw [mul_sum, sum_mul]
  rcases m with _ | m
  · have h10 : (1 : R) = 0 := by rw [← pow_zero K, hK]
    rw [range_zero, sum_empty, ← mul_one (a * b), h10, mul_zero]
  · rw [sum_range_succ', pow_zero, mul_one, sum_eq_zero fun j _ => hab j, zero_add]

/-! ### The relations between the blocks -/

/-- The relations between the counts of empty rectangles of a stabilized diagram that the proof
for the first pattern uses, for the idempotent `e` of the generators through the point: `dd` is
the count `D0`, the counts `B0 = Q` and `B1 = Oo` vanish on the image of `1 - e` and map into it,
the counts `A1 = P` and `A2 = Xq` vanish on the image of `e` and map into it, and `G` is the
inverse of `1 - Ri * Le`. -/
structure StabSplit (e dd B0 B1 A1 A2 To Ri Le Bo In V1 V2 W G : R) : Prop where
  e_e : e * e = e
  e_dd : e * dd = dd * e
  e_B0 : e * B0 = 0
  B0_e : B0 * e = B0
  e_B1 : e * B1 = 0
  e_A1 : e * A1 = A1
  A1_e : A1 * e = 0
  e_A2 : e * A2 = A2
  e_To : e * To = 0
  e_Ri : e * Ri = 0
  Ri_e : Ri * e = 0
  e_Le : e * Le = 0
  Le_e : Le * e = 0
  e_Bo : e * Bo = 0
  Bo_e : Bo * e = 0
  e_In : e * In = 0
  V1_e : V1 * e = e * V1
  V1_A1 : V1 * A1 = A1 * V1
  V1_Ri : V1 * Ri = Ri * V1
  V1_Le : V1 * Le = Le * V1
  V1_Bo : V1 * Bo = Bo * V1
  W_Le : W * Le = Le * W
  A1_B0 : A1 * B0 = V2 * e
  A1_B1 : A1 * B1 = -e
  dd_A1 : dd * A1 + A1 * dd = 0
  dd_Ri : dd * Ri + Ri * dd + B0 * A2 = -(W * (1 - e))
  dd_Le : dd * Le + Le * dd + B1 * A1 = -(1 - e)
  dd_Bo : dd * Bo + Bo * dd + B1 * A2 = 1 - e
  A1_Bo : A1 * Bo + A2 * Le = 0
  Bo_B0 : Bo * B0 + Ri * B1 = 0
  Le_B0 : Le * B0 + To * B1 = 0
  A1_To : A1 * To = 0
  A1_Le : A1 * Le = 0
  A1_In : A1 * In = 0
  Ri_Ri : Ri * Ri = 0
  Le_Le : Le * Le = 0
  Bo_Bo : Bo * Bo = 0
  Le_B1 : Le * B1 = 0
  Bo_B1 : Bo * B1 = 0
  To_Ri : To * Ri + Ri * To = 0
  To_Le : To * Le + Le * To = 0
  Ri_Bo : Ri * Bo + Bo * Ri = 0
  Le_Bo : Le * Bo + Bo * Le = 0
  In_Ri : In * Ri + Ri * In = 0
  In_Le : In * Le + Le * In = 0
  Bo_In : Bo * In + In * Bo = 0
  sum_In : dd * In + In * dd + To * Bo + Bo * To + Ri * Le + Le * Ri = 0
  G_left : G - Ri * Le * G = 1
  G_right : G - G * (Ri * Le) = 1

namespace StabSplit

variable {e dd B0 B1 A1 A2 To Ri Le Bo In V1 V2 W G : R}
  (h : StabSplit e dd B0 B1 A1 A2 To Ri Le Bo In V1 V2 W G)
include h

/-- The inverse `G` fixes the image of `e`. -/
theorem G_e : G * e = e :=
  resolvent_mul_of_mul_eq_zero h.G_right (by rw [mul_assoc, h.Le_e, mul_zero])

/-- `Ri G = Ri`, as `Ri Ri = 0`. -/
theorem Ri_G : Ri * G = Ri :=
  mul_resolvent_of_mul_eq_zero h.G_left (by rw [← mul_assoc, h.Ri_Ri, zero_mul])

/-- `G Le = Le`, as `Le Le = 0`. -/
theorem G_Le : G * Le = Le :=
  resolvent_mul_of_mul_eq_zero h.G_right (by rw [mul_assoc, h.Le_Le, mul_zero])

/-- `G B1 = B1`, as `Le B1 = 0`. -/
theorem G_B1 : G * B1 = B1 :=
  resolvent_mul_of_mul_eq_zero h.G_right (by rw [mul_assoc, h.Le_B1, mul_zero])

/-- `G A1 = A1`, as `A1` maps into the image of `e`. -/
theorem G_A1 : G * A1 = A1 :=
  resolvent_mul_of_mul_eq_zero h.G_right (by rw [← h.e_A1, mul_assoc, ← mul_assoc Le, h.Le_e,
    zero_mul, mul_zero])

/-- `G A2 = A2`, as `A2` maps into the image of `e`. -/
theorem G_A2 : G * A2 = A2 :=
  resolvent_mul_of_mul_eq_zero h.G_right (by rw [← h.e_A2, mul_assoc, ← mul_assoc Le, h.Le_e,
    zero_mul, mul_zero])

/-- `To` commutes with `G`. -/
theorem To_G : To * G = G * To :=
  resolvent_comm h.G_left h.G_right (by
    linear_combination (norm := noncomm_ring) h.To_Ri * Le - Ri * h.To_Le)

/-- `Bo` commutes with `G`. -/
theorem Bo_G : Bo * G = G * Bo :=
  resolvent_comm h.G_left h.G_right (by
    linear_combination (norm := noncomm_ring) h.Ri_Bo * Le - Ri * h.Le_Bo)

/-- `In` commutes with `G`. -/
theorem In_G : In * G = G * In :=
  resolvent_comm h.G_left h.G_right (by
    linear_combination (norm := noncomm_ring) h.In_Ri * Le - Ri * h.In_Le)

/-- `V1` commutes with `G`. -/
theorem V1_G : V1 * G = G * V1 :=
  resolvent_comm h.G_left h.G_right (by
    linear_combination (norm := noncomm_ring) h.V1_Ri * Le + Ri * h.V1_Le)

/-- `K B0 = -To Bo B0`. -/
theorem K_B0 : Ri * Le * B0 = -(To * Bo * B0) := by
  linear_combination (norm := noncomm_ring) Ri * h.Le_B0 - h.To_Ri * B1 + To * h.Bo_B0

/-- `A1 G B0 = V2 e`. -/
theorem A1_G_B0 : A1 * G * B0 = V2 * e := by
  have h1 : G * B0 = B0 - To * G * Bo * B0 := by
    linear_combination (norm := noncomm_ring) h.G_right * B0 + G * h.K_B0 + h.To_G * Bo * B0
  rw [mul_assoc, h1, mul_sub, h.A1_B0, ← mul_assoc, ← mul_assoc, ← mul_assoc, h.A1_To]
  noncomm_ring

/-- The commutator of `dd` with `K = Ri Le`. -/
theorem dd_K : dd * (Ri * Le) - Ri * Le * dd =
    -(W * Le) + B0 * A1 * Bo + Ri - Bo * B0 * A1 := by
  linear_combination (norm := noncomm_ring) h.dd_Ri * Le - Ri * h.dd_Le - B0 * h.A1_Bo
    + h.Bo_B0 * A1 + W * h.e_Le - h.Ri_e

/-- The commutator of `G` with `dd`. -/
theorem G_dd : G * dd - dd * G = -(G * (dd * (Ri * Le) - Ri * Le * dd) * G) := by
  linear_combination (norm := noncomm_ring) -(G * dd) * h.G_left + h.G_right * (dd * G)

/-- `A1 G` past `dd`. -/
theorem A1_G_dd : A1 * G * dd =
    -(dd * A1 * G) - V2 * A1 * Bo * G - A1 * G * Ri + A1 * Bo * G * B0 * A1 * G := by
  linear_combination (norm := noncomm_ring) A1 * h.G_dd - A1 * G * h.dd_K * G + h.dd_A1 * G
    + A1 * G * h.W_Le * G + A1 * h.G_Le * W * G + h.A1_Le * W * G
    - h.A1_G_B0 * A1 * Bo * G - V2 * h.e_A1 * Bo * G - A1 * G * h.Ri_G
    - A1 * h.Bo_G * B0 * A1 * G

/-- `A1 G In = 0`. -/
theorem A1_G_In : A1 * G * In = 0 := by
  linear_combination (norm := noncomm_ring) -A1 * h.In_G + h.A1_In * G

/-- `A1 G V1 = V1 A1 G`. -/
theorem A1_G_V1 : A1 * G * V1 = V1 * A1 * G := by
  linear_combination (norm := noncomm_ring) -A1 * h.V1_G - h.V1_A1 * G

/-- **The element `A1 G`** anticommutes, up to the multiple `V2 - V1` of `e - A1 G Bo`, with the
sum of all the blocks (the differential of the stabilized diagram) and the element
`dd e - A1 Bo G B0` (the differential on the image of `e`). -/
theorem differential_mul :
    (dd * e - A1 * Bo * G * B0) * (A1 * G) +
        A1 * G * (dd + B0 + V1 * B1 + A1 + A2 + To + Ri + V1 * Bo + V1 * Le + V1 * In) =
      (V2 - V1) * (e - A1 * G * Bo) := by
  have p1 : A1 * G * (V1 * B1) = -(V1 * e) := by
    linear_combination (norm := noncomm_ring) h.A1_G_V1 * B1 + V1 * A1 * h.G_B1 + V1 * h.A1_B1
  have p2 : A1 * G * A1 = 0 := by
    linear_combination (norm := noncomm_ring) A1 * h.G_A1 - A1 * h.e_A1 + h.A1_e * A1
  have p3 : A1 * G * A2 = 0 := by
    linear_combination (norm := noncomm_ring) A1 * h.G_A2 - A1 * h.e_A2 + h.A1_e * A2
  have p4 : A1 * G * To = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * h.To_G + h.A1_To * G
  have p5 : A1 * G * (V1 * Bo) = V1 * A1 * G * Bo := by
    linear_combination (norm := noncomm_ring) h.A1_G_V1 * Bo
  have p6 : A1 * G * (V1 * Le) = 0 := by
    linear_combination (norm := noncomm_ring) h.A1_G_V1 * Le + V1 * A1 * h.G_Le + V1 * h.A1_Le
  have p7 : A1 * G * (V1 * In) = 0 := by
    linear_combination (norm := noncomm_ring) h.A1_G_V1 * In + V1 * h.A1_G_In
  have p8 : V2 * A1 * Bo * G = V2 * A1 * G * Bo := by
    linear_combination (norm := noncomm_ring) V2 * A1 * h.Bo_G
  linear_combination (norm := noncomm_ring) h.A1_G_dd + h.A1_G_B0 + p1 + p2 + p3 + p4 + p5 + p6
    + p7 - p8 + dd * h.e_A1 * G

/-- `A1 G Bo To = A1 - A1 G`. -/
theorem A1_G_Bo_To : A1 * G * Bo * To = A1 - A1 * G := by
  have q1 : A1 * Bo * G * In = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * Bo * h.In_G + A1 * h.Bo_In * G
      - h.A1_In * Bo * G
  have q2 : A1 * G * Ri * In = 0 := by
    linear_combination (norm := noncomm_ring) A1 * G * h.In_Ri - h.A1_G_In * Ri
  have q3 : A1 * G * dd * In = 0 := by
    linear_combination (norm := noncomm_ring) h.A1_G_dd * In - dd * h.A1_G_In
      - V2 * q1 - q2 + A1 * Bo * G * B0 * h.A1_G_In
  have q4 : A1 * G * To * Bo = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * h.To_G * Bo + h.A1_To * G * Bo
  have q5 : A1 * G * Le * Ri = 0 := by
    linear_combination (norm := noncomm_ring) A1 * h.G_Le * Ri + h.A1_Le * Ri
  linear_combination (norm := noncomm_ring) A1 * G * h.sum_In - q3 - h.A1_G_In * dd - q4 - q5
    + A1 * h.G_right

/-- **The element `e - A1 G Bo`** intertwines the sum of all the blocks (the differential of the
stabilized diagram) with the element `dd e - A1 Bo G B0` (the differential on the image of
`e`). -/
theorem mul_differential :
    (e - A1 * G * Bo) * (dd + B0 + V1 * B1 + A1 + A2 + To + Ri + V1 * Bo + V1 * Le + V1 * In) =
      (dd * e - A1 * Bo * G * B0) * (e - A1 * G * Bo) := by
  have r1 : e * (V1 * B1) = 0 := by
    linear_combination (norm := noncomm_ring) -h.V1_e * B1 + V1 * h.e_B1
  have r2 : e * (V1 * Bo) = 0 := by
    linear_combination (norm := noncomm_ring) -h.V1_e * Bo + V1 * h.e_Bo
  have r3 : e * (V1 * Le) = 0 := by
    linear_combination (norm := noncomm_ring) -h.V1_e * Le + V1 * h.e_Le
  have r4 : e * (V1 * In) = 0 := by
    linear_combination (norm := noncomm_ring) -h.V1_e * In + V1 * h.e_In
  have s1 : A1 * G * Bo * (V1 * B1) = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * h.V1_Bo * B1 + A1 * G * V1 * h.Bo_B1
  have s2 : A1 * G * Bo * A1 = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * Bo * h.e_A1 + A1 * G * h.Bo_e * A1
  have s3 : A1 * G * Bo * A2 = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * Bo * h.e_A2 + A1 * G * h.Bo_e * A2
  have s4 : A1 * G * Bo * (V1 * Bo) = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * h.V1_Bo * Bo + A1 * G * V1 * h.Bo_Bo
  have s5 : A1 * G * Bo * (V1 * Le) = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * h.V1_Bo * Le + A1 * G * V1 * h.Le_Bo
      - h.A1_G_V1 * Le * Bo - V1 * A1 * h.G_Le * Bo - V1 * h.A1_Le * Bo
  have s6 : A1 * G * Bo * (V1 * In) = 0 := by
    linear_combination (norm := noncomm_ring) -A1 * G * h.V1_Bo * In + A1 * G * V1 * h.Bo_In
      - h.A1_G_V1 * In * Bo - V1 * h.A1_G_In * Bo
  have s7 : A1 * G * Bo * B0 = A1 * Bo * G * B0 := by
    linear_combination (norm := noncomm_ring) -A1 * h.Bo_G * B0
  have s8 : A1 * Bo * G * Bo = 0 := by
    linear_combination (norm := noncomm_ring) A1 * h.Bo_G * Bo + A1 * G * h.Bo_Bo
  have s9 : A1 * G * (dd * Bo + Bo * dd) = A1 * G + A2 := by
    linear_combination (norm := noncomm_ring) A1 * G * h.dd_Bo - A1 * h.G_e - h.A1_e
      - A1 * h.G_B1 * A2 - h.A1_B1 * A2 + h.e_A2
  linear_combination (norm := noncomm_ring) h.e_B0 + r1 + h.e_A1 + h.e_A2 + h.e_To + h.e_Ri + r2
    + r3 + r4 - s1 - s2 - s3 - s4 - s5 - s6 - s7 - dd * h.e_e + dd * h.e_A1 * G * Bo
    + A1 * Bo * G * h.B0_e + h.e_dd + h.A1_G_dd * Bo - V2 * s8 - A1 * G * h.Ri_Bo - s9
    - h.A1_G_Bo_To

end StabSplit


/-! ### The relations between the counts -/

/-- The relations between the counts of empty rectangles of a stabilized diagram that hold for
both patterns of the block and do not mention the generators through the point: the variable
`V1` commutes with the counts, the variable `W` with `Le`, and the quadratic relations hold, the
components of the square of the count of all empty rectangles with formal weights on the four
cells of the block, named by the multiplicities of the cell of the `O`, of the cell of the `X`
of the new column, of the cell of the other `X` and of the empty cell. -/
structure StabRelations (D0 Oo P Xq Q To Bo Le Ri In V1 V2 W : R) : Prop where
  V1_Oo : V1 * Oo = Oo * V1
  V1_P : V1 * P = P * V1
  V1_Bo : V1 * Bo = Bo * V1
  V1_Le : V1 * Le = Le * V1
  V1_Ri : V1 * Ri = Ri * V1
  V1_In : V1 * In = In * V1
  W_Le : W * Le = Le * W
  rel_0100 : D0 * P + P * D0 = 0
  rel_0101 : D0 * To + To * D0 + P * Q + Q * P = V2
  rel_0011 : D0 * Ri + Ri * D0 + Q * Xq + Xq * Q = -W
  rel_1100 : D0 * Le + Le * D0 + Oo * P + P * Oo = -1
  rel_1010 : D0 * Bo + Bo * D0 + Oo * Xq + Xq * Oo = 1
  rel_1110 : P * Bo + Bo * P + Xq * Le + Le * Xq = 0
  rel_1011 : Bo * Q + Q * Bo + Ri * Oo + Oo * Ri = 0
  rel_1101 : Le * Q + Q * Le + To * Oo + Oo * To = 0
  rel_0201 : P * To + To * P = 0
  rel_1200 : P * Le + Le * P = 0
  rel_1211 : P * In + In * P = 0
  rel_0022 : Ri * Ri = 0
  rel_2200 : Le * Le = 0
  rel_2020 : Bo * Bo = 0
  rel_2100 : Oo * Le + Le * Oo = 0
  rel_2010 : Oo * Bo + Bo * Oo = 0
  rel_0112 : To * Ri + Ri * To = 0
  rel_1201 : To * Le + Le * To = 0
  rel_1021 : Ri * Bo + Bo * Ri = 0
  rel_2110 : Le * Bo + Bo * Le = 0
  rel_1122 : In * Ri + Ri * In = 0
  rel_2211 : In * Le + Le * In = 0
  rel_2121 : Bo * In + In * Bo = 0
  rel_1111 : D0 * In + In * D0 + To * Bo + Bo * To + Ri * Le + Le * Ri = 0

/-- The shapes, for both patterns of the block, of the counts with respect to the projection `e`
to the generators through the point: `e` is idempotent and commutes with the count `D0` and with
the variables, and the counts `To`, `Bo`, `Le`, `Ri`, `In` of the rectangles with the point
inside a side or in the interior vanish on the image of `e` and map into that of `1 - e`. -/
structure StabShape (e D0 To Bo Le Ri In V1 V2 W : R) : Prop where
  e_e : e * e = e
  e_D0 : e * D0 = D0 * e
  e_To : e * To = 0
  To_e : To * e = 0
  e_Bo : e * Bo = 0
  Bo_e : Bo * e = 0
  e_Le : e * Le = 0
  Le_e : Le * e = 0
  e_Ri : e * Ri = 0
  Ri_e : Ri * e = 0
  e_In : e * In = 0
  In_e : In * e = 0
  V1_e : V1 * e = e * V1
  V2_e : V2 * e = e * V2
  W_e : W * e = e * W

/-- The first pattern of the block: besides `Grid.StabRelations` and `Grid.StabShape`, the
counts `Q` and `Oo` vanish on the image of `1 - e` and map into it, and the counts `P` and `Xq`
vanish on the image of `e` and map into it. -/
structure StabBlockOne (e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W : R) : Prop
    extends StabRelations D0 Oo P Xq Q To Bo Le Ri In V1 V2 W,
      StabShape e D0 To Bo Le Ri In V1 V2 W where
  e_Q : e * Q = 0
  Q_e : Q * e = Q
  e_Oo : e * Oo = 0
  Oo_e : Oo * e = Oo
  e_P : e * P = P
  P_e : P * e = 0
  e_Xq : e * Xq = Xq
  Xq_e : Xq * e = 0

/-- The second pattern of the block: besides `Grid.StabRelations` and `Grid.StabShape`, the
counts `Q` and `Oo` vanish on the image of `e` and map into it, and the counts `P` and `Xq`
vanish on the image of `1 - e` and map into it. -/
structure StabBlockTwo (e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W : R) : Prop
    extends StabRelations D0 Oo P Xq Q To Bo Le Ri In V1 V2 W,
      StabShape e D0 To Bo Le Ri In V1 V2 W where
  e_Q : e * Q = Q
  Q_e : Q * e = 0
  e_Oo : e * Oo = Oo
  Oo_e : Oo * e = 0
  e_P : e * P = 0
  P_e : P * e = P
  e_Xq : e * Xq = 0
  Xq_e : Xq * e = Xq

/-! ### The first pattern -/

namespace StabBlockOne

variable {e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W G : R}
  (h : StabBlockOne e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W)
include h

/-- For the first pattern the counts satisfy the relations of `Grid.StabSplit`. -/
theorem split (hG1 : G - Ri * Le * G = 1) (hG2 : G - G * (Ri * Le) = 1) :
    StabSplit e D0 Q Oo P Xq To Ri Le Bo In V1 V2 W G := by
  have hPOo : P * Oo = -e := by
    linear_combination (norm := noncomm_ring) e * h.rel_1100 * e - e * D0 * h.Le_e
      - h.e_Le * D0 * e - h.e_Oo * P * e - h.e_P * Oo * e - P * h.Oo_e - h.e_e
  have hXqQ : Xq * Q = -(W * e) := by
    linear_combination (norm := noncomm_ring) e * h.rel_0011 * e - e * D0 * h.Ri_e
      - h.e_Ri * D0 * e - h.e_Q * Xq * e - h.e_Xq * Q * e - Xq * h.Q_e + h.W_e * e - W * h.e_e
  have hXqOo : Xq * Oo = e := by
    linear_combination (norm := noncomm_ring) e * h.rel_1010 * e - e * D0 * h.Bo_e
      - h.e_Bo * D0 * e - h.e_Oo * Xq * e - h.e_Xq * Oo * e - Xq * h.Oo_e + h.e_e
  exact
    { e_e := h.e_e
      e_dd := h.e_D0
      e_B0 := h.e_Q
      B0_e := h.Q_e
      e_B1 := h.e_Oo
      e_A1 := h.e_P
      A1_e := h.P_e
      e_A2 := h.e_Xq
      e_To := h.e_To
      e_Ri := h.e_Ri
      Ri_e := h.Ri_e
      e_Le := h.e_Le
      Le_e := h.Le_e
      e_Bo := h.e_Bo
      Bo_e := h.Bo_e
      e_In := h.e_In
      V1_e := h.V1_e
      V1_A1 := h.V1_P
      V1_Ri := h.V1_Ri
      V1_Le := h.V1_Le
      V1_Bo := h.V1_Bo
      W_Le := h.W_Le
      A1_B0 := by
        linear_combination (norm := noncomm_ring) e * h.rel_0101 * e - e * D0 * h.To_e
          - h.e_To * D0 * e - h.e_P * Q * e - P * h.Q_e - h.e_Q * P * e - h.V2_e * e
          + V2 * h.e_e
      A1_B1 := hPOo
      dd_A1 := h.rel_0100
      dd_Ri := by linear_combination (norm := noncomm_ring) h.rel_0011 - hXqQ
      dd_Le := by linear_combination (norm := noncomm_ring) h.rel_1100 - hPOo
      dd_Bo := by linear_combination (norm := noncomm_ring) h.rel_1010 - hXqOo
      A1_Bo := by
        linear_combination (norm := noncomm_ring) h.rel_1110 + Bo * h.e_P - h.Bo_e * P
          + Le * h.e_Xq - h.Le_e * Xq
      Bo_B0 := by
        linear_combination (norm := noncomm_ring) h.rel_1011 + h.Q_e * Bo - Q * h.e_Bo
          + h.Oo_e * Ri - Oo * h.e_Ri
      Le_B0 := by
        linear_combination (norm := noncomm_ring) h.rel_1101 + h.Q_e * Le - Q * h.e_Le
          + h.Oo_e * To - Oo * h.e_To
      A1_To := by linear_combination (norm := noncomm_ring) h.rel_0201 + To * h.e_P - h.To_e * P
      A1_Le := by linear_combination (norm := noncomm_ring) h.rel_1200 + Le * h.e_P - h.Le_e * P
      A1_In := by linear_combination (norm := noncomm_ring) h.rel_1211 + In * h.e_P - h.In_e * P
      Ri_Ri := h.rel_0022
      Le_Le := h.rel_2200
      Bo_Bo := h.rel_2020
      Le_B1 := by
        linear_combination (norm := noncomm_ring) h.rel_2100 + h.Oo_e * Le - Oo * h.e_Le
      Bo_B1 := by
        linear_combination (norm := noncomm_ring) h.rel_2010 + h.Oo_e * Bo - Oo * h.e_Bo
      To_Ri := h.rel_0112
      To_Le := h.rel_1201
      Ri_Bo := h.rel_1021
      Le_Bo := h.rel_2110
      In_Ri := h.rel_1122
      In_Le := h.rel_2211
      Bo_In := h.rel_2121
      sum_In := h.rel_1111
      G_left := hG1
      G_right := hG2 }

/-- **First pattern: the element `e - P * G * Bo`** intertwines the differential of the
stabilized diagram with `D0 * e - P * Bo * G * Q`, for the inverse `G` of `1 - Ri * Le`. -/
theorem mul_differential (hG1 : G - Ri * Le * G = 1) (hG2 : G - G * (Ri * Le) = 1) :
    (e - P * G * Bo) * (D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In)) =
      (D0 * e - P * Bo * G * Q) * (e - P * G * Bo) := by
  linear_combination (norm := noncomm_ring) (h.split hG1 hG2).mul_differential

/-- **First pattern: the element `P * G`** anticommutes with the differential of the stabilized
diagram and `D0 * e - P * Bo * G * Q`, up to the multiple `V2 - V1` of `e - P * G * Bo`, for the
inverse `G` of `1 - Ri * Le`. -/
theorem differential_mul (hG1 : G - Ri * Le * G = 1) (hG2 : G - G * (Ri * Le) = 1) :
    (D0 * e - P * Bo * G * Q) * (P * G) +
        P * G * (D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In)) =
      (V2 - V1) * (e - P * G * Bo) := by
  linear_combination (norm := noncomm_ring) (h.split hG1 hG2).differential_mul

end StabBlockOne

/-! ### The second pattern -/

section Opposite

open MulOpposite

variable {e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W G : R}

/-- The relations that hold for both patterns of the block hold in the opposite ring. -/
theorem StabRelations.op (h : StabRelations D0 Oo P Xq Q To Bo Le Ri In V1 V2 W) :
    StabRelations (op D0) (op Oo) (op P) (op Xq) (op Q) (op To) (op Bo) (op Le) (op Ri) (op In)
      (op V1) (op V2) (op W) where
  V1_Oo := by rw [← op_mul, ← op_mul, h.V1_Oo]
  V1_P := by rw [← op_mul, ← op_mul, h.V1_P]
  V1_Bo := by rw [← op_mul, ← op_mul, h.V1_Bo]
  V1_Le := by rw [← op_mul, ← op_mul, h.V1_Le]
  V1_Ri := by rw [← op_mul, ← op_mul, h.V1_Ri]
  V1_In := by rw [← op_mul, ← op_mul, h.V1_In]
  W_Le := by rw [← op_mul, ← op_mul, h.W_Le]
  rel_0100 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_0100, op_zero]
  rel_0101 := by
    simp only [← op_mul, ← op_add]
    rw [← h.rel_0101]
    congr 1
    abel
  rel_0011 := by
    simp only [← op_mul, ← op_add]
    rw [← op_neg, ← h.rel_0011]
    congr 1
    abel
  rel_1100 := by
    simp only [← op_mul, ← op_add]
    rw [← op_one, ← op_neg, ← h.rel_1100]
    congr 1
    abel
  rel_1010 := by
    simp only [← op_mul, ← op_add]
    rw [← op_one, ← h.rel_1010]
    congr 1
    abel
  rel_1110 := by
    simp only [← op_mul, ← op_add]
    rw [← op_zero, ← h.rel_1110]
    congr 1
    abel
  rel_1011 := by
    simp only [← op_mul, ← op_add]
    rw [← op_zero, ← h.rel_1011]
    congr 1
    abel
  rel_1101 := by
    simp only [← op_mul, ← op_add]
    rw [← op_zero, ← h.rel_1101]
    congr 1
    abel
  rel_0201 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_0201, op_zero]
  rel_1200 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_1200, op_zero]
  rel_1211 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_1211, op_zero]
  rel_0022 := by rw [← op_mul, h.rel_0022, op_zero]
  rel_2200 := by rw [← op_mul, h.rel_2200, op_zero]
  rel_2020 := by rw [← op_mul, h.rel_2020, op_zero]
  rel_2100 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_2100, op_zero]
  rel_2010 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_2010, op_zero]
  rel_0112 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_0112, op_zero]
  rel_1201 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_1201, op_zero]
  rel_1021 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_1021, op_zero]
  rel_2110 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_2110, op_zero]
  rel_1122 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_1122, op_zero]
  rel_2211 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_2211, op_zero]
  rel_2121 := by rw [← op_mul, ← op_mul, ← op_add, add_comm, h.rel_2121, op_zero]
  rel_1111 := by
    simp only [← op_mul, ← op_add]
    rw [← op_zero, ← h.rel_1111]
    congr 1
    abel

/-- The shapes that hold for both patterns of the block hold in the opposite ring. -/
theorem StabShape.op (h : StabShape e D0 To Bo Le Ri In V1 V2 W) :
    StabShape (op e) (op D0) (op To) (op Bo) (op Le) (op Ri) (op In) (op V1) (op V2) (op W) where
  e_e := by rw [← op_mul, h.e_e]
  e_D0 := by rw [← op_mul, ← op_mul, h.e_D0]
  e_To := by rw [← op_mul, h.To_e, op_zero]
  To_e := by rw [← op_mul, h.e_To, op_zero]
  e_Bo := by rw [← op_mul, h.Bo_e, op_zero]
  Bo_e := by rw [← op_mul, h.e_Bo, op_zero]
  e_Le := by rw [← op_mul, h.Le_e, op_zero]
  Le_e := by rw [← op_mul, h.e_Le, op_zero]
  e_Ri := by rw [← op_mul, h.Ri_e, op_zero]
  Ri_e := by rw [← op_mul, h.e_Ri, op_zero]
  e_In := by rw [← op_mul, h.In_e, op_zero]
  In_e := by rw [← op_mul, h.e_In, op_zero]
  V1_e := by rw [← op_mul, ← op_mul, h.V1_e]
  V2_e := by rw [← op_mul, ← op_mul, h.V2_e]
  W_e := by rw [← op_mul, ← op_mul, h.W_e]

/-- The relations of the second pattern are the relations of the first pattern in the opposite
ring. -/
theorem StabBlockTwo.op (h : StabBlockTwo e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W) :
    StabBlockOne (op e) (op D0) (op Oo) (op P) (op Xq) (op Q) (op To) (op Bo) (op Le) (op Ri)
      (op In) (op V1) (op V2) (op W) :=
  { h.toStabRelations.op, h.toStabShape.op with
    e_Q := by rw [← op_mul, h.Q_e, op_zero]
    Q_e := by rw [← op_mul, h.e_Q]
    e_Oo := by rw [← op_mul, h.Oo_e, op_zero]
    Oo_e := by rw [← op_mul, h.e_Oo]
    e_P := by rw [← op_mul, h.P_e]
    P_e := by rw [← op_mul, h.e_P, op_zero]
    e_Xq := by rw [← op_mul, h.Xq_e]
    Xq_e := by rw [← op_mul, h.e_Xq, op_zero] }

/-- **Second pattern: the element `e - Bo * G * P`** intertwines `e * D0 - Q * Bo * G * P` with
the differential of the stabilized diagram, for the inverse `G` of `1 - Le * Ri`. -/
theorem StabBlockTwo.differential_mul (h : StabBlockTwo e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W)
    (hG1 : G - Le * Ri * G = 1) (hG2 : G - G * (Le * Ri) = 1) :
    (D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In)) * (e - Bo * G * P) =
      (e - Bo * G * P) * (e * D0 - Q * Bo * G * P) := by
  have hG1' : MulOpposite.op G - MulOpposite.op Ri * MulOpposite.op Le * MulOpposite.op G =
      1 := by
    rw [← op_mul, ← op_mul, ← op_sub, hG2, op_one]
  have hG2' : MulOpposite.op G - MulOpposite.op G * (MulOpposite.op Ri * MulOpposite.op Le) =
      1 := by
    rw [← op_mul, ← op_mul, ← op_sub, hG1, op_one]
  have key := congrArg unop (h.op.mul_differential hG1' hG2')
  have hBo := congrArg unop (h.op.split hG1' hG2').Bo_G
  simp only [unop_mul, unop_add, unop_sub, unop_op] at key hBo
  linear_combination (norm := noncomm_ring) key + h.V1_Oo * (e - Bo * G * P)
    + h.V1_Bo * (e - Bo * G * P) + h.V1_Le * (e - Bo * G * P) + h.V1_In * (e - Bo * G * P)
    - (e - Bo * G * P) * Q * hBo * P

end Opposite

/-! ### The chain maps -/

section Module

variable {k M M' : Type*} [Semiring k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] {e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W : Module.End k M'}

/-- **First pattern: the destabilization map.**  Let `K = Ri * Le` be nilpotent, with geometric
sum `G`, and let `E` be a linear map that identifies the variables `V1` and `V2` and carries
`D0 - P * Bo * G * Q` on the image of `e` to an endomorphism `d`.  Then `E ∘ P ∘ G` anticommutes
with the differential `d'` of the stabilized diagram and `d`. -/
theorem StabBlockOne.comp_differential (h : StabBlockOne e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W)
    {m : ℕ} (hK : (Ri * Le) ^ m = 0) {E : M' →ₗ[k] M} {d : Module.End k M}
    {d' : Module.End k M'} (hd' : d' = D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In))
    (hEV : ∀ z, E (V1 z) = E (V2 z))
    (hEd : ∀ z, e z = z →
      d (E z) = E ((D0 - P * Bo * (∑ i ∈ range m, (Ri * Le) ^ i) * Q) z)) (z : M') :
    E (P ((∑ i ∈ range m, (Ri * Le) ^ i) (d' z))) =
      -d (E (P ((∑ i ∈ range m, (Ri * Le) ^ i) z))) := by
  set G := ∑ i ∈ range m, (Ri * Le) ^ i with hG
  have hG1 : G - Ri * Le * G = 1 := geom_sum_sub_mul_geom_sum hK
  have hG2 : G - G * (Ri * Le) = 1 := geom_sum_sub_geom_sum_mul hK
  have key := congrArg E (LinearMap.congr_fun (h.differential_mul hG1 hG2) z)
  have hR : E (((V2 - V1) * (e - P * G * Bo)) z) = 0 := by
    rw [Module.End.mul_apply, LinearMap.sub_apply, map_sub, hEV, sub_self]
  have he : e (P (G z)) = P (G z) := LinearMap.congr_fun h.e_P (G z)
  have hd := hEd (P (G z)) he
  rw [hR, ← hd'] at key
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_add, map_sub,
    he] at key hd
  rw [eq_neg_iff_add_eq_zero, hd, ← key]
  abel

/-- **Second pattern: the stabilization map.**  Let `K = Le * Ri` be nilpotent, with geometric
sum `G`, and let `s` be a linear map into the image of `e` that carries an endomorphism `d` to
`D0 - Q * Bo * G * P`.  Then `(1 - Bo ∘ G ∘ P) ∘ s` commutes with `d` and the differential `d'`
of the stabilized diagram. -/
theorem StabBlockTwo.differential_comp (h : StabBlockTwo e D0 Oo P Xq Q To Bo Le Ri In V1 V2 W)
    {m : ℕ} (hK : (Le * Ri) ^ m = 0) {s : M →ₗ[k] M'} {d : Module.End k M}
    {d' : Module.End k M'} (hd' : d' = D0 + P + Xq + Q + To + Ri + V1 * (Oo + Bo + Le + In))
    (hes : ∀ c, e (s c) = s c)
    (hsd : ∀ c, s (d c) = (D0 - Q * Bo * (∑ i ∈ range m, (Le * Ri) ^ i) * P) (s c)) (c : M) :
    d' (s c - Bo ((∑ i ∈ range m, (Le * Ri) ^ i) (P (s c)))) =
      s (d c) - Bo ((∑ i ∈ range m, (Le * Ri) ^ i) (P (s (d c)))) := by
  set G := ∑ i ∈ range m, (Le * Ri) ^ i with hG
  have hG1 : G - Le * Ri * G = 1 := geom_sum_sub_mul_geom_sum hK
  have hG2 : G - G * (Le * Ri) = 1 := geom_sum_sub_geom_sum_mul hK
  have key := LinearMap.congr_fun (h.differential_mul hG1 hG2) (s c)
  have heD : e (D0 (s c)) = D0 (s c) := by
    have h1 := LinearMap.congr_fun h.e_D0 (s c)
    rwa [Module.End.mul_apply, Module.End.mul_apply, hes] at h1
  have hsd' := hsd c
  rw [← hd'] at key
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hes, heD] at key hsd'
  rw [← hsd', hes] at key
  exact key

end Module

end Grid
