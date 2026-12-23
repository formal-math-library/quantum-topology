/-
Strings of weights along an isotropic odd root of a Cartan subspace of a metrized Lie
superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.OddRoot

/-!
# Strings of weights along an isotropic odd root

Let `x`, `y` be odd root vectors of weights `a`, `-a` of a Cartan subspace `H` of a metrized Lie
superalgebra `g`, with `B(x, y) = 1` (`LieSuperalgebraB.IsOddPair`).  On a vector of weight `b`
the anticommutator of `ad x` and `ad y` is the scalar `(a, b)`.  If moreover `[x, x] = 0`, as
for an isotropic root `a`, then `ad x` has square zero.

## Main statements

* `LieSuperalgebraB.IsOddPair.bracket_bracket_add_of_mem_weightSpace`: the Clifford relation.
* `LieSuperalgebraB.IsOddPair.weightSpace_add_or_sub_inf_part_ne_bot`: if `(a, b) ≠ 0` and `b`
  is a weight of degree `j`, then `b + a` or `b - a` is a weight of degree `j + 1`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The adjoint action of an odd element `x` with `[x, x] = 0` has square zero. -/
theorem bracket_bracket_eq_zero_of_bracket_self_eq_zero [CharZero K] (g : LieSuperalgebraB K L)
    {x : L} (hx : x ∈ g.part 1) (hxx : g.bracket x x = 0) (z : L) :
    g.bracket x (g.bracket x z) = 0 := by
  have h1 := g.bracket_bracket_apply_of_mem_part_one hx hx z
  rw [hxx, map_zero, LinearMap.zero_apply, ← two_smul K, eq_comm, smul_eq_zero] at h1
  exact h1.resolve_left two_ne_zero

namespace IsOddPair

variable {a b : Module.Dual K H} {x y v : L}

section

variable [FiniteDimensional K L]

/-- The Clifford relation of an odd pair: on a vector of weight `b` the anticommutator of the
adjoint actions of `x` and `y` is the scalar `(a, b)`. -/
theorem bracket_bracket_add_of_mem_weightSpace (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H a x y) (hv : v ∈ g.weightSpace H b) :
    g.bracket x (g.bracket y v) + g.bracket y (g.bracket x v) = weightForm B H a b • v := by
  rw [← g.bracket_bracket_apply_of_mem_part_one P.odd_left P.odd_right, P.bracket_eq hH h,
    hv (coweight B H a)]
  rfl

/-- A vector of weight `b` with `(a, b) ≠ 0` that is killed by both vectors of an odd pair of the
root `a` is zero. -/
theorem eq_zero_of_bracket_eq_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H a x y) (hab : weightForm B H a b ≠ 0) (hv : v ∈ g.weightSpace H b)
    (hxv : g.bracket x v = 0) (hyv : g.bracket y v = 0) : v = 0 := by
  have h1 := P.bracket_bracket_add_of_mem_weightSpace hH h hv
  rw [hxv, hyv, map_zero, map_zero, add_zero, eq_comm, smul_eq_zero] at h1
  exact h1.resolve_left hab

omit [FiniteDimensional K L] in
/-- The adjoint action of the first vector of an odd pair raises the weight by `a` and changes
the degree. -/
theorem bracket_left_mem (hH : g.IsCartanSubspace H) (P : g.IsOddPair B H a x y) {j : ZMod 2}
    (hv : v ∈ g.weightSpace H b ⊓ g.part j) :
    g.bracket x v ∈ g.weightSpace H (b + a) ⊓ g.part (j + 1) :=
  ⟨add_comm a b ▸ g.bracket_mem_weightSpace hH.le_part_zero P.mem_left hv.1,
    add_comm 1 j ▸ g.bracket_mem 1 j x v P.odd_left hv.2⟩

omit [FiniteDimensional K L] in
/-- The adjoint action of the second vector of an odd pair lowers the weight by `a` and changes
the degree. -/
theorem bracket_right_mem (hH : g.IsCartanSubspace H) (P : g.IsOddPair B H a x y) {j : ZMod 2}
    (hv : v ∈ g.weightSpace H b ⊓ g.part j) :
    g.bracket y v ∈ g.weightSpace H (b - a) ⊓ g.part (j + 1) :=
  ⟨neg_add_eq_sub a b ▸ g.bracket_mem_weightSpace hH.le_part_zero P.mem_right hv.1,
    add_comm 1 j ▸ g.bracket_mem 1 j y v P.odd_right hv.2⟩

/-- Along an odd root `a`, a weight `b` of degree `j` with `(a, b) ≠ 0` has a neighbour: `b + a`
or `b - a` is a weight of degree `j + 1`. -/
theorem weightSpace_add_or_sub_inf_part_ne_bot (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H a x y) (hab : weightForm B H a b ≠ 0) {j : ZMod 2}
    (hb : g.weightSpace H b ⊓ g.part j ≠ ⊥) :
    g.weightSpace H (b + a) ⊓ g.part (j + 1) ≠ ⊥ ∨
      g.weightSpace H (b - a) ⊓ g.part (j + 1) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  by_contra hcon
  push Not at hcon
  have hxv := P.bracket_left_mem hH hv
  have hyv := P.bracket_right_mem hH hv
  rw [hcon.1, Submodule.mem_bot] at hxv
  rw [hcon.2, Submodule.mem_bot] at hyv
  exact hv0 (P.eq_zero_of_bracket_eq_zero hH h hab hv.1 hxv hyv)

end

end IsOddPair

end LieSuperalgebraB
