/-
The squares of the two neighbouring exchanges of three points on the torus differ.
-/
import Canon.Topology.EllipticBraid.Presentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Squares of neighbouring exchanges on the torus

On three points of the torus `T_1²` and `T_2²` are different braids: the cross relation
`X_1 Y_2 = Y_2 X_1 T_1²` holds with the exchange of the first two points alone.

A braid moves the three pairs of points. A pair sees the cycles of its own two points as Pauli
matrices that anticommute, the first one up to sign, and its own exchange as the scalar `√-1`; the
other exchanges carry it to another pair. Such a matrix permutes the 24 vectors `√-1 ^ k e_b` of the
three planes, one for each pair.
-/

namespace FurtherNotions.TorusBraidSquares

open EllipticBraid

/-- The vector `√-1 ^ k e_b` of the plane of the pair of points that leaves out `p`, as `(p, b, k)`. -/
abbrev Vect : Type := Fin 3 × Fin 2 × Fin 4

/-- The cycle `X_(i+1)`: it exchanges the two lines of each pair that holds the point, with the sign
`-1` at the second point of a pair. -/
def cycleX (i : Fin 3) (v : Vect) : Vect :=
  if v.1 = i then v else (v.1, v.2.1 + 1, v.2.2 + if i = 0 ∨ i = 1 ∧ v.1 = 0 then 0 else 2)

/-- The cycle `Y_(i+1)`: it changes the sign of the second line of each pair that holds the point, of
the first line at the second point of a pair. -/
def cycleY (i : Fin 3) (v : Vect) : Vect :=
  if v.1 = i then v else
    (v.1, v.2.1, v.2.2 + if (v.2.1 = 0 ↔ (i = 0 ∨ i = 1 ∧ v.1 = 0)) then 0 else 2)

/-- The exchange `T_(i+1)`: the scalar `√-1` on its own pair, and the exchange of the two others. -/
def turn (i : Fin 2) (v : Vect) : Vect :=
  if v.1 = ![2, 0] i then (v.1, v.2.1, v.2.2 + 1) else (Equiv.swap (![0, 1] i) (![1, 2] i) v.1, v.2)

/-- A map of the vectors whose fourth power is the identity, as a permutation. -/
def perm (f : Vect → Vect) (h : ∀ v, f (f (f (f v))) = v) : Equiv.Perm Vect :=
  ⟨f, fun v => f (f (f v)), h, h⟩

/-- The images of the generators. -/
def images : Generator 3 → Equiv.Perm Vect :=
  Sum.elim (fun i => perm (cycleX i) (by revert i; decide))
    (Sum.elim (fun i => perm (cycleY i) (by revert i; decide))
      fun i => perm (turn i) (by revert i; decide))

/-- The braids of three points on the torus permute the vectors of the three planes. -/
theorem exists_hom : ∃ ρ : TorusBraidGroup 3 →* Equiv.Perm Vect,
    ∀ g, ρ (PresentedGroup.of g) = images g := by
  refine ⟨PresentedGroup.toGroup (f := images) ?_, fun g => PresentedGroup.toGroup.of _⟩
  rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
    ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
    ⟨i, rfl⟩)
  all_goals
    simp only [TorusBraidGroup.rel, map_mul, map_pow, map_inv, map_list_prod, List.map_ofFn,
      Function.comp_def, TorusBraidGroup.gen, FreeGroup.lift_apply_of, mul_inv_eq_one]
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide
  · revert i j; decide
  · revert i a b; decide
  · revert i a b; decide
  · revert i a b; decide
  · revert i; decide

/-- On three points of the torus `T_1²` and `T_2²` are different braids. -/
theorem t_sq_ne_t_sq :
    (TorusBraidGroup.T (n := 3) 0) ^ 2 ≠ (TorusBraidGroup.T (n := 3) 1) ^ 2 := by
  obtain ⟨ρ, hρ⟩ := exists_hom
  intro h
  have h' := congrArg ρ h
  rw [map_pow, map_pow, hρ, hρ] at h'
  revert h'
  decide

end FurtherNotions.TorusBraidSquares
