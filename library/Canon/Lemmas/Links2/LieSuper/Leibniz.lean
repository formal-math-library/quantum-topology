/-
The Leibniz form of the super Jacobi identity.
-/
import Canon.LieSuper.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

/-!
# The Leibniz form of the super Jacobi identity

Bracketing with a homogeneous element is a superderivation of the bracket.
-/

namespace Published2.LieSuper

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The super Jacobi identity in Leibniz form: for homogeneous `x`, `y` of degrees `i`, `j` and any
`z`, `[x, [y, z]] = [[x, y], z] + (-1)^(i j) [y, [x, z]]`. -/
theorem bracket_leibniz (g : LieSuperalgebraB R L) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) (z : L) : g.bracket x (g.bracket y z) =
      g.bracket (g.bracket x y) z + (-1 : R) ^ (i.val * j.val) • g.bracket y (g.bracket x z) := by
  have key : ∀ (k : ZMod 2) (z : L), z ∈ g.part k → g.bracket x (g.bracket y z) =
      g.bracket (g.bracket x y) z + (-1 : R) ^ (i.val * j.val) • g.bracket y (g.bracket x z) := by
    intro k z hz
    have h1 := g.jacobi i j k x y z hx hy hz
    rw [g.bracket_skew k (i + j) z _ hz (g.bracket_mem i j x y hx hy), g.bracket_skew k i z x hz hx,
      map_neg, map_smul] at h1
    revert h1
    generalize g.bracket x (g.bracket y z) = a
    generalize g.bracket (g.bracket x y) z = b
    generalize g.bracket y (g.bracket x z) = c
    have h0 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases h0 i with rfl | rfl <;> rcases h0 j with rfl | rfl <;> rcases h0 k with rfl | rfl <;>
      simp [ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from rfl] <;> intro h1 <;>
      rw [← sub_eq_zero] <;> first | (rw [← h1]; abel1) | (rw [← neg_eq_zero, ← h1]; abel1)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (g.isCompl.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [map_add, map_add, key 0 u hu, key 1 v hv, map_add, map_add, map_add, smul_add]
  abel

/-- Bracketing with an even element is a derivation of the bracket. -/
theorem bracket_leibniz_of_even (g : LieSuperalgebraB R L) {x : L} (hx : x ∈ g.part 0) (y z : L) :
    g.bracket x (g.bracket y z) = g.bracket (g.bracket x y) z + g.bracket y (g.bracket x z) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (g.isCompl.sup_eq_top.ge (Submodule.mem_top (x := y)))
  have h1 := bracket_leibniz g hx hu z
  have h2 := bracket_leibniz g hx hv z
  rw [ZMod.val_zero, zero_mul, pow_zero, one_smul] at h1 h2
  rw [map_add, LinearMap.add_apply, map_add, h1, h2, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply]
  abel

end Published2.LieSuper
