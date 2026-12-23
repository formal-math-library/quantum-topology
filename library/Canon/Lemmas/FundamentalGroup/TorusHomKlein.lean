/-
Two Klein four-groups of permutations of six points, and the homomorphisms of the fundamental
group of the torus onto them.
-/
import Canon.Lemmas.FundamentalGroup.TorusHom
import Mathlib.GroupTheory.Perm.Fin

/-!
# Elementwise conjugate homomorphisms that are not conjugate

In the symmetric group on six points, the commuting pairs `a = (0 1)(2 3)`, `b = (0 2)(1 3)` and
`a = (0 1)(2 3)`, `b' = (0 1)(4 5)` generate two Klein four-groups all of whose non-trivial
elements are products of two disjoint transpositions.  So `a ^ m * b ^ n` and `a ^ m * b' ^ n`
are conjugate for all `m`, `n`, but no single permutation conjugates `a` to `a` and `b` to `b'`:
the first pair fixes the point `4`, the second pair has no common fixed point.

Read on the torus, the homomorphisms `π₁(T², p) → S₆` of the two pairs take conjugate values on
every class and are not conjugate homomorphisms.
-/

open Equiv

namespace Equiv.Perm

/-- The permutation `(0 1)(2 3)` of six points. -/
def kleinA : Perm (Fin 6) := swap 0 1 * swap 2 3

/-- The permutation `(0 2)(1 3)` of six points. -/
def kleinB : Perm (Fin 6) := swap 0 2 * swap 1 3

/-- The permutation `(0 1)(4 5)` of six points. -/
def kleinB' : Perm (Fin 6) := swap 0 1 * swap 4 5

/-- The permutations `kleinA` and `kleinB` commute. -/
theorem commute_kleinA_kleinB : Commute kleinA kleinB :=
  show kleinA * kleinB = kleinB * kleinA by decide

/-- The permutations `kleinA` and `kleinB'` commute. -/
theorem commute_kleinA_kleinB' : Commute kleinA kleinB' :=
  show kleinA * kleinB' = kleinB' * kleinA by decide

/-- The elements `a ^ m * b' ^ n` and `a ^ m * b ^ n` are conjugate, for all `m` and `n`. -/
theorem exists_kleinA_zpow_mul_kleinB'_zpow_eq_conj (m n : ℤ) :
    ∃ g : Perm (Fin 6), kleinA ^ m * kleinB' ^ n = g * (kleinA ^ m * kleinB ^ n) * g⁻¹ := by
  have hA : kleinA ^ (2 : ℤ) = 1 := by rw [zpow_two]; decide
  have hB : kleinB ^ (2 : ℤ) = 1 := by rw [zpow_two]; decide
  have hB' : kleinB' ^ (2 : ℤ) = 1 := by rw [zpow_two]; decide
  rw [zpow_eq_zpow_emod m hA, zpow_eq_zpow_emod n hB, zpow_eq_zpow_emod n hB']
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn | hn <;>
    simp only [hm, hn, zpow_zero, zpow_one, mul_one, one_mul]
  · exact ⟨1, by decide⟩
  · exact ⟨swap 2 1 * swap 1 4 * swap 3 5, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨swap 0 2 * swap 2 5 * swap 5 1 * swap 1 4, by decide⟩

/-- No permutation conjugates `a` to `a` and `b` to `b'`. -/
theorem not_exists_kleinA_kleinB'_eq_conj :
    ¬ ∃ g : Perm (Fin 6), kleinA = g * kleinA * g⁻¹ ∧ kleinB' = g * kleinB * g⁻¹ := by
  rintro ⟨g, hA, hB⟩
  have h1 : kleinA (g 4) = g 4 := by
    conv_lhs => rw [hA]
    rw [Perm.mul_apply, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply,
      show kleinA 4 = 4 by decide]
  have h2 : kleinB' (g 4) = g 4 := by
    conv_lhs => rw [hB]
    rw [Perm.mul_apply, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply,
      show kleinB 4 = 4 by decide]
  exact (by decide : ∀ x : Fin 6, ¬ (kleinA x = x ∧ kleinB' x = x)) (g 4) ⟨h1, h2⟩

end Equiv.Perm

namespace FundamentalGroup

open Equiv.Perm

/-- The homomorphisms of the pairs `(a, b')` and `(a, b)` take conjugate values on every class of
`π₁(T², p)`. -/
theorem exists_torusHom_kleinB'_apply_eq_conj (p : Circle × Circle)
    (α : FundamentalGroup (Circle × Circle) p) :
    ∃ g : Perm (Fin 6), torusHom kleinA kleinB' commute_kleinA_kleinB' p α =
      g * torusHom kleinA kleinB commute_kleinA_kleinB p α * g⁻¹ :=
  exists_kleinA_zpow_mul_kleinB'_zpow_eq_conj _ _

/-- The homomorphisms of the pairs `(a, b')` and `(a, b)` are not conjugate. -/
theorem not_exists_torusHom_kleinB'_eq_conj (p : Circle × Circle) :
    ¬ ∃ g : Perm (Fin 6), ∀ α, torusHom kleinA kleinB' commute_kleinA_kleinB' p α =
      g * torusHom kleinA kleinB commute_kleinA_kleinB p α * g⁻¹ := by
  rw [exists_torusHom_eq_conj_iff]
  exact not_exists_kleinA_kleinB'_eq_conj

end FundamentalGroup
