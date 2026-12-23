/-
The operators of the elements of the exterior current algebra of sl2 and their brackets.
-/
import Canon.Lemmas.Khovanov.CurrentRelations
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Operators of `sl₂(∧)` from the current relations

Given operators with `KhovanovB.CurrentRelations` in an algebra over a commutative ring, a
traceless `2 × 2` matrix `a` acts evenly by `a₀₀ h + a₀₁ e + a₁₀ f` and oddly by
`a₀₀ vZero + a₀₁ leePlus + a₁₀ dMinus`.  The brackets of two even, or of an even and an odd,
operators are those of the matrices on the nose; two odd operators bracket to a multiple of
`d₀ leeZero + leeZero d₀`.
-/

namespace KhovanovB

namespace CurrentRelations

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- The linear combination `a₀₀ u + a₀₁ v + a₁₀ w` attached to a matrix `a` and three operators
standing for `h`, `e`, `f`. -/
def combination (u v w : A) : Matrix (Fin 2) (Fin 2) R →ₗ[R] A where
  toFun a := a 0 0 • u + a 0 1 • v + a 1 0 • w
  map_add' a b := by simp only [Matrix.add_apply]; module
  map_smul' c a := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module

/-- The value of a combination. -/
theorem combination_apply (u v w : A) (a : Matrix (Fin 2) (Fin 2) R) :
    combination u v w a = a 0 0 • u + a 0 1 • v + a 1 0 • w :=
  rfl

/-- The commutator of two combinations, expanded. -/
theorem combination_comm (u v w u' v' w' : A) (a c : Matrix (Fin 2) (Fin 2) R) :
    combination u v w a * combination u' v' w' c - combination u' v' w' c * combination u v w a =
      (a 0 0 * c 0 0) • (u * u' - u' * u) + (a 0 0 * c 0 1) • (u * v' - v' * u) +
      (a 0 0 * c 1 0) • (u * w' - w' * u) + (a 0 1 * c 0 0) • (v * u' - u' * v) +
      (a 0 1 * c 0 1) • (v * v' - v' * v) + (a 0 1 * c 1 0) • (v * w' - w' * v) +
      (a 1 0 * c 0 0) • (w * u' - u' * w) + (a 1 0 * c 0 1) • (w * v' - v' * w) +
      (a 1 0 * c 1 0) • (w * w' - w' * w) := by
  simp only [combination_apply, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_sub]
  module

/-- The entries of the commutator of two traceless `2 × 2` matrices. -/
theorem commutator_entries {a c : Matrix (Fin 2) (Fin 2) R} (ha : a 1 1 = -a 0 0)
    (hc : c 1 1 = -c 0 0) :
    (a * c - c * a) 0 0 = a 0 1 * c 1 0 - a 1 0 * c 0 1 ∧
      (a * c - c * a) 0 1 = 2 * (a 0 0 * c 0 1 - a 0 1 * c 0 0) ∧
      (a * c - c * a) 1 0 = 2 * (a 1 0 * c 0 0 - a 0 0 * c 1 0) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ha, hc]
  refine ⟨?_, ?_, ?_⟩ <;> ring

variable {e f h d₀ dMinus leeZero leePlus : A}
  (r : CurrentRelations e f h d₀ dMinus leeZero leePlus)
include r

/-- Two even operators bracket like their matrices. -/
theorem even_even {a c : Matrix (Fin 2) (Fin 2) R} (ha : a 1 1 = -a 0 0)
    (hc : c 1 1 = -c 0 0) :
    combination h e f (a * c - c * a) =
      combination h e f a * combination h e f c - combination h e f c * combination h e f a := by
  obtain ⟨h00, h01, h10⟩ := commutator_entries ha hc
  rw [combination_comm, combination_apply, h00, h01, h10, r.e_f, r.h_e, r.h_f,
    show e * h - h * e = -(e + e) by rw [← r.h_e]; abel,
    show f * h - h * f = f + f by rw [← neg_sub, r.h_f, neg_neg],
    show f * e - e * f = -h by rw [← r.e_f, neg_sub]]
  module

/-- An even and an odd operator bracket like their matrices. -/
theorem even_odd {a c : Matrix (Fin 2) (Fin 2) R} (ha : a 1 1 = -a 0 0)
    (hc : c 1 1 = -c 0 0) :
    combination (vZero e dMinus) leePlus dMinus (a * c - c * a) =
      combination h e f a * combination (vZero e dMinus) leePlus dMinus c -
        combination (vZero e dMinus) leePlus dMinus c * combination h e f a := by
  obtain ⟨h00, h01, h10⟩ := commutator_entries ha hc
  rw [combination_comm, combination_apply, h00, h01, h10, sub_eq_zero.2 r.h_vZero.eq,
    r.h_leePlus, r.h_dMinus, r.e_vZero, sub_eq_zero.2 r.e_leePlus.eq, r.f_vZero,
    sub_eq_zero.2 r.f_dMinus.eq,
    show f * leePlus - leePlus * f = -vZero e dMinus by rw [r.vZero_eq, neg_sub]]
  simp only [vZero]
  module

/-- An odd operator anticommutes with the differential. -/
theorem odd_d₀ (a : Matrix (Fin 2) (Fin 2) R) :
    combination (vZero e dMinus) leePlus dMinus a * d₀ =
      -(d₀ * combination (vZero e dMinus) leePlus dMinus a) := by
  rw [eq_neg_iff_add_eq_zero]
  have h1 : vZero e dMinus * d₀ + d₀ * vZero e dMinus = 0 := by rw [add_comm]; exact r.d₀_vZero
  have h2 : leePlus * d₀ + d₀ * leePlus = 0 := by rw [add_comm]; exact r.d₀_leePlus
  have h3 : dMinus * d₀ + d₀ * dMinus = 0 := by rw [add_comm]; exact r.d₀_dMinus
  linear_combination (norm := skip) congr(a 0 0 • $h1) + congr(a 0 1 • $h2) + congr(a 1 0 • $h3)
  simp only [combination_apply, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_zero]
  module

/-- An even operator commutes with the differential. -/
theorem even_d₀ (a : Matrix (Fin 2) (Fin 2) R) : Commute (combination h e f a) d₀ := by
  rw [combination_apply]
  exact (((r.h_d₀.smul_left _).add_left (r.e_d₀.smul_left _)).add_left (r.f_d₀.smul_left _))

/-- The bracket of two odd operators is a multiple of `d₀ leeZero + leeZero d₀`, where two is not
a zero divisor. -/
theorem odd_odd (htwo : ∀ x : A, x + x = 0 → x = 0) (a c : Matrix (Fin 2) (Fin 2) R) :
    combination (vZero e dMinus) leePlus dMinus a * combination (vZero e dMinus) leePlus dMinus c +
        combination (vZero e dMinus) leePlus dMinus c *
          combination (vZero e dMinus) leePlus dMinus a =
      -(2 * (a 0 0 * c 0 0) + a 0 1 * c 1 0 + a 1 0 * c 0 1) •
        (d₀ * leeZero + leeZero * d₀) := by
  have k1 : leePlus * dMinus + dMinus * leePlus = -(d₀ * leeZero + leeZero * d₀) :=
    eq_neg_of_add_eq_zero_left r.leePlus_dMinus
  have k2 := (r.vZero_vZero htwo).trans k1
  have k3 := eq_neg_of_add_eq_zero_left r.dMinus_vZero
  have k4 := eq_neg_of_add_eq_zero_left r.leePlus_vZero
  have k5 := eq_sub_of_add_eq k1
  simp only [combination_apply, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    r.dMinus_dMinus, r.leePlus_leePlus, k2, k3, k4, k5, smul_zero]
  module

end CurrentRelations

end KhovanovB
