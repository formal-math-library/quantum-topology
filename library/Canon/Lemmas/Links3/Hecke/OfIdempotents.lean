/-
Relations of the Hecke algebra for elements built from idempotents.
-/
import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Hecke.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Generators of a Hecke algebra from idempotents

For idempotents `e` and `f` of an algebra with `e f e - γ e = f e f - γ f` and `γ (1 + q)² = q`
the elements `q - (1 + q) e` and `q - (1 + q) f` satisfy the relations of the Hecke algebra.

* `idempotent_quadratic`, `idempotent_comm`, `idempotent_braid`: these relations.
* `idempotent_relation`: conversely the braid relation gives the relation of the idempotents.
* `idem_mul_self`, `idem_comm`, `idem_relation`: the relations of the idempotent generators.
-/

namespace Published3.Hecke

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (q : k) {γ : k} {e f : A}

theorem idempotent_quadratic (he : e * e = e) :
    (q • (1 : A) - (1 + q) • e) * (q • (1 : A) - (1 + q) • e) =
      (q - 1) • (q • (1 : A) - (1 + q) • e) + algebraMap k A q := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he]
  module

theorem idempotent_comm (h : e * f = f * e) :
    (q • (1 : A) - (1 + q) • e) * (q • (1 : A) - (1 + q) • f) =
      (q • (1 : A) - (1 + q) • f) * (q • (1 : A) - (1 + q) • e) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

theorem idempotent_braid {q : k} (hγ : γ * (1 + q) ^ 2 = q) (he : e * e = e) (hf : f * f = f)
    (h : e * f * e - γ • e = f * e * f - γ • f) :
    (q • (1 : A) - (1 + q) • e) * (q • (1 : A) - (1 + q) • f) * (q • (1 : A) - (1 + q) • e) =
      (q • (1 : A) - (1 + q) • f) * (q • (1 : A) - (1 + q) • e) *
        (q • (1 : A) - (1 + q) • f) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he, hf]
  linear_combination (norm := module) (-(1 + q) ^ 3) • h - ((1 + q) * hγ) • (e - f)

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {q γ : k}

theorem one_add_ne_zero (hγ : γ * (1 + q) ^ 2 = q) : 1 + q ≠ 0 := fun h => by
  rw [h, zero_pow two_ne_zero, mul_zero] at hγ
  rw [← hγ, add_zero] at h
  exact one_ne_zero h

theorem idempotent_relation (hγ : γ * (1 + q) ^ 2 = q) {e f : A} (he : e * e = e) (hf : f * f = f)
    (h : (q • (1 : A) - (1 + q) • e) * (q • (1 : A) - (1 + q) • f) *
        (q • (1 : A) - (1 + q) • e) =
      (q • (1 : A) - (1 + q) • f) * (q • (1 : A) - (1 + q) • e) *
        (q • (1 : A) - (1 + q) • f)) : e * f * e - γ • e = f * e * f - γ • f := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he, hf] at h
  refine sub_eq_zero.1
    ((smul_eq_zero_iff_right (pow_ne_zero 3 (one_add_ne_zero hγ))).1 ?_)
  linear_combination (norm := module) (-1 : k) • h - ((1 + q) * hγ) • (e - f)

variable {n : ℕ}

open HeckeAlgebraB

/-- A generator of the Hecke algebra in terms of its idempotent. -/
theorem sub_idem (hγ : γ * (1 + q) ^ 2 = q) (i : Fin (n - 1)) :
    q • 1 - (1 + q) • idem q i = T (q - 1) q i := by
  rw [idem, smul_smul, mul_inv_cancel₀ (one_add_ne_zero hγ), one_smul, sub_sub_cancel]

theorem idem_mul_self (hγ : γ * (1 + q) ^ 2 = q) (i : Fin (n - 1)) :
    idem q i * idem q i = idem q i := by
  have hq := one_add_ne_zero hγ
  have h := T_mul_self (q - 1) q i
  rw [Algebra.algebraMap_eq_smul_one] at h
  simp only [idem, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  match_scalars <;> field_simp <;> ring

theorem idem_comm (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    idem q i * idem q j = idem q j * idem q i := by
  have h := T_comm (q - 1) q i j hij
  simp only [idem, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

theorem idem_relation (hγ : γ * (1 + q) ^ 2 = q) (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1) :
    idem q i * idem q j * idem q i - γ • idem q i =
      idem q j * idem q i * idem q j - γ • idem q j := by
  refine idempotent_relation hγ (idem_mul_self hγ i) (idem_mul_self hγ j) ?_
  rw [sub_idem hγ, sub_idem hγ]
  exact T_braid (q - 1) q i j hij

end Field

end Published3.Hecke
