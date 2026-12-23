import Canon.Lemmas.FoamCategories.Kirby.TLSymmetrizer
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniqueness and absorption for the symmetrising idempotent

The symmetrising idempotent at loop value `2` is the only element congruent to `1` modulo the
turnbacks that they kill on the right, and it absorbs the symmetrising idempotent of fewer
strands placed among the same turnbacks (Hogancamp–Rose–Wedrich, equation absorb).

## Main results

* `FoamCat.Kirby.TLElements.eq_symmetrizer`: uniqueness.
* `FoamCat.Kirby.TLElements.mul_map_symmetrizer`: absorption.
-/

namespace FoamCat.Kirby.TLElements

open Equiv

variable {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A}
variable (k : Type*) [Field k] [CharZero k] [Algebra k A]

/-- An element killed by the turnbacks on the right that is `1` plus a left combination of the
turnbacks is the symmetrising idempotent. -/
theorem eq_symmetrizer (he : TLElements e) {P : A} (hP : ∀ i, P * e i = 0) (a : Fin n → A)
    (hPone : P = 1 + ∑ i, a i * e i) : P = he.symmetrizer k := by
  refine (he.mul_symmetrizer_of_mul_e k hP).symm.trans ?_
  rw [hPone, add_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [mul_assoc, he.e_mul_symmetrizer k, mul_zero]

/-- An element killed on the right by some turnbacks absorbs their symmetrising idempotent. -/
theorem mul_map_symmetrizer {B : Type*} [Ring B] [Algebra k B] {m : ℕ} {e' : Fin m → B}
    (he' : TLElements e') (φ : B →ₐ[k] A) {P : A} (hP : ∀ i, P * φ (e' i) = 0) :
    P * φ (he'.symmetrizer k) = P := by
  have fixed : ∀ w, P * φ (he'.permHom w) = P := by
    intro w
    have hw : w ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [he'.permHom_swap, map_sub, map_one, mul_sub, mul_one, hP, sub_zero]
    | one => rw [map_one, map_one, mul_one]
    | mul u v _ _ hu hv => rw [map_mul, map_mul, ← mul_assoc, hu, hv]
  have hne : (Nat.factorial (m + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [symmetrizer, map_smul, map_sum, mul_smul_comm, Finset.mul_sum]
  simp_rw [fixed]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne, one_smul]

end FoamCat.Kirby.TLElements

/-- An element killed by the generators on the right that is `1` plus a left combination of the
generators is the symmetrising idempotent. -/
theorem FoamCat.Kirby.TLTwo.eq_symmetrizer {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A}
    (k : Type*) [Field k] [CharZero k] [Algebra k A] (he : FoamCat.Kirby.TLTwo e) {P : A}
    (hP : ∀ i, P * e i = 0) (a : Fin n → A) (hPone : P = 1 + ∑ i, a i * e i) :
    P = he.symmetrizer k :=
  he.elements.eq_symmetrizer k hP a hPone
