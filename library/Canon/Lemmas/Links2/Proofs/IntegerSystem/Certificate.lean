import Canon.Lemmas.Computability.IntegerSystem
import Canon.Published2.IntegerSystem
import Mathlib.Algebra.BigOperators.Field

/-!
# Certificates of unsolvable linear systems

The proofs write a system of linear equations as a list, and weights of the equations as integers
with one denominator. Such weights pass the test of the proofs exactly when they are a certificate
of the system, and every certificate arises in this way.

## Main results

* `Published2.Links.IntegerSystem.obstructs_iff`
* `Published2.Links.IntegerSystem.exists_obstructs_iff`
-/

namespace Published2.Links.IntegerSystem

open Computability.IntegerSystem Matrix Published2.IntegerSystem

/-- The matrix of the coefficients of a system. -/
def coefficients (q : List (List ℤ × ℤ)) : Matrix (Fin q.length) (Fin (width q)) ℚ :=
  fun i j => (q.getD i ([], 0)).1.getD j 0

/-- The right sides of a system. -/
def constants (q : List (List ℤ × ℤ)) (i : Fin q.length) : ℚ :=
  (q.getD i ([], 0)).2

variable {q : List (List ℤ × ℤ)} {d : ℕ} {y : List ℤ}

/-- A quotient of integers is an integer exactly when the denominator divides the numerator. -/
theorem exists_div_eq_iff (hd : d ≠ 0) {z : ℤ} :
    (∃ k : ℤ, (z / d : ℚ) = k) ↔ z.natAbs % d = 0 := by
  rw [natAbs_mod_eq_zero_iff]
  refine exists_congr fun k => ?_
  rw [div_eq_iff (Nat.cast_ne_zero.2 hd), mul_comm]
  norm_cast

/-- **The integers `y` with the denominator `d` pass the test of the proofs exactly when the
weights `y / d` are a certificate.** -/
theorem obstructs_iff (hd : d ≠ 0) : obstructs q (d, y) = true ↔
    IsCertificate (coefficients q) (constants q) fun i => y.getD i 0 / d := by
  have h₁ : ∀ j, ((fun i : Fin q.length => (y.getD i 0 / d : ℚ)) ᵥ* coefficients q) j =
      columnSum q y j / d := fun j => by
    simp [vecMul, dotProduct, coefficients, columnSum, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_div, div_mul_eq_mul_div]
  have h₂ : (fun i : Fin q.length => (y.getD i 0 / d : ℚ)) ⬝ᵥ constants q = rightSum q y / d := by
    simp [dotProduct, constants, rightSum, ← Fin.sum_univ_eq_sum_range, Finset.sum_div,
      div_mul_eq_mul_div]
  simp only [IsCertificate, h₁, h₂, exists_div_eq_iff hd, obstructs, decide_eq_true_eq]
  exact and_congr_left fun _ =>
    (Fin.forall_iff (p := fun j => (columnSum q y j).natAbs % d = 0)).symm

/-- **Some integers pass the test of the proofs exactly when the system has a certificate.** -/
theorem exists_obstructs_iff : (∃ c, obstructs q c = true) ↔
    ∃ y, IsCertificate (coefficients q) (constants q) y := by
  constructor
  · rintro ⟨⟨d, y⟩, h⟩
    rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨h₁, h₂⟩ := of_decide_eq_true h
      rw [Nat.mod_zero] at h₂
      have hd : 2 * (rightSum q y).natAbs ≠ 0 := mul_ne_zero two_ne_zero h₂
      refine ⟨_, (obstructs_iff (y := y) hd).1 (decide_eq_true ⟨fun j hj => ?_, ?_⟩)⟩
      · rw [← Nat.mod_zero (columnSum q y j).natAbs, h₁ j hj, Nat.zero_mod]
      · rwa [Nat.mod_eq_of_lt (lt_two_mul_self (Nat.pos_of_ne_zero h₂))]
    · exact ⟨_, (obstructs_iff hd).1 h⟩
  · rintro ⟨r, hr⟩
    have hd : ∏ i, (r i).den ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (r i).den_nz
    have hy : ∀ i, ∃ y : ℤ, (y : ℚ) / (∏ i, (r i).den : ℕ) = r i := fun i => by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)
      refine ⟨(r i).num * k, ?_⟩
      rw [div_eq_iff (Nat.cast_ne_zero.2 hd), hk]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    choose y hy using hy
    refine ⟨(∏ i, (r i).den, List.ofFn y), (obstructs_iff hd).2 ?_⟩
    convert hr with i
    rw [← hy, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

end Published2.Links.IntegerSystem
