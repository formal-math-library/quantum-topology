import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Derivation.Basic

/-!
# Wronskians over a field with a derivation

The Wronskian of a family of elements is the determinant of their iterated derivatives.  It is not
zero if the family is linearly independent over the constants.

## Main definitions

* `FurtherNotions.StableMap.wronskian`: the determinant of the iterated derivatives.

## Main results

* `FurtherNotions.StableMap.wronskian_smul_mul`: multiples of the family and of the derivation.
* `FurtherNotions.StableMap.wronskian_ne_zero`: independent families.
-/

open Finset

namespace FurtherNotions.StableMap

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The Wronskian of a family with respect to a derivation. -/
def wronskian {n : ℕ} (δ : Derivation k K K) (f : Fin n → K) : K :=
  (Matrix.of fun i j : Fin n => δ^[j] (f i)).det

/-- The iterated derivatives of a multiple, for a multiple of the derivation. -/
theorem exists_iterate_smul_eq_sum (δ : Derivation k K K) (φ q : K) (j : ℕ) :
    ∃ a : ℕ → K, (∀ l, j < l → a l = 0) ∧ a j = q * φ ^ j ∧
      ∀ f, (φ • δ)^[j] (q * f) = ∑ l ∈ range (j + 1), a l * δ^[l] f := by
  induction j with
  | zero => exact ⟨fun l => if l = 0 then q else 0, fun l hl => if_neg hl.ne', by simp, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha0, haj, ha⟩ := ih
    refine ⟨fun l => φ * (δ (a l) + if l = 0 then 0 else a (l - 1)), fun l hl => ?_, ?_,
      fun f => ?_⟩
    · simp only [ha0 l (by omega), ha0 (l - 1) (by omega), map_zero, ite_self, add_zero, mul_zero]
    · simp only [ha0 (j + 1) (by omega), Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, haj,
        map_zero, zero_add]
      ring
    · have h1 : ∀ l, φ * (δ (a l) + if l = 0 then 0 else a (l - 1)) * δ^[l] f =
          φ * δ (a l) * δ^[l] f + φ * (if l = 0 then 0 else a (l - 1)) * δ^[l] f := fun l => by ring
      simp only [h1]
      rw [Function.iterate_succ_apply', ha, Derivation.smul_apply, map_sum, smul_eq_mul, mul_sum,
        sum_add_distrib, sum_range_succ _ (j + 1), ha0 (j + 1) (by omega),
        sum_range_succ' _ (j + 1)]
      simp only [Derivation.leibniz, smul_eq_mul, Function.iterate_succ_apply', map_zero, mul_zero,
        zero_mul, add_zero, if_true, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring

/-- **The Wronskian of multiples, for a multiple of the derivation.** -/
theorem wronskian_smul_mul {n : ℕ} (δ : Derivation k K K) (φ q : K) (f : Fin n → K) :
    wronskian (φ • δ) (fun i => q * f i) = q ^ n * φ ^ (∑ j ∈ range n, j) * wronskian δ f := by
  choose a ha0 haj ha using exists_iterate_smul_eq_sum δ φ q
  have hM : (Matrix.of fun i j : Fin n => (φ • δ)^[j] (q * f i)) =
      (Matrix.of fun i j : Fin n => δ^[j] (f i)) * Matrix.of fun l j : Fin n => a j l := by
    ext i j
    rw [Matrix.of_apply, ha, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range fun l => δ^[l] (f i) * a j l]
    refine (sum_congr rfl fun l _ => mul_comm _ _).trans
      (sum_subset (range_subset_range.2 j.2) fun l _ hl => ?_)
    rw [ha0 j l (by simpa using hl), mul_zero]
  have hdet : (Matrix.of fun l j : Fin n => a j l).det = q ^ n * φ ^ ∑ j ∈ range n, j := by
    have hT : (Matrix.of fun l j : Fin n => a j l).IsUpperTriangular := fun i j hij => ha0 _ _ hij
    rw [Matrix.det_of_isUpperTriangular hT]
    simp only [Matrix.of_apply, haj]
    rw [Fin.prod_univ_eq_prod_range fun j => q * φ ^ j, prod_mul_distrib, prod_const, card_range,
      prod_pow_eq_pow_sum]
  rw [wronskian, hM, Matrix.det_mul, hdet, mul_comm, wronskian]

/-- **The Wronskian of a family independent over the constants is not zero.** -/
theorem wronskian_ne_zero {δ : Derivation k K K}
    (hδ : ∀ f, δ f = 0 → ∃ c : k, f = algebraMap k K c) {n : ℕ} {f : Fin n → K}
    (hf : LinearIndependent k f) : wronskian δ f ≠ 0 := by
  induction n with
  | zero => simp [wronskian]
  | succ n ih =>
    have h0 : f 0 ≠ 0 := hf.ne_zero 0
    set g : Fin (n + 1) → K := fun i => (f 0)⁻¹ * f i with hg
    have hfg : f = fun i => f 0 * g i := by
      ext i
      rw [hg, mul_inv_cancel_left₀ h0]
    have h1 := wronskian_smul_mul δ 1 (f 0) g
    rw [one_smul, ← hfg, one_pow, mul_one] at h1
    have h2 : wronskian δ g = wronskian δ fun i : Fin n => δ (g i.succ) := by
      have hg0 : g 0 = 1 := inv_mul_cancel₀ h0
      rw [wronskian, Matrix.det_succ_row_zero, sum_eq_single 0 (fun j _ hj => ?_) (by simp)]
      · simp only [Matrix.of_apply, hg0, Fin.val_zero, pow_zero, Function.iterate_zero_apply,
          one_mul, wronskian]
        rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
        rw [Matrix.of_apply, hg0, Fin.val_succ, Function.iterate_succ_apply, δ.map_one_eq_zero,
          Function.iterate_fixed (map_zero δ), mul_zero, zero_mul]
    rw [h1, h2]
    refine mul_ne_zero (pow_ne_zero _ h0) (ih ?_)
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    obtain ⟨d, hd⟩ := hδ (∑ i, c i • g i.succ) (by rw [map_sum, ← hc]; simp)
    have hrel : ∑ i, (Fin.cons (-d) c : Fin (n + 1) → k) i • f i = 0 := by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      have h3 := congrArg (f 0 * ·) hd
      simp only [mul_sum, mul_smul_comm, hg, mul_inv_cancel_left₀ h0] at h3
      simp only [Fin.cons_succ]
      rw [h3, neg_smul, Algebra.smul_def, mul_comm, neg_add_cancel]
    intro i
    simpa using Fintype.linearIndependent_iff.1 hf _ hrel i.succ

end FurtherNotions.StableMap
