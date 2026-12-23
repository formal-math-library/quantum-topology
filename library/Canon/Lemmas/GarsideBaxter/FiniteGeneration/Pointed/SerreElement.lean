import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Adjoint
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Module

/-!
# Serre elements are killed by all skew derivations

If `q i i ^ n * (q i j * q j i) = 1` and `i ≠ j`, every left and every right skew derivation
vanishes on the `(n + 1)`-st braided adjoint of the `i`-th generator on the `j`-th, in the free
algebra itself.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.rightD_adString_succ_eq_zero`,
  `GarsideBaxter.FiniteGeneration.Pointed.leftD_adString_succ_eq_zero`.
-/

noncomputable section

open Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k) {i j : ι}

/-- A right derivation at another index passes through the adjoint up to an edge. -/
theorem rightD_adL_of_ne {l : ι} (h : l ≠ i) (u : FreeAlgebra k ι) :
    rightD q l (adL q i u) = FreeAlgebra.ι k i * rightD q l u -
      (q i l * q l i) • (scaleHom (q i) (rightD q l u) * FreeAlgebra.ι k i) := by
  simp only [adL_apply, map_sub, rightD_mul, rightD_ι, if_neg (Ne.symm h), zero_mul, mul_zero,
    add_zero, zero_add, scaleHom_ι, rightD_scaleHom, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_comm (q l i)]

/-- A left derivation at another index commutes with the adjoint up to a scalar. -/
theorem leftD_adL_of_ne {l : ι} (h : l ≠ i) (u : FreeAlgebra k ι) :
    leftD q l (adL q i u) = q i l • adL q i (leftD q l u) := by
  simp only [adL_apply, map_sub, leftD_mul, leftD_ι, if_neg (Ne.symm h), zero_mul, mul_zero,
    add_zero, zero_add, scaleHom_ι, leftD_scaleHom, smul_mul_assoc, smul_sub]

omit [DecidableEq ι] in
/-- The braided adjoint kills one. -/
theorem adL_one : adL q i (1 : FreeAlgebra k ι) = 0 := by
  rw [adL_apply, map_one, mul_one, one_mul, sub_self]

/-- The right derivation at `i` kills the strings along `i`. -/
theorem rightD_self_adString (hij : i ≠ j) (n : ℕ) : rightD q i (adString q i j n) = 0 := by
  induction n with
  | zero => rw [adString, rightD_ι, if_neg hij.symm]
  | succ n ih => simp [adString, rightD_adL, ih]

/-- The right derivation at `j` of a string. -/
theorem rightD_adString (hij : i ≠ j) (n : ℕ) :
    rightD q j (adString q i j n) =
      (∏ r ∈ range n, (1 - q i i ^ r * (q i j * q j i))) • FreeAlgebra.ι k i ^ n := by
  induction n with
  | zero => simp [adString]
  | succ n ih =>
    rw [adString, rightD_adL_of_ne q hij.symm, ih, prod_range_succ, map_smul, map_pow, scaleHom_ι,
      smul_pow, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ← pow_succ',
      ← pow_succ, ← sub_smul]
    congr 1
    ring

/-- A left derivation at another index kills the strings of positive length. -/
theorem leftD_adString_succ_of_ne {l : ι} (h : l ≠ i) (n : ℕ) :
    leftD q l (adString q i j (n + 1)) = 0 := by
  induction n with
  | zero =>
    rw [adString, leftD_adL_of_ne q h, adString, leftD_ι]
    split_ifs <;> simp [adL_one]
  | succ n ih => rw [adString, leftD_adL_of_ne q h, ih, map_zero, smul_zero]

/-- The left derivation at `i` of a string. -/
theorem leftD_self_adString (hij : i ≠ j) (n : ℕ) :
    leftD q i (adString q i j (n + 1)) =
      ((∑ r ∈ range (n + 1), q i i ^ r) * (1 - q i i ^ n * (q i j * q j i))) •
        adString q i j n := by
  induction n with
  | zero =>
    simp only [adString, adL_apply, map_sub, leftD_mul, leftD_ι, if_true, if_neg hij.symm,
      one_mul, mul_zero, add_zero, scaleHom_ι, mul_one, map_smul, smul_zero, zero_mul, zero_add,
      smul_smul]
    rw [← one_smul k (FreeAlgebra.ι k j), smul_smul, ← sub_smul, one_smul]
    simp
  | succ n ih =>
    have hsig := scaleHom_adString q i (q i) j (n + 1)
    have htau := scaleHom_adString q i (fun l => q l i) j (n + 1)
    have hsig' := scaleHom_adString q i (q i) j n
    have hrec : adString q i j (n + 1) = FreeAlgebra.ι k i * adString q i j n -
        (q i i ^ n * q i j) • (adString q i j n * FreeAlgebra.ι k i) := by
      rw [adString, adL_apply, hsig', smul_mul_assoc]
    rw [show adString q i j (n + 1 + 1) = adL q i (adString q i j (n + 1)) from rfl, adL_apply,
      map_sub, leftD_mul, leftD_mul, leftD_ι, if_pos rfl, leftD_scaleHom, ih, scaleHom_ι, hsig,
      map_smul, map_smul, htau, hsig', sum_range_succ _ (n + 1), smul_smul, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
    have hgeom : q i i * ∑ r ∈ range (n + 1), q i i ^ r =
        ∑ r ∈ range (n + 1), q i i ^ r + q i i ^ (n + 1) - 1 := by
      rw [← sum_range_succ, geom_sum_succ (n := n + 1), add_sub_cancel_right]
    have hc : (∑ r ∈ range (n + 1), q i i ^ r + q i i ^ (n + 1)) *
        (1 - q i i ^ (n + 1) * (q i j * q j i)) =
        1 - q i i ^ (n + 1) * q i j * (q i i ^ (n + 1) * q j i) +
          q i i * ((∑ r ∈ range (n + 1), q i i ^ r) * (1 - q i i ^ n * (q i j * q j i))) := by
      linear_combination -hgeom
    simp only [smul_mul_assoc, smul_smul]
    rw [hc]
    linear_combination (norm := module)
      (-q i i * ((∑ r ∈ range (n + 1), q i i ^ r) * (1 - q i i ^ n * (q i j * q j i)))) • hrec

variable {n : ℕ}

/-- **Every right derivation kills a Serre element.** -/
theorem rightD_adString_succ_eq_zero (hij : i ≠ j)
    (h : q i i ^ n * (q i j * q j i) = 1) (l : ι) :
    rightD q l (adString q i j (n + 1)) = 0 := by
  by_cases hli : l = i
  · rw [hli, rightD_self_adString q hij]
  by_cases hlj : l = j
  · rw [hlj, rightD_adString q hij, prod_range_succ, h, sub_self, mul_zero, zero_smul]
  · suffices H : ∀ m, rightD q l (adString q i j m) = 0 from H _
    intro m
    induction m with
    | zero => rw [adString, rightD_ι, if_neg (Ne.symm hlj)]
    | succ m ih => simp [adString, rightD_adL_of_ne q hli, ih]

/-- **Every left derivation kills a Serre element.** -/
theorem leftD_adString_succ_eq_zero (hij : i ≠ j)
    (h : q i i ^ n * (q i j * q j i) = 1) (l : ι) :
    leftD q l (adString q i j (n + 1)) = 0 := by
  by_cases hli : l = i
  · rw [hli, leftD_self_adString q hij, h, sub_self, mul_zero, zero_smul]
  · exact leftD_adString_succ_of_ne q hli n

end GarsideBaxter.FiniteGeneration.Pointed
