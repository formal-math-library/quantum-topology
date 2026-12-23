/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Twist
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Exponentials of nilpotent matrices times Laurent series

The letters of the words of root loops in a representation are the exponentials of a nilpotent
complex matrix `E` times a Laurent series `f`.

## Main definitions

* `BasicBundle.Theta.expMatrix E f`: the exponential.
* `BasicBundle.Theta.expUnit hE f`: the exponential as an invertible matrix.

## Main results

* `BasicBundle.Theta.mapLetter_expUnit`: maps of algebras commute with the exponential.
* `BasicBundle.Theta.le_orderTop_expMatrix`: the poles of the entries.
* `BasicBundle.Theta.lt_of_expMatrix_sub_one_ne_zero`: the exponential is unipotent.
-/

noncomputable section

open Finset PowerSeries

namespace BasicBundle.Theta

variable {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exponential** of a nilpotent matrix times a Laurent series. -/
def expMatrix (E : Matrix ι ι ℂ) (f : LaurentSeries R) : Matrix ι ι (LaurentSeries R) :=
  ∑ k ∈ range (nilpotencyClass E),
    f ^ k • (E ^ k).map fun c => HahnSeries.C (algebraMap ℂ R ((k.factorial : ℂ)⁻¹ * c))

/-- The exponential as a sum of any length. -/
theorem expMatrix_eq_sum {E : Matrix ι ι ℂ} {n : ℕ} (hn : E ^ n = 0) (f : LaurentSeries R) :
    expMatrix E f = ∑ k ∈ range n,
      f ^ k • (E ^ k).map fun c => HahnSeries.C (algebraMap ℂ R ((k.factorial : ℂ)⁻¹ * c)) := by
  refine sum_subset (range_mono (csInf_le' hn)) fun k _ hk => ?_
  rw [pow_eq_zero_of_le (not_lt.1 fun h => hk (mem_range.2 h)) (pow_nilpotencyClass ⟨n, hn⟩)]
  ext i j
  simp

/-- The exponentials of opposite series are inverse. -/
theorem expMatrix_mul_expMatrix_neg {E : Matrix ι ι ℂ} (hE : IsNilpotent E)
    (f : LaurentSeries R) : expMatrix E f * expMatrix E (-f) = 1 := by
  let c : ℂ →+* LaurentSeries R := HahnSeries.C.comp (algebraMap ℂ R)
  let : Module ℚ (Matrix ι ι (LaurentSeries R)) := Module.compHom _ (c.comp (algebraMap ℚ ℂ))
  obtain ⟨n, hn⟩ := hE
  have hpow (h : LaurentSeries R) (k : ℕ) :
      (h • c.mapMatrix E) ^ k = h ^ k • c.mapMatrix (E ^ k) := by rw [smul_pow, map_pow]
  have hexp (h : LaurentSeries R) : expMatrix E h = IsNilpotent.exp (h • c.mapMatrix E) := by
    rw [expMatrix_eq_sum hn,
      IsNilpotent.exp_eq_sum (k := n) (by rw [hpow, hn, map_zero, smul_zero])]
    refine sum_congr rfl fun k _ => ?_
    rw [hpow]
    ext1 i j
    change h ^ k * c ((k.factorial : ℂ)⁻¹ * (E ^ k) i j) =
      c (algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹) * (h ^ k * c ((E ^ k) i j))
    rw [map_mul, map_inv₀ (algebraMap ℚ ℂ), map_natCast, mul_left_comm]
  rw [hexp, hexp, neg_smul]
  exact IsNilpotent.exp_mul_exp_neg_self ⟨n, by rw [hpow, hn, map_zero, smul_zero]⟩

/-- **The exponential as an invertible matrix.** -/
def expUnit {E : Matrix ι ι ℂ} (hE : IsNilpotent E) (f : LaurentSeries R) :
    (Matrix ι ι (LaurentSeries R))ˣ where
  val := expMatrix E f
  inv := expMatrix E (-f)
  val_inv := expMatrix_mul_expMatrix_neg hE f
  inv_val := by simpa using expMatrix_mul_expMatrix_neg hE (-f)

/-- Maps of algebras commute with the exponential. -/
theorem mapLetter_expUnit {S : Type*} [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S)
    {E : Matrix ι ι ℂ} (hE : IsNilpotent E) (f : LaurentSeries R) :
    mapLetter φ (expUnit hE f) = expUnit hE (LaurentSeries.mapCoeffAlgHom φ f) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change LaurentSeries.mapCoeffAlgHom φ (expMatrix E f i j) = expMatrix E _ i j
  rw [expMatrix, expMatrix, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul, map_mul, map_pow]
  refine congrArg _ ((HahnSeries.map_C _ φ.toRingHom).trans ?_)
  exact congrArg _ (φ.commutes _)

omit [Algebra ℂ R] in
/-- The poles of a power. -/
theorem le_orderTop_pow {p : ℕ} {f : LaurentSeries R}
    (hf : ((-p : ℤ) : WithTop ℤ) ≤ f.orderTop) (k : ℕ) :
    ((-(k * p) : ℤ) : WithTop ℤ) ≤ (f ^ k).orderTop := by
  induction k with
  | zero => simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (le_of_eq ?_) ((add_le_add ih hf).trans HahnSeries.orderTop_add_le_mul)
    rw [← WithTop.coe_add]
    congr 1
    push_cast
    ring

/-- The poles of the exponential. -/
theorem le_orderTop_expMatrix {E : Matrix ι ι ℂ} {n p : ℕ} (hn : E ^ n = 0) {f : LaurentSeries R}
    (hf : ((-p : ℤ) : WithTop ℤ) ≤ f.orderTop) (i j : ι) :
    ((-(n * p) : ℤ) : WithTop ℤ) ≤ (expMatrix E f i j).orderTop := by
  rw [expMatrix_eq_sum hn, Matrix.sum_apply]
  refine sum_induction _ (fun f : LaurentSeries R => ((-(n * p) : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (fun f h hf hh => (le_min hf hh).trans HahnSeries.min_orderTop_le_orderTop_add)
    (le_top.trans_eq HahnSeries.orderTop_zero.symm) fun k hk => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  have h : ((-(n * p) : ℤ) : WithTop ℤ) ≤ ((-(k * p) : ℤ) : WithTop ℤ) + 0 := by
    rw [add_zero, WithTop.coe_le_coe, neg_le_neg_iff]
    exact_mod_cast Nat.mul_le_mul_right p (mem_range.1 hk).le
  exact h.trans ((add_le_add (le_orderTop_pow hf k) HahnSeries.orderTop_single_le).trans
    HahnSeries.orderTop_add_le_mul)

/-- The powers of a matrix that raises weights. -/
theorem add_le_of_pow_ne_zero {E : Matrix ι ι ℂ} {wt : ι → ℕ}
    (hE : ∀ i j, E i j ≠ 0 → wt j < wt i) {k : ℕ} {i j : ι} (h : (E ^ k) i j ≠ 0) :
    wt j + k ≤ wt i := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = j := by
      by_contra hij
      exact h (Matrix.one_apply_ne hij)
    exact le_rfl
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := hE i l (left_ne_zero_of_mul hl)
    have h2 := ih (right_ne_zero_of_mul hl)
    omega

/-- A matrix that raises weights is nilpotent. -/
theorem pow_eq_zero_of_raises {E : Matrix ι ι ℂ} {wt : ι → ℕ}
    (hE : ∀ i j, E i j ≠ 0 → wt j < wt i) {d : ℕ} (hd : ∀ i, wt i < d) : E ^ d = 0 := by
  ext i j
  by_contra h
  have h1 := add_le_of_pow_ne_zero hE h
  have h2 := hd i
  omega

/-- A matrix that raises weights has an exponential which is unipotent. -/
theorem lt_of_expMatrix_sub_one_ne_zero {E : Matrix ι ι ℂ} {wt : ι → ℕ}
    (hE : ∀ i j, E i j ≠ 0 → wt j < wt i) (f : LaurentSeries R) {i j : ι}
    (h : (expMatrix E f - 1) i j ≠ 0) : wt j < wt i := by
  rw [expMatrix_eq_sum (pow_eq_zero_of_raises hE (d := univ.sup wt + 1) fun i =>
    Nat.lt_succ_of_le (le_sup (mem_univ i))), sum_range_succ'] at h
  have h0 : f ^ 0 • ((E ^ 0).map fun c =>
      HahnSeries.C (algebraMap ℂ R (((0 : ℕ).factorial : ℂ)⁻¹ * c))) =
        (1 : Matrix ι ι (LaurentSeries R)) := by
    ext1 i j
    rw [pow_zero, one_smul, pow_zero, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [h0, add_sub_cancel_right, Matrix.sum_apply] at h
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  have := add_le_of_pow_ne_zero hE (k := k + 1) (i := i) (j := j) fun h' => hk <| by
    rw [Matrix.smul_apply, Matrix.map_apply, h', mul_zero, map_zero, map_zero, smul_zero]
  omega

end BasicBundle.Theta
