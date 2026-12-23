/-
The sums of Vandermonde and Saalschütz for quantum integers.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The sums of Vandermonde and Saalschütz for quantum integers

For the rising products `(a)ₙ = [a] [a + 1] ⋯ [a + n - 1]` of balanced quantum integers the
terminating sums `₂φ₁` and balanced `₃φ₂` are products, for every unit of a commutative ring and
all integers `a`, `b`, `c`.  Both sums are multiplied by their denominators, so that no quantum
integer has to be invertible.

## Main results

* `FurtherTheory.QuantumSixJ.sum_vandermonde`
* `FurtherTheory.QuantumSixJ.sum_saalschutz`
-/

open Finset QuantumGroup

namespace FurtherTheory.QuantumSixJ

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The rising product `[a] [a + 1] ⋯ [a + n - 1]`. -/
def rise (a : ℤ) (n : ℕ) : R :=
  ∏ i ∈ range n, qInt v (a + i)

/-- The empty rising product. -/
@[simp]
theorem rise_zero (a : ℤ) : rise v a 0 = 1 := by
  simp [rise]

/-- One more factor at the end. -/
theorem rise_succ (a : ℤ) (n : ℕ) : rise v a (n + 1) = rise v a n * qInt v (a + n) :=
  prod_range_succ _ _

/-- One more factor at the beginning. -/
theorem rise_succ' (a : ℤ) (n : ℕ) : rise v a (n + 1) = qInt v a * rise v (a + 1) n := by
  rw [rise, prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact prod_congr rfl fun i _ => by rw [Nat.cast_succ, add_comm (i : ℤ) 1, ← add_assoc]

/-- Pascal's rule with a free integer. -/
theorem qInt_mul_qBinomial_add (c : ℤ) (i j : ℕ) :
    qInt v c * qBinomial v (i + 1 + (j + 1)) (i + 1) =
      qInt v (c + (i + 1)) * qBinomial v (i + 1 + j) (i + 1) +
        qInt v (c - (j + 1)) * qBinomial v (i + (j + 1)) i := by
  have e : i + 1 + j = i + (j + 1) := by omega
  have h := qInt_mul_qBinomial_succ v (i + (j + 1)) i
  have e1 : (((i + (j + 1) : ℕ) : ℤ) - (i : ℤ)) = (j : ℤ) + 1 := by push_cast; ring
  have hp := qBinomial_succ_succ' v (i + (j + 1)) i
  rw [e1] at h hp
  rw [show i + 1 + (j + 1) = i + (j + 1) + 1 by omega, e, hp, sub_eq_add_neg, qInt_add v c,
    qInt_add v c, qInt_neg]
  linear_combination -((v ^ (-c) : Rˣ) : R) * h

/-- A sum over an antidiagonal splits as the entries of a triangle do. -/
theorem sum_antidiagonal_split {n : ℕ} {F P Q : ℕ → ℕ → R} (h₀ : F 0 (n + 1) = P 0 n)
    (h₁ : ∀ i j, i + j + 1 = n → F (i + 1) (j + 1) = P (i + 1) j + Q i (j + 1))
    (h₂ : F (n + 1) 0 = Q n 0) :
    ∑ p ∈ antidiagonal (n + 1), F p.1 p.2 = ∑ p ∈ antidiagonal n, (P p.1 p.2 + Q p.1 p.2) := by
  rw [Nat.sum_antidiagonal_succ, h₀, sum_add_distrib]
  cases n with
  | zero => simp [h₂]
  | succ n =>
    rw [Nat.sum_antidiagonal_succ' (f := fun p => F (p.1 + 1) p.2), h₂,
      Nat.sum_antidiagonal_succ (f := fun p => P p.1 p.2),
      Nat.sum_antidiagonal_succ' (f := fun p => Q p.1 p.2),
      sum_congr rfl fun p hp => h₁ p.1 p.2 (by rw [mem_antidiagonal.1 hp]), sum_add_distrib]
    ring

/-- **The sum of Vandermonde.** -/
theorem sum_vandermonde (n : ℕ) (a c : ℤ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * ((v ^ (-(p.1 * (c - a + n - 1))) : Rˣ) : R) *
        qBinomial v (p.1 + p.2) p.1 * rise v a p.1 * rise v (c + p.1) p.2 =
      ((v ^ (n * a) : Rˣ) : R) * rise v (c - a) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_split (F := fun i j => (-1) ^ i *
        ((v ^ (-(i * (c - a + (n + 1 : ℕ) - 1))) : Rˣ) : R) * qBinomial v (i + j) i *
          rise v a i * rise v (c + i) j)
      (P := fun i j => (-1) ^ i * ((v ^ (-(i * (c - a + n))) : Rˣ) : R) *
        qBinomial v (i + j) i * rise v a i * rise v (c + i) j * qInt v (c + n + i))
      (Q := fun i j => (-1) ^ (i + 1) * ((v ^ (-((i + 1) * (c - a + n))) : Rˣ) : R) *
        qBinomial v (i + j) i * rise v a (i + 1) * rise v (c + i) j)]
    · rw [rise_succ, show ((v ^ ((n + 1 : ℕ) * a) : Rˣ) : R) * (rise v (c - a) n *
          qInt v (c - a + n)) = ((v ^ a : Rˣ) : R) * qInt v (c - a + n) *
            (((v ^ (n * a) : Rˣ) : R) * rise v (c - a) n) by
        rw [show ((n + 1 : ℕ) : ℤ) * a = a + n * a by push_cast; ring, val_zpow_add]; ring,
        ← ih, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have h := qInt_add v (c - a + n) (a + p.1)
      rw [show c - a + n + (a + p.1) = c + n + p.1 by ring] at h
      have e1 : ((v ^ (-((p.1 + 1) * (c - a + n))) : Rˣ) : R) =
          ((v ^ (-(p.1 * (c - a + n))) : Rˣ) : R) * ((v ^ (-(c - a + n)) : Rˣ) : R) := by
        rw [← val_zpow_add]; exact val_zpow_congr v (by ring)
      have e2 : ((v ^ (-(p.1 * (c - a + n - 1))) : Rˣ) : R) * ((v ^ a : Rˣ) : R) =
          ((v ^ (-(p.1 * (c - a + n))) : Rˣ) : R) * ((v ^ (a + p.1) : Rˣ) : R) := by
        rw [← val_zpow_add, ← val_zpow_add]; exact val_zpow_congr v (by ring)
      rw [h, rise_succ, e1, pow_succ]
      linear_combination -((-1) ^ p.1 * qBinomial v (p.1 + p.2) p.1 * rise v a p.1 *
        rise v (c + p.1) p.2 * qInt v (c - a + n)) * e2
    · simp [rise_succ]
    · rintro i j rfl
      have h := qInt_mul_qBinomial_add v (c + (i + 1) + j) i j
      rw [show c + (i + 1) + j + (i + 1) = c + ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) by
        push_cast; ring, show c + (i + 1) + j - (j + 1) = c + i by ring] at h
      have e1 : ((v ^ (-(((i + 1 : ℕ) : ℤ) * (c - a + ((i + j + 1 + 1 : ℕ) : ℤ) - 1))) : Rˣ) : R) =
          ((v ^ (-(((i + 1 : ℕ) : ℤ) * (c - a + ((i + j + 1 : ℕ) : ℤ)))) : Rˣ) : R) :=
        val_zpow_congr v (by push_cast; ring)
      have e2 : ((v ^ (-(((i : ℤ) + 1) * (c - a + ((i + j + 1 : ℕ) : ℤ)))) : Rˣ) : R) =
          ((v ^ (-(((i + 1 : ℕ) : ℤ) * (c - a + ((i + j + 1 : ℕ) : ℤ)))) : Rˣ) : R) :=
        val_zpow_congr v (by push_cast; ring)
      rw [e1, e2, rise_succ v (c + ((i + 1 : ℕ) : ℤ)), rise_succ' v (c + i),
        show c + (i : ℤ) + 1 = c + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [show c + ((i : ℤ) + 1) + j = c + ((i + 1 : ℕ) : ℤ) + j by push_cast; ring] at h
      linear_combination ((-1) ^ (i + 1) *
        ((v ^ (-(((i + 1 : ℕ) : ℤ) * (c - a + ((i + j + 1 : ℕ) : ℤ)))) : Rˣ) : R) *
          rise v a (i + 1) * rise v (c + ((i + 1 : ℕ) : ℤ)) j) * h
    · simp only [rise_zero, mul_one, add_zero, qBinomial_self]
      congr 2
      exact val_zpow_congr v (by push_cast; ring)

/-- **The sum of Saalschütz.** -/
theorem sum_saalschutz (n : ℕ) (a b c : ℤ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * qBinomial v (p.1 + p.2) p.1 * rise v a p.1 *
        rise v b p.1 * rise v (c + p.1) p.2 * rise v (a + b - c - n + 1 + p.1) p.2 =
      (-1) ^ n * rise v (c - a) n * rise v (c - b) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_split (F := fun i j => (-1) ^ i * qBinomial v (i + j) i * rise v a i *
        rise v b i * rise v (c + i) j * rise v (a + b - c - (n + 1 : ℕ) + 1 + i) j)
      (P := fun i j => (-1) ^ i * qBinomial v (i + j) i * rise v a i * rise v b i *
        rise v (c + i) j * rise v (a + b - c - n + 1 + i) j *
          (qInt v (c + n + i) * qInt v (a + b - c - n + i)))
      (Q := fun i j => (-1) ^ (i + 1) * qBinomial v (i + j) i * rise v a (i + 1) *
        rise v b (i + 1) * rise v (c + i) j * rise v (a + b - c - n + 1 + i) j)]
    · rw [rise_succ, rise_succ, show (-1 : R) ^ (n + 1) * (rise v (c - a) n * qInt v (c - a + n)) *
          (rise v (c - b) n * qInt v (c - b + n)) = -(qInt v (c - a + n) * qInt v (c - b + n)) *
            ((-1) ^ n * rise v (c - a) n * rise v (c - b) n) by ring, ← ih, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      have h := qInt_mul_qInt_sub_cyclic v (c + n + p.1) (a + p.1) (c + n - b)
      rw [show a + (p.1 : ℤ) - (c + n - b) = a + b - c - n + p.1 by ring,
        show c + n - b - (c + n + p.1) = -(b + p.1) by ring,
        show c + n + (p.1 : ℤ) - (a + p.1) = c - a + n by ring, qInt_neg,
        show c + (n : ℤ) - b = c - b + n by ring] at h
      rw [rise_succ, rise_succ]
      linear_combination ((-1) ^ p.1 * qBinomial v (p.1 + p.2) p.1 * rise v a p.1 *
        rise v b p.1 * rise v (c + p.1) p.2 * rise v (a + b - c - n + 1 + p.1) p.2) * h
    · simp only [pow_zero, one_mul, qBinomial_zero_right, rise_zero, Nat.cast_zero, add_zero]
      rw [rise_succ, rise_succ' v (a + b - c - (n + 1 : ℕ) + 1),
        show a + b - c - ((n + 1 : ℕ) : ℤ) + 1 = a + b - c - n by push_cast; ring]
      ring
    · rintro i j rfl
      have h := qInt_mul_qBinomial_add v (c + (i + 1) + j) i j
      rw [show c + (i + 1) + j + (i + 1) = c + ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) by
        push_cast; ring, show c + (i + 1) + j - (j + 1) = c + i by ring] at h
      rw [rise_succ v (c + ((i + 1 : ℕ) : ℤ)), rise_succ' v (c + i),
        show c + (i : ℤ) + 1 = c + ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        rise_succ' v (a + b - c - ((i + j + 1 + 1 : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ)),
        rise_succ' v (a + b - c - ((i + j + 1 : ℕ) : ℤ) + 1 + i),
        show a + b - c - ((i + j + 1 + 1 : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) =
          a + b - c - ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        show a + b - c - ((i + j + 1 : ℕ) : ℤ) + 1 + (i : ℤ) =
          a + b - c - ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        show a + b - c - ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) + 1 =
          a + b - c - ((i + j + 1 : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [show c + ((i : ℤ) + 1) + j = c + ((i + 1 : ℕ) : ℤ) + j by push_cast; ring] at h
      linear_combination ((-1) ^ (i + 1) * rise v a (i + 1) * rise v b (i + 1) *
        rise v (c + ((i + 1 : ℕ) : ℤ)) j *
          (qInt v (a + b - c - ((i + j + 1 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ)) *
            rise v (a + b - c - ((i + j + 1 : ℕ) : ℤ) + 1 + ((i + 1 : ℕ) : ℤ)) j)) * h
    · simp

end FurtherTheory.QuantumSixJ
