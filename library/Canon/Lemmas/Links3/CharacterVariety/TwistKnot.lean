/-
The powers of a matrix in `SL₂` by Chebyshev polynomials, and Riley's representations of twist
knots.
-/
import Canon.Lemmas.Links3.CharacterVariety.RileyForm
import Canon.Published3.CharacterVariety.TwistKnot
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Riley's representations of the groups of twist knots

The powers of a matrix `W` with determinant one and trace `t` are `S_{n-1}(t) W - S_{n-2}(t)`, for
all integers `n`. This gives the condition on Riley's matrices for the relation of a twist knot.

## Main statements

* `Published3.TwistKnot.coe_zpow`: the integral powers of a matrix in `SL₂`.
* `Published3.TwistKnot.wordMatrix_relation_iff`: the relation of the twist knot for Riley's
  matrices.
* `Published3.TwistKnot.commute_mul_zpow`: why the longitude commutes with the meridian.
-/

namespace Published3.TwistKnot

open Matrix Polynomial
open FreeGroup (of)
open Published2.RileyForm

variable {R : Type*} [CommRing R]

/-- The square of a matrix in `SL₂`, by the Cayley–Hamilton theorem. -/
theorem coe_mul_self (W : SpecialLinearGroup (Fin 2) R) :
    (W : Matrix (Fin 2) (Fin 2) R) * W =
      Matrix.trace (W : Matrix (Fin 2) (Fin 2) R) • (W : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have h := W.det_coe
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two]
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

/-- The integral powers of a matrix in `SL₂` are combinations of the matrix and the identity, with
the values of Chebyshev polynomials at the trace as coefficients. -/
theorem coe_zpow (W : SpecialLinearGroup (Fin 2) R) (n : ℤ) :
    ((W ^ n : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (Chebyshev.S R (n - 1)).eval (Matrix.trace (W : Matrix (Fin 2) (Fin 2) R)) •
          (W : Matrix (Fin 2) (Fin 2) R) -
        (Chebyshev.S R (n - 2)).eval (Matrix.trace (W : Matrix (Fin 2) (Fin 2) R)) • 1 := by
  have hinv : ((W⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (W : Matrix (Fin 2) (Fin 2) R) • 1 - (W : Matrix (Fin 2) (Fin 2) R) := by
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  induction n with
  | zero => simp [Chebyshev.S_neg_one, Chebyshev.S_neg_two]
  | succ n ih =>
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih, sub_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, coe_mul_self, show ((n : ℤ) + 1 - 1) = n by ring,
      show ((n : ℤ) + 1 - 2) = n - 1 by ring,
      Chebyshev.S_eq R (n : ℤ), eval_sub, eval_mul, eval_X]
    module
  | pred n ih =>
    have hW : (W : Matrix (Fin 2) (Fin 2) R) *
        (Matrix.trace (W : Matrix (Fin 2) (Fin 2) R) • 1 - (W : Matrix (Fin 2) (Fin 2) R)) = 1 := by
      rw [mul_sub, mul_smul_comm, mul_one, coe_mul_self, sub_sub_cancel]
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv, sub_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, hW, show (-(n : ℤ) - 1 - 1) = -n - 2 by ring,
      show (-(n : ℤ) - 1 - 2) = (-n - 1) - 2 by ring, Chebyshev.S_sub_two R (-(n : ℤ) - 1),
      show (-(n : ℤ) - 1 - 1) = -n - 2 by ring, eval_sub, eval_mul, eval_X]
    module

/-- The matrix of the word of a twist knot, for Riley's matrices. -/
theorem coe_wordMatrix_word (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ word : Matrix (Fin 2) (Fin 2) R) =
      !![(1 - τ) ^ 2 + (μ : R) ^ 2 * τ, μ - ((μ⁻¹ : Rˣ) : R) * (1 - τ);
        τ * (μ - ((μ⁻¹ : Rˣ) : R) * (1 - τ)), ((μ⁻¹ : Rˣ) : R) ^ 2 * τ + 1] := by
  have h : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  simp only [word, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of]
  generalize (μ : R) = m at h ⊢
  generalize ((μ⁻¹ : Rˣ) : R) = k at h ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (m * k + 1 - 2 * τ) * h
  · linear_combination (m - k) * h
  · linear_combination (τ * m - τ * k) * h
  · linear_combination (m * k + 1) * h

/-- The matrix of the reversed word of a twist knot, for Riley's matrices. -/
theorem coe_wordMatrix_reversedWord (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ reversedWord : Matrix (Fin 2) (Fin 2) R) =
      !![1 + (μ : R) ^ 2 * τ, ((μ⁻¹ : Rˣ) : R) - μ * (1 - τ);
        τ * (((μ⁻¹ : Rˣ) : R) - μ * (1 - τ)), τ * ((μ⁻¹ : Rˣ) : R) ^ 2 + (1 - τ) ^ 2] := by
  have h : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  simp only [reversedWord, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of]
  generalize (μ : R) = m at h ⊢
  generalize ((μ⁻¹ : Rˣ) : R) = k at h ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (m * k + 1) * h
  · linear_combination (k - m) * h
  · linear_combination (τ * k - τ * m) * h
  · linear_combination (m * k + 1 - 2 * τ) * h

/-- Riley's matrices satisfy the relation of the twist knot with `n` full twists exactly when the
Riley polynomial vanishes. -/
theorem wordMatrix_relation_iff (n : ℤ) (μ : Rˣ) (τ : R) :
    wordMatrix μ τ (word ^ n * of 0) = wordMatrix μ τ (of 1 * word ^ n) ↔
      rileyPolynomial n ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) τ = 0 := by
  have h : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have ht : Matrix.trace (wordMatrix μ τ word : Matrix (Fin 2) (Fin 2) R) =
      2 + τ * (τ + ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) - 2) := by
    rw [coe_wordMatrix_word, trace_fin_two_of]
    ring
  rw [map_mul, map_mul, map_zpow, SpecialLinearGroup.ext_iff, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, coe_zpow, ht, coe_wordMatrix_word, coe_wordMatrix_zero,
    coe_wordMatrix_one, rileyPolynomial, Chebyshev.S_eq R n, eval_sub, eval_mul, eval_X]
  generalize (μ : R) = m at h ⊢
  generalize ((μ⁻¹ : Rˣ) : R) = k at h ⊢
  generalize eval (2 + τ * (τ + (m ^ 2 + k ^ 2) - 2)) (Chebyshev.S R (n - 1)) = p
  generalize eval (2 + τ * (τ + (m ^ 2 + k ^ 2) - 2)) (Chebyshev.S R (n - 2)) = q
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.smul_apply, of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one,
    smul_eq_mul, one_apply_eq, one_apply_ne zero_ne_one, one_apply_ne one_ne_zero]
  constructor
  · rintro ⟨⟨-, h1⟩, -⟩
    linear_combination h1 - p * (2 - τ) * h
  · intro h1
    exact ⟨⟨by ring, by linear_combination h1 + p * (2 - τ) * h⟩,
      by linear_combination -τ * h1 - τ * p * (2 - τ) * h, by ring⟩

section Group

variable {G : Type*} [Group G] {a b : G} {n : ℤ}

/-- The relation of a twist knot holds for the words read from right to left as well. -/
theorem reversed_relation (h : (a * b⁻¹ * a⁻¹ * b) ^ n * a = b * (a * b⁻¹ * a⁻¹ * b) ^ n) :
    (b * a⁻¹ * b⁻¹ * a) ^ n * b = a * (b * a⁻¹ * b⁻¹ * a) ^ n := by
  have hv : b * a⁻¹ * b⁻¹ * a = (b * a⁻¹) * (a * b⁻¹ * a⁻¹ * b)⁻¹ * (b * a⁻¹)⁻¹ := by group
  have h1 : a * b * a⁻¹ = b * (a * b⁻¹ * a⁻¹ * b)⁻¹ := by group
  rw [hv, conj_zpow, inv_zpow']
  generalize a * b⁻¹ * a⁻¹ * b = w at h h1 ⊢
  have h2 : w ^ (-n) * b * w ^ n = a := by rw [mul_assoc, ← h]; group
  refine mul_inv_eq_iff_eq_mul.1 ?_
  calc b * a⁻¹ * w ^ (-n) * (b * a⁻¹)⁻¹ * b * (b * a⁻¹ * w ^ (-n) * (b * a⁻¹)⁻¹)⁻¹ =
      b * a⁻¹ * (w ^ (-n) * (a * b * a⁻¹) * w ^ n) * a * b⁻¹ := by group
    _ = b * a⁻¹ * (w ^ (-n) * b * w ^ n) * w⁻¹ * a * b⁻¹ := by rw [h1]; group
    _ = b * w⁻¹ * a * b⁻¹ := by rw [h2]; group
    _ = a := by rw [← h1]; group

/-- The product of the powers of the reversed word and of the word commutes with the first
generator. -/
theorem commute_mul_zpow (h : (a * b⁻¹ * a⁻¹ * b) ^ n * a = b * (a * b⁻¹ * a⁻¹ * b) ^ n) :
    Commute ((b * a⁻¹ * b⁻¹ * a) ^ n * (a * b⁻¹ * a⁻¹ * b) ^ n) a := by
  rw [commute_iff_eq, mul_assoc, h, ← mul_assoc, reversed_relation h, mul_assoc]

/-- The longitude of the trefoil in the powers of its meridian and of the central element. -/
theorem zpow_neg_one_mul_zpow_neg_one (h : a * b * a = b * a * b) :
    (b * a⁻¹ * b⁻¹ * a) ^ (-1 : ℤ) * (a * b⁻¹ * a⁻¹ * b) ^ (-1 : ℤ) =
      (a * b * a) ^ 2 * a ^ (-6 : ℤ) := by
  have h1 : a⁻¹ * b * a = b * a * b⁻¹ := by
    refine eq_mul_inv_of_mul_eq ?_
    calc a⁻¹ * b * a * b = a⁻¹ * (b * a * b) := by group
      _ = b * a := by rw [← h]; group
  have h2 : b⁻¹ * a * b = a * b * a⁻¹ := by
    refine eq_mul_inv_of_mul_eq ?_
    calc b⁻¹ * a * b * a = b⁻¹ * (a * b * a) := by group
      _ = a * b := by rw [h]; group
  generalize hd : a * b * a = d at h ⊢
  have ha : d * a * d⁻¹ = b := by
    refine mul_inv_eq_of_eq_mul ?_
    calc d * a = b * a * b * a := by rw [h]
      _ = b * d := by rw [← hd]; group
  have hb : d * b * d⁻¹ = a := by
    refine mul_inv_eq_of_eq_mul ?_
    calc d * b = a * (b * a * b) := by rw [← hd]; group
      _ = a * d := by rw [← h]
  have h4 : b ^ (-4 : ℤ) = d⁻¹ * a ^ (-4 : ℤ) * d := by
    rw [← hb, conj_zpow]
    group
  have hc : Commute (d ^ 2) a := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc d ^ 2 * a * (d ^ 2)⁻¹ = d * (d * a * d⁻¹) * d⁻¹ := by rw [pow_two]; group
      _ = a := by rw [ha, hb]
  calc (b * a⁻¹ * b⁻¹ * a) ^ (-1 : ℤ) * (a * b⁻¹ * a⁻¹ * b) ^ (-1 : ℤ) =
      (a⁻¹ * b * a) * b ^ (-2 : ℤ) * (a * b * a⁻¹) := by group
    _ = b * a * b ^ (-4 : ℤ) * (a * b) := by rw [h1, ← h2]; group
    _ = a⁻¹ * (a * b * a) * d⁻¹ * a ^ (-4 : ℤ) * d * (a * b * a) * a⁻¹ := by rw [h4]; group
    _ = a ^ (-5 : ℤ) * d ^ 2 * a ^ (-1 : ℤ) := by rw [hd, pow_two]; group
    _ = d ^ 2 * a ^ (-6 : ℤ) := by rw [← (hc.zpow_right (-5)).eq]; group

end Group

/-- The relation of the group of a twist knot. -/
theorem knotGroup_relation (n : ℤ) :
    (a n * (b n)⁻¹ * (a n)⁻¹ * b n) ^ n * a n = b n * (a n * (b n)⁻¹ * (a n)⁻¹ * b n) ^ n := by
  have h : PresentedGroup.mk {word ^ n * of 0 * (of 1 * word ^ n)⁻¹}
      (word ^ n * of 0 * (of 1 * word ^ n)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_zpow] at h
  exact h

/-- The longitude in the generators of the group. -/
theorem longitude_eq (n : ℤ) : longitude n =
    (b n * (a n)⁻¹ * (b n)⁻¹ * a n) ^ n * (a n * (b n)⁻¹ * (a n)⁻¹ * b n) ^ n := by
  have h : PresentedGroup.mk {word ^ n * of 0 * (of 1 * word ^ n)⁻¹} (reversedWord ^ n * word ^ n) =
      PresentedGroup.mk _ reversedWord ^ n * PresentedGroup.mk _ word ^ n := by
    rw [map_mul, map_zpow, map_zpow]
  exact h

/-- Homomorphisms that agree on the two meridians are equal. -/
theorem hom_ext {G : Type*} [Group G] {n : ℤ} {φ ψ : KnotGroup n →* G} (ha : φ (a n) = ψ (a n))
    (hb : φ (b n) = ψ (b n)) : φ = ψ := by
  refine PresentedGroup.ext (φ := φ) (ψ := ψ) fun i => ?_
  fin_cases i
  exacts [ha, hb]

/-- A homomorphism from the group of a twist knot is given by two elements that satisfy the
relation. -/
theorem exists_hom_iff {G : Type*} [Group G] (f : FreeGroup (Fin 2) →* G) (n : ℤ) :
    (∃ ρ : KnotGroup n →* G, ρ (a n) = f (of 0) ∧ ρ (b n) = f (of 1)) ↔
      f (word ^ n * of 0) = f (of 1 * word ^ n) := by
  constructor
  · rintro ⟨ρ, ha, hb⟩
    have hf : f = MonoidHom.comp ρ (PresentedGroup.mk _) := FreeGroup.ext_hom _ _ fun i => by
      fin_cases i
      exacts [ha.symm, hb.symm]
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hf]
    exact (congrArg ρ (PresentedGroup.one_of_mem (Set.mem_singleton _))).trans (map_one ρ)
  · intro h
    refine ⟨PresentedGroup.toGroup (f := fun i => f (of i)) ?_, PresentedGroup.toGroup.of _,
      PresentedGroup.toGroup.of _⟩
    rintro r rfl
    have hf : FreeGroup.lift (fun i => f (of i)) = f := FreeGroup.ext_hom _ _ fun i => by simp
    rw [hf, map_mul, map_inv, h, mul_inv_cancel]

end Published3.TwistKnot
