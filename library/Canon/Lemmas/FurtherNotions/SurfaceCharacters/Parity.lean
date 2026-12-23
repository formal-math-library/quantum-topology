/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Equations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polynomials in the matrices of a family, sorted by parity in two letters

A family of two-by-two matrices, indexed by letters, is a point of an affine space.  On the families
whose matrices at two letters `a` and `b` have determinant one, a polynomial in the entries is the
sum of four polynomials which are homogeneous in the matrices at `a` and at `b`, one for each pair
of parities of the two degrees.  They are found by averaging over the changes of sign of the two
matrices.

## Main definitions and results

* `FurtherNotions.SurfaceCharacters.coordinates X`: the point of the affine space of a family.
* `FurtherNotions.SurfaceCharacters.scale a b s t X`: the family with the matrices at `a` and `b`
  multiplied by scalars.
* `FurtherNotions.SurfaceCharacters.IsBihomogeneous a b m n p`: homogeneity of degrees `m` and `n`.
* `FurtherNotions.SurfaceCharacters.exists_parity_average`: the decomposition.
-/

open Matrix MvPolynomial CharacterVariety

namespace FurtherNotions.SurfaceCharacters

variable {α : Type*}

/-- The coordinates of a family of two-by-two matrices: the entries of its members. -/
def coordinates (X : α → Matrix (Fin 2) (Fin 2) ℂ) : α × Fin 2 × Fin 2 → ℂ :=
  fun q => X q.1 q.2.1 q.2.2

/-- The matrix of a letter at the coordinates of a family is the member of the family. -/
@[simp]
theorem pointMatrix_coordinates (X : α → Matrix (Fin 2) (Fin 2) ℂ) (a : α) :
    pointMatrix (coordinates X) a = X a := by
  ext i j
  rfl

/-- Every point of the affine space of the coordinates belongs to a family. -/
@[simp]
theorem coordinates_pointMatrix (x : α × Fin 2 × Fin 2 → ℂ) :
    coordinates (pointMatrix x) = x :=
  rfl

/-- The determinant of the generic matrix of a letter, evaluated at a family. -/
theorem eval_coordinates_det (X : α → Matrix (Fin 2) (Fin 2) ℂ) (a : α) :
    eval (coordinates X) (generatorMatrix ℂ a).det = (X a).det := by
  simp [generatorMatrix, coordinates, Matrix.det_fin_two]

variable [DecidableEq α]

/-- The family with the matrices of two letters multiplied by scalars. -/
def scale (a b : α) (s t : ℂ) (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    α → Matrix (Fin 2) (Fin 2) ℂ :=
  Function.update (Function.update X a (s • X a)) b (t • X b)

variable {a b : α}

/-- The matrix at the first letter is multiplied by the first scalar. -/
theorem scale_left (hab : a ≠ b) (s t : ℂ) (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    scale a b s t X a = s • X a := by
  rw [scale, Function.update_of_ne hab, Function.update_self]

/-- The matrix at the second letter is multiplied by the second scalar. -/
theorem scale_right (s t : ℂ) (X : α → Matrix (Fin 2) (Fin 2) ℂ) :
    scale a b s t X b = t • X b := by
  rw [scale, Function.update_self]

/-- The matrices at the other letters stay. -/
theorem scale_of_ne {c : α} (ha : c ≠ a) (hb : c ≠ b) (s t : ℂ)
    (X : α → Matrix (Fin 2) (Fin 2) ℂ) : scale a b s t X c = X c := by
  rw [scale, Function.update_of_ne hb, Function.update_of_ne ha]

/-- A polynomial in the entries of a family is bihomogeneous of degrees `m` and `n` in two
letters. -/
def IsBihomogeneous (a b : α) (m n : ℕ) (p : MvPolynomial (α × Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ (s t : ℂ) (X : α → Matrix (Fin 2) (Fin 2) ℂ),
    eval (coordinates (scale a b s t X)) p = s ^ m * t ^ n * eval (coordinates X) p

/-- The degrees of a product are the sums of the degrees. -/
theorem IsBihomogeneous.mul {m n m' n' : ℕ} {p q : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hp : IsBihomogeneous a b m n p) (hq : IsBihomogeneous a b m' n' q) :
    IsBihomogeneous a b (m + m') (n + n') (p * q) := fun s t X => by
  rw [map_mul, map_mul, hp, hq]
  ring

/-- The sum of two polynomials of the same degrees has these degrees. -/
theorem IsBihomogeneous.add {m n : ℕ} {p q : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hp : IsBihomogeneous a b m n p) (hq : IsBihomogeneous a b m n q) :
    IsBihomogeneous a b m n (p + q) := fun s t X => by
  rw [map_add, map_add, hp, hq]
  ring

/-- The degrees of a power are multiples of the degrees. -/
theorem IsBihomogeneous.pow {m n : ℕ} {p : MvPolynomial (α × Fin 2 × Fin 2) ℂ}
    (hp : IsBihomogeneous a b m n p) (k : ℕ) : IsBihomogeneous a b (k * m) (k * n) (p ^ k) :=
  fun s t X => by
  rw [map_pow, map_pow, hp, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm n]

/-- The determinant at the first letter has the degrees `2` and `0`. -/
theorem isBihomogeneous_det_left (hab : a ≠ b) :
    IsBihomogeneous a b 2 0 (generatorMatrix ℂ a).det := fun s t X => by
  rw [eval_coordinates_det, eval_coordinates_det, scale_left hab, det_smul, Fintype.card_fin,
    pow_zero, mul_one]

/-- The determinant at the second letter has the degrees `0` and `2`. -/
theorem isBihomogeneous_det_right : IsBihomogeneous a b 0 2 (generatorMatrix ℂ b).det :=
  fun s t X => by
  rw [eval_coordinates_det, eval_coordinates_det, scale_right, det_smul, Fintype.card_fin,
    pow_zero, one_mul]

/-- The zero polynomial has all degrees. -/
theorem isBihomogeneous_zero (m n : ℕ) : IsBihomogeneous a b m n 0 := fun s t X => by simp

/-- A constant has the degrees `0` and `0`. -/
theorem isBihomogeneous_C (c : ℂ) : IsBihomogeneous a b 0 0 (C c) := fun s t X => by simp

/-- **Parity.**  On the families whose matrices at the letters `a` and `b` have determinant `1`
every polynomial in the entries is the sum of four polynomials, one for each pair of parities of
the degrees in `a` and in `b`, whose degrees in `a` and in `b` differ by at most one. -/
theorem exists_parity (hab : a ≠ b) (p : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :
    ∃ (N : ℕ) (F : Bool → Bool → MvPolynomial (α × Fin 2 × Fin 2) ℂ),
      (∀ ε δ, IsBihomogeneous a b (2 * N + ε.toNat) (2 * N + δ.toNat) (F ε δ)) ∧
      ∀ X : α → Matrix (Fin 2) (Fin 2) ℂ, (X a).det = 1 → (X b).det = 1 →
        eval (coordinates X) p = ∑ ε, ∑ δ, eval (coordinates X) (F ε δ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun ε δ => bif ε || δ then 0 else C c, fun ε δ => ?_, fun X _ _ => ?_⟩
    · cases ε <;> cases δ
      · exact isBihomogeneous_C c
      all_goals exact isBihomogeneous_zero _ _
    · simp
  | add p q hp hq =>
    obtain ⟨N, F, hF, hF'⟩ := hp
    obtain ⟨M, G, hG, hG'⟩ := hq
    let Δ : MvPolynomial (α × Fin 2 × Fin 2) ℂ :=
      (generatorMatrix ℂ a).det * (generatorMatrix ℂ b).det
    have hΔ : IsBihomogeneous a b 2 2 Δ := (isBihomogeneous_det_left hab).mul
      isBihomogeneous_det_right
    refine ⟨N + M, fun ε δ => Δ ^ M * F ε δ + Δ ^ N * G ε δ, fun ε δ => ?_, fun X ha hb => ?_⟩
    · have h1 := (hΔ.pow M).mul (hF ε δ)
      have h2 := (hΔ.pow N).mul (hG ε δ)
      rw [show M * 2 + (2 * N + ε.toNat) = 2 * (N + M) + ε.toNat by ring,
        show M * 2 + (2 * N + δ.toNat) = 2 * (N + M) + δ.toNat by ring] at h1
      rw [show N * 2 + (2 * M + ε.toNat) = 2 * (N + M) + ε.toNat by ring,
        show N * 2 + (2 * M + δ.toNat) = 2 * (N + M) + δ.toNat by ring] at h2
      exact h1.add h2
    · have h1 : eval (coordinates X) Δ = 1 := by
        rw [map_mul, eval_coordinates_det, eval_coordinates_det, ha, hb, mul_one]
      simp only [map_add, map_mul, map_pow, h1, one_pow, one_mul, hF' X ha hb, hG' X ha hb,
        Finset.sum_add_distrib]
  | mul_X p q hp =>
    obtain ⟨N, F, hF, hF'⟩ := hp
    obtain ⟨c, i, j⟩ := q
    by_cases hca : c = a
    · subst hca
      refine ⟨N + 1, fun ε δ => (bif ε then (generatorMatrix ℂ c).det else 1) *
        (generatorMatrix ℂ b).det * (F (!ε) δ * X (c, i, j)), fun ε δ => ?_, fun Y ha hb => ?_⟩
      · have hX : IsBihomogeneous c b 1 0 (X (c, i, j) : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :=
          fun s t Y => by simp [coordinates, scale_left hab]
        cases ε
        · have h1 := (isBihomogeneous_C (a := c) (b := b) 1).mul isBihomogeneous_det_right |>.mul
            ((hF true δ).mul hX)
          rw [C_1] at h1
          convert h1 using 1 <;> simp <;> ring
        · have h1 := (isBihomogeneous_det_left hab).mul isBihomogeneous_det_right |>.mul
            ((hF false δ).mul hX)
          convert h1 using 1 <;> simp <;> ring
      · have h1 : ∀ ε : Bool,
            eval (coordinates Y) (bif ε then (generatorMatrix ℂ c).det else 1) = 1 :=
          fun ε => by cases ε <;> simp [eval_coordinates_det, ha]
        simp only [map_mul, h1, eval_coordinates_det, hb, hF' Y ha hb, one_mul]
        simp
        ring
    · by_cases hcb : c = b
      · subst hcb
        refine ⟨N + 1, fun ε δ => (bif δ then (generatorMatrix ℂ c).det else 1) *
          (generatorMatrix ℂ a).det * (F ε (!δ) * X (c, i, j)), fun ε δ => ?_, fun Y ha hb => ?_⟩
        · have hX : IsBihomogeneous a c 0 1 (X (c, i, j) : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :=
            fun s t Y => by simp [coordinates, scale_right]
          cases δ
          · have h1 := (isBihomogeneous_C (a := a) (b := c) 1).mul (isBihomogeneous_det_left hab)
              |>.mul ((hF ε true).mul hX)
            rw [C_1] at h1
            convert h1 using 1 <;> simp <;> ring
          · have h1 := (isBihomogeneous_det_right (a := a)).mul (isBihomogeneous_det_left hab)
              |>.mul ((hF ε false).mul hX)
            convert h1 using 1 <;> simp <;> ring
        · have h1 : ∀ δ : Bool,
              eval (coordinates Y) (bif δ then (generatorMatrix ℂ c).det else 1) = 1 :=
            fun δ => by cases δ <;> simp [eval_coordinates_det, hb]
          simp only [map_mul, h1, eval_coordinates_det, ha, hF' Y ha hb, one_mul]
          simp
          ring
      · refine ⟨N, fun ε δ => F ε δ * X (c, i, j), fun ε δ => ?_, fun Y ha hb => ?_⟩
        · have hX : IsBihomogeneous a b 0 0 (X (c, i, j) : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :=
            fun s t Y => by simp [coordinates, scale_of_ne hca hcb]
          exact (hF ε δ).mul hX
        · simp only [map_mul, hF' Y ha hb, Finset.sum_mul]

/-- The sign of a parity: `-1` for `true`, `1` for `false`. -/
def sgn (σ : Bool) : ℂ := bif σ then -1 else 1

/-- The square of a sign is `1`. -/
theorem sgn_mul_self (σ : Bool) : sgn σ * sgn σ = 1 := by
  cases σ <;> simp [sgn]

/-- **The parts of given parities.**  The four polynomials of `exists_parity` are found by averaging
over the changes of sign of the matrices of the two letters. -/
theorem exists_parity_average (hab : a ≠ b) (p : MvPolynomial (α × Fin 2 × Fin 2) ℂ) :
    ∃ (N : ℕ) (F : Bool → Bool → MvPolynomial (α × Fin 2 × Fin 2) ℂ),
      (∀ ε δ, IsBihomogeneous a b (2 * N + ε.toNat) (2 * N + δ.toNat) (F ε δ)) ∧
      (∀ X : α → Matrix (Fin 2) (Fin 2) ℂ, (X a).det = 1 → (X b).det = 1 →
        eval (coordinates X) p = ∑ ε, ∑ δ, eval (coordinates X) (F ε δ)) ∧
      ∀ X : α → Matrix (Fin 2) (Fin 2) ℂ, (X a).det = 1 → (X b).det = 1 → ∀ ε δ,
        4 * eval (coordinates X) (F ε δ) = ∑ σ, ∑ τ, sgn σ ^ ε.toNat * sgn τ ^ δ.toNat *
          eval (coordinates (scale a b (sgn σ) (sgn τ) X)) p := by
  obtain ⟨N, F, hF, hF'⟩ := exists_parity hab p
  refine ⟨N, F, hF, hF', fun X ha hb ε δ => ?_⟩
  have h1 : ∀ σ τ, eval (coordinates (scale a b (sgn σ) (sgn τ) X)) p =
      ∑ ε, ∑ δ, sgn σ ^ ε.toNat * sgn τ ^ δ.toNat * eval (coordinates X) (F ε δ) := fun σ τ => by
    rw [hF' _
      (by rw [scale_left hab, det_smul, Fintype.card_fin, pow_two, sgn_mul_self, one_mul, ha])
      (by rw [scale_right, det_smul, Fintype.card_fin, pow_two, sgn_mul_self, one_mul, hb])]
    refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [hF ε δ, pow_add, pow_add, pow_mul, pow_mul, pow_two, pow_two, sgn_mul_self, sgn_mul_self,
      one_pow, one_mul, one_mul]
  simp only [h1, Fintype.sum_bool]
  cases ε <;> cases δ <;> simp [sgn] <;> ring

end FurtherNotions.SurfaceCharacters
