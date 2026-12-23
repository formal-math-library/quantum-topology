import Canon.LawrenceKrammer.Matrix
import Canon.Lemmas.LawrenceKrammer.Action
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The relations between the Lawrence–Krammer matrices

The matrices `LawrenceKrammer.genMatrix q t n i` are the restrictions of the endomorphisms
`LawrenceKrammer.act q t i` of `Canon.Lemmas.LawrenceKrammer.Action` to the span of the basis
vectors `(j, k)` with `j < k < n` (`act_emb`): their entries are the coefficients of the columns
`LawrenceKrammer.column` (`genMatrix_apply`). Hence, for all `n`, the braid relations, the cubic
relation and the invertibility of the matrices, the value `q^(2n) t²` of the full twist
`(σ_{n-1} ⋯ σ_1)^n`, and the compatibility of the matrices with ring homomorphisms.
-/

namespace LawrenceKrammer

open Finsupp

variable {R : Type*} [CommRing R] (q t : R)

/-- The values of `column` are the coefficients `coeff`. -/
theorem column_apply (i j k a b : ℕ) : column q t i j k (a, b) = coeff q t i j k a b := by
  unfold column coeff
  split_ifs <;> simp [*]

open scoped Matrix

/-- The entries of the matrix of a generator are the coefficients of the columns `column`. -/
theorem genMatrix_apply (n : ℕ) (i : Fin (n - 1)) (a b : Pair n) :
    genMatrix q t n i a b = column q t i b.1.1 b.1.2 ((a.1.1 : ℕ), (a.1.2 : ℕ)) :=
  (column_apply q t i _ _ _ _).symm

/-- The matrix of a generator is the restriction of the corresponding endomorphism of the free
module on `ℕ × ℕ`. -/
theorem act_emb (n : ℕ) (i : Fin (n - 1)) (c : Pair n → R) :
    act q t i (emb n c) = emb n (genMatrix q t n i *ᵥ c) :=
  act_emb_of_column (by have := i.isLt; omega) (genMatrix_apply q t n i) c

/-- The matrices of generators that are not neighbours commute. -/
theorem genMatrix_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    genMatrix q t n i * genMatrix q t n j = genMatrix q t n j * genMatrix q t n i :=
  mul_comm_of_column (by have := j.isLt; omega) h (genMatrix_apply q t n i)
    (genMatrix_apply q t n j)

/-- The matrices of neighbouring generators satisfy the braid relation. -/
theorem genMatrix_braid {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    genMatrix q t n i * genMatrix q t n j * genMatrix q t n i =
      genMatrix q t n j * genMatrix q t n i * genMatrix q t n j :=
  braid_of_column (by have := j.isLt; omega) (genMatrix_apply q t n i)
    (by rw [h]; exact genMatrix_apply q t n j)

/-- The cubic relation `(σ - 1)(σ + q)(σ + t q²) = 0` for the matrix of a generator, in
expanded form. -/
theorem genMatrix_cubic {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * genMatrix q t n i * genMatrix q t n i +
        (q + t * q ^ 2 - 1) • (genMatrix q t n i * genMatrix q t n i) +
        (t * q ^ 3 - q - t * q ^ 2) • genMatrix q t n i = (t * q ^ 3) • 1 :=
  cubic_of_column (by have := i.isLt; omega) (genMatrix_apply q t n i)

/-- The full twist: the `n`-th power of the product `σ_{n-1} ⋯ σ_1` of the matrices of the
generators, in decreasing order, is the scalar matrix `q^(2n) t²`. -/
theorem genMatrix_fullTwist (n : ℕ) :
    (List.ofFn (genMatrix q t n)).reverse.prod ^ n =
      (q ^ (2 * n) * t ^ 2) • (1 : Matrix (Pair n) (Pair n) R) :=
  fullTwist_of_column (genMatrix_apply q t n)

/-- The matrix `σ² + (q + t q² - 1) σ + (t q³ - q - t q²)`, which is `t q³` times the inverse of
the matrix `σ` of a generator. -/
noncomputable def genAdjoint (n : ℕ) (i : Fin (n - 1)) : Matrix (Pair n) (Pair n) R :=
  genMatrix q t n i * genMatrix q t n i + (q + t * q ^ 2 - 1) • genMatrix q t n i +
    (t * q ^ 3 - q - t * q ^ 2) • 1

theorem genMatrix_mul_genAdjoint {n : ℕ} (i : Fin (n - 1)) :
    genMatrix q t n i * genAdjoint q t n i = (t * q ^ 3) • 1 := by
  rw [← genMatrix_cubic q t i, genAdjoint]
  simp only [mul_add, Matrix.mul_smul, Matrix.mul_one, mul_assoc]

theorem genAdjoint_mul_genMatrix {n : ℕ} (i : Fin (n - 1)) :
    genAdjoint q t n i * genMatrix q t n i = (t * q ^ 3) • 1 := by
  rw [← genMatrix_cubic q t i, genAdjoint]
  simp only [add_mul, Matrix.smul_mul, Matrix.one_mul, mul_assoc]

/-- The matrices of the generators are compatible with ring homomorphisms. -/
theorem genMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) (i : Fin (n - 1)) :
    (genMatrix q t n i).map f = genMatrix (f q) (f t) n i := by
  ext a b
  simp only [Matrix.map_apply, genMatrix, Matrix.of_apply, coeff]
  split_ifs <;> simp

end LawrenceKrammer
