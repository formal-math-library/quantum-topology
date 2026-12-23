import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic

/-!
# Kashaev's R-matrix for `N = 3`: a model over the Eisenstein integers

For `N = 3` the number `q` is a primitive cube root of unity and all entries of Kashaev's
R-matrix and of its inverse lie in the ring `ℤ[ω]`, `ω² + ω + 1 = 0`, which Mathlib provides as
`QuadraticAlgebra ℤ (-1) (-1)`: the element `⟨x, y⟩` is `x + y ω`.  This file holds the two
matrices over that ring, the matrix of `μ_K` (there `-s = ω²`), and the identities between
them that are checked by evaluation: the entries satisfy the defining formula with the
denominators cleared, the two matrices are inverse to each other, they satisfy the Yang–Baxter
equation, and the open closures of a few braid words are the expected scalar matrices.
-/

namespace Kashaev

open YangBaxter

/-- The ring homomorphism from `ℤ[ω]` to a commutative ring that sends `ω` to a given root `u`
of `x² + x + 1`: the element `⟨x, y⟩` goes to `x + y u`. -/
def eisensteinHom {A : Type*} [CommRing A] (u : A) (hu : u ^ 2 + u + 1 = 0) :
    QuadraticAlgebra ℤ (-1) (-1) →+* A where
  toFun z := z.re + z.im * u
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination (-(z.im : A) * w.im) * hu
  map_zero' := by simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

theorem eisensteinHom_apply {A : Type*} [CommRing A] (u : A) (hu : u ^ 2 + u + 1 = 0)
    (z : QuadraticAlgebra ℤ (-1) (-1)) : eisensteinHom u hu z = z.re + z.im * u := rfl

/-- The matrix over `ℤ[ω]` with entry `![…] a b c d` in row `(c, d)` and column `(a, b)`. -/
def rThree : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (QuadraticAlgebra ℤ (-1) (-1)) :=
  fun cd ab =>
    ![![![![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, -1⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩]],
        ![![⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]]],
      ![![![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ![⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]]],
      ![![![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩], ![⟨0, 1⟩, ⟨-1, -1⟩, ⟨1, 0⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]]]]
      ab.1 ab.2 cd.1 cd.2

/-- The inverse of `rThree`, with the same arrangement of the entries. -/
def rThreeInv : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) (QuadraticAlgebra ℤ (-1) (-1)) :=
  fun cd ab =>
    ![![![![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩], ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩]],
        ![![⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]]],
      ![![![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]],
        ![![⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ![⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]]],
      ![![![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩], ![⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, -1⟩]],
        ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩]]]]
      ab.1 ab.2 cd.1 cd.2

/-- The matrix of the operator that sends `e_j` to `ω² e_{j+1}`, the index read modulo 3. -/
def muThree : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℤ (-1) (-1)) :=
  fun i j => if (i : ℕ) = ((j : ℕ) + 1) % 3 then ⟨-1, -1⟩ else 0

/-- The entries of `rThree` satisfy the formula for Kashaev's R-matrix with `q = ω`,
`q⁻¹ = ω² = -1 - ω` and the denominators cleared: when both sums of residues are less than 3,
the entry times the four products `(q)_n`, `(q⁻¹)_n` is `3 q^e`, and otherwise the entry is
zero. -/
theorem rThree_spec (a b c d : Fin 3) :
    ((((((b : ℕ) : ℤ) - (a : ℕ) - 1) % 3).toNat + ((((c : ℕ) : ℤ) - (d : ℕ)) % 3).toNat < 3 ∧
        ((((a : ℕ) : ℤ) - (c : ℕ)) % 3).toNat + ((((d : ℕ) : ℤ) - (b : ℕ)) % 3).toNat < 3) →
      rThree (c, d) (a, b) *
          ((∏ i ∈ Finset.range ((((b : ℕ) : ℤ) - (a : ℕ) - 1) % 3).toNat,
              (1 - (⟨0, 1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^ (i + 1))) *
            (∏ i ∈ Finset.range ((((a : ℕ) : ℤ) - (c : ℕ)) % 3).toNat,
              (1 - (⟨-1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^ (i + 1))) *
            (∏ i ∈ Finset.range ((((c : ℕ) : ℤ) - (d : ℕ)) % 3).toNat,
              (1 - (⟨0, 1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^ (i + 1))) *
            (∏ i ∈ Finset.range ((((d : ℕ) : ℤ) - (b : ℕ)) % 3).toNat,
              (1 - (⟨-1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^ (i + 1)))) =
        3 * (⟨0, 1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^
          ((1 + ((c : ℕ) : ℤ) - (b : ℕ) + (((a : ℕ) : ℤ) - (d : ℕ)) * (((c : ℕ) : ℤ) - (b : ℕ))) %
            3).toNat) ∧
      (¬ (((((b : ℕ) : ℤ) - (a : ℕ) - 1) % 3).toNat + ((((c : ℕ) : ℤ) - (d : ℕ)) % 3).toNat < 3 ∧
          ((((a : ℕ) : ℤ) - (c : ℕ)) % 3).toNat + ((((d : ℕ) : ℤ) - (b : ℕ)) % 3).toNat < 3) →
        rThree (c, d) (a, b) = 0) := by
  revert a b c d
  decide +kernel

theorem rThree_mul_rThreeInv : rThree * rThreeInv = 1 := by decide +kernel

/-- The Yang–Baxter equation for `rThree`, entry by entry. -/
theorem rThree_yangBaxter (a b c d e f : Fin 3) :
    ∑ x, ∑ y, ∑ z, rThree (d, e) (x, z) * rThree (z, f) (y, c) * rThree (x, y) (a, b) =
      ∑ x, ∑ y, ∑ z, rThree (e, f) (x, z) * rThree (d, x) (a, y) * rThree (y, z) (b, c) := by
  revert a b c d e f
  decide +kernel

/-- The partial trace of `rThreeInv (1 ⊗ muThree)` over the second factor is `ω = (ω²)⁻¹`. -/
theorem sum_rThreeInv_mul_muThree (i k : Fin 3) :
    ∑ j, ∑ j', rThreeInv (i, j) (k, j') * muThree j' j = if i = k then ⟨0, 1⟩ else 0 := by
  revert i k
  decide +kernel

theorem oneTangle_rThree_neg_kink :
    oneTangle rThree rThreeInv muThree 2 [(0, false)] = Matrix.diagonal fun _ => ⟨0, 1⟩ := by
  decide +kernel

theorem oneTangle_rThree_trefoil :
    oneTangle rThree rThreeInv muThree 2 [(0, true), (0, true), (0, true)] =
      Matrix.diagonal fun _ => ⟨1, 6⟩ := by decide +kernel

theorem oneTangle_rThree_trefoil_mirror :
    oneTangle rThree rThreeInv muThree 2 [(0, false), (0, false), (0, false)] =
      Matrix.diagonal fun _ => ⟨-5, -6⟩ := by decide +kernel

/-- The matrix of the word `σ₀ σ₁⁻¹` on three strands for `rThree` and `rThreeInv`, written
with a single sum: the entry in row `b` and column `a` is
`∑_x rThree (b₀, b₁) (a₀, x) * rThreeInv (x, b₂) (a₁, a₂)`. -/
def halfFigureEightThree :
    Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) (QuadraticAlgebra ℤ (-1) (-1)) :=
  fun b a => ∑ x, rThree (b 0, b 1) (a 0, x) * rThreeInv (x, b 2) (a 1, a 2)

theorem wordMatrix_rThree_halfFigureEight :
    wordMatrix rThree rThreeInv 3 [(0, true), (1, false)] = halfFigureEightThree := by
  decide +kernel

/-- The open closure of the figure-eight braid word, with the matrix of the word written as
the square of `halfFigureEightThree`, is the scalar `13`. -/
theorem oneTangle_rThree_figureEight_aux :
    (Matrix.of fun i l : Fin 3 => ∑ b : Fin 3 → Fin 3, ∑ a : Fin 3 → Fin 3,
      if ∀ j : Fin 3, j.val = 0 → b j = i ∧ a j = l then
        (halfFigureEightThree * halfFigureEightThree) b a *
          ∏ j : Fin 3, if j.val = 0 then 1 else muThree (a j) (b j)
      else 0) = Matrix.diagonal fun _ => ⟨13, 0⟩ := by
  decide +kernel

/-- The open closure of the figure-eight braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` for `rThree`, `rThreeInv`
and `muThree` is the scalar `13`. -/
theorem oneTangle_rThree_figureEight :
    oneTangle rThree rThreeInv muThree 3 [(0, true), (1, false), (0, true), (1, false)] =
      Matrix.diagonal fun _ => ⟨13, 0⟩ := by
  have h : wordMatrix rThree rThreeInv 3 [(0, true), (1, false), (0, true), (1, false)] =
      halfFigureEightThree * halfFigureEightThree := by
    rw [← wordMatrix_rThree_halfFigureEight, ← wordMatrix_append]
    rfl
  rw [← oneTangle_rThree_figureEight_aux]
  unfold oneTangle
  rw [h]
  rfl

end Kashaev
