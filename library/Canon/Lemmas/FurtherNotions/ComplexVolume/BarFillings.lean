/-
Fillings of the bar resolution as fillings of homogeneous tuples.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.SpecialChains

/-!
# Fillings of homogeneous tuples

A family `S` of smooth chains of matrices indexed by tuples `(g₁, …, g_k)` of elements of `SL(n, ℂ)`
extends to tuples `x = (x₀, …, x_k)` of vertices by `x₀ S (x₀⁻¹ x₁, …)`. The boundary of the bar
resolution becomes the alternating sum of the faces of `x`.

## Main definitions and results

* `Gauge.tupleChain S k x`: the chain of a tuple of vertices.
* `Gauge.chainBoundary_tupleChain`: its boundary.
-/

open Finsupp SingularSubdivision Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n k : ℕ}

/-- Left multiplications compose. -/
theorem MatrixChain.mulLeft_mulLeft (A B : Matrix (Fin n) (Fin n) ℂ) (d : MatrixChain n k) :
    MatrixChain.mulLeft A k (MatrixChain.mulLeft B k d) = MatrixChain.mulLeft (A * B) k d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ m =>
    simp only [MatrixChain.mulLeft, Manifold.pushChain_single]
    exact congrArg (single · m) (Subtype.ext (funext fun t => (mul_assoc A B _).symm))

/-- Multiplication by the unit matrix. -/
theorem MatrixChain.mulLeft_one (d : MatrixChain n k) : MatrixChain.mulLeft 1 k d = d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ m =>
    rw [MatrixChain.mulLeft, Manifold.pushChain_single]
    exact congrArg (single · m) (Subtype.ext (funext fun t => one_mul _))

/-- Left multiplication commutes with the boundary. -/
theorem MatrixChain.chainBoundary_mulLeft (A : Matrix (Fin n) (Fin n) ℂ)
    (d : MatrixChain n (k + 1)) :
    Manifold.chainBoundary k (MatrixChain.mulLeft A (k + 1) d) =
      MatrixChain.mulLeft A k (Manifold.chainBoundary k d) :=
  Manifold.chainBoundary_pushChain _ k d

/-- The chain `x₀ S (x₀⁻¹ x₁, x₁⁻¹ x₂, …)` of a tuple `x` of elements of `SL(n, ℂ)`. -/
def tupleChain (S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k) (k : ℕ)
    (x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) : MatrixChain n k :=
  MatrixChain.mulLeft (x 0) k (S k fun i => (x i.castSucc)⁻¹ * x i.succ)

variable {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k}

/-- The chains are equivariant. -/
theorem tupleChain_smul (g : SpecialLinearGroup (Fin n) ℂ)
    (x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) :
    tupleChain S k (g • x) = MatrixChain.mulLeft g k (tupleChain S k x) := by
  rw [tupleChain, tupleChain, MatrixChain.mulLeft_mulLeft]
  congr 2
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  group

/-- The chain of the partial products. -/
theorem tupleChain_partialProd (g : Fin k → SpecialLinearGroup (Fin n) ℂ) :
    tupleChain S k (Fin.partialProd g) = S k g := by
  simp only [tupleChain, Fin.partialProd_right_inv, Fin.partialProd_zero]
  exact MatrixChain.mulLeft_one _

/-- The boundary of the bar resolution as an alternating sum of faces. -/
theorem mulLeft_add_sum_contractNth (g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) :
    MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g) =
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • tupleChain S k (Fin.partialProd g ∘ i.succAbove) := by
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · rw [show Fin.partialProd g ∘ (0 : Fin (k + 2)).succAbove =
        g 0 • Fin.partialProd (Fin.tail g) from funext fun i => Fin.partialProd_succ' g i,
      tupleChain_smul, tupleChain_partialProd, Fin.val_zero, pow_zero, one_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Fin.partialProd_contractNth, tupleChain_partialProd, Fin.val_succ]

/-- The boundary of the chain of a tuple. -/
theorem chainBoundary_tupleChain (h : ∀ g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ,
      Manifold.chainBoundary k (S (k + 1) g) = MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g))
    (x : Fin (k + 2) → SpecialLinearGroup (Fin n) ℂ) :
    Manifold.chainBoundary k (tupleChain S (k + 1) x) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • tupleChain S k (x ∘ i.succAbove) := by
  rw [← Fin.partialProd_left_inv x, tupleChain_smul, tupleChain_partialProd,
    MatrixChain.chainBoundary_mulLeft, (h _).trans (mulLeft_add_sum_contractNth _), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← tupleChain_smul]
  rfl

/-- The alternating sum of the faces of a tuple is a cycle. -/
theorem chainBoundary_sum_tupleChain (h : ∀ g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ,
      Manifold.chainBoundary k (S (k + 1) g) = MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g))
    (x : Fin (k + 3) → SpecialLinearGroup (Fin n) ℂ) :
    Manifold.chainBoundary k
      (∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • tupleChain S (k + 1) (x ∘ i.succAbove)) = 0 := by
  have hb : ∀ l (y : Fin (l + 2) → SpecialLinearGroup (Fin n) ℂ),
      ∑ i : Fin (l + 2), (-1 : ℤ) ^ (i : ℕ) • tupleChain S l (y ∘ i.succAbove) =
        linearCombination ℤ (tupleChain S l)
          (TupleComplex.bdry _ (l + 1) (single y 1)) := fun l y => by
    simp only [TupleComplex.bdry_single, map_sum, map_smul, linearCombination_single, one_smul]
  have hc : ∀ c, Manifold.chainBoundary k (linearCombination ℤ (tupleChain S (k + 1)) c) =
      linearCombination ℤ (tupleChain S k) (TupleComplex.bdry _ (k + 1) c) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single y m =>
      rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, linearCombination_single,
        one_smul, chainBoundary_tupleChain h, hb]
  rw [hb, hc, TupleComplex.bdry_bdry, map_zero]

end Gauge

end
