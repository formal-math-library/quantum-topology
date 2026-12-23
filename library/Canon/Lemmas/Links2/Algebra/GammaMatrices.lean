/-
Commutators of quadratic expressions in gamma matrices.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic expressions in gamma matrices

Let `γ i` be elements of an algebra with `γ i * γ j + γ j * γ i = -2` for `i = j` and `0` for
`i ≠ j`, and let `X` be a skew-symmetric matrix.

* `Published2.GammaMatrices.sum_mul_sub_mul_sum`: the commutator of `∑ X i j γ i γ j` with `γ k`.
* `Published2.GammaMatrices.sum_lie_sum`: the commutator of two such sums.
-/

universe u v w

namespace Published2.GammaMatrices

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K : Type u} [CommRing K] {A : Type v} [Ring A] [Algebra K A]
  {ι : Type w} [Fintype ι] [DecidableEq ι] {γ : ι → A}
  (hγ : ∀ i j, γ i * γ j + γ j * γ i = if i = j then -2 else 0) {X : Matrix ι ι K}
  (hX : X.transpose = -X)

include hγ hX

/-- The commutator of `∑ X i j γ i γ j` with `γ k` is `-4 ∑ X i k γ i`. -/
theorem sum_mul_sub_mul_sum (k : ι) :
    (∑ i, ∑ j, X i j • (γ i * γ j)) * γ k - γ k * ∑ i, ∑ j, X i j • (γ i * γ j) =
      (-4 : K) • ∑ i, X i k • γ i := by
  have h1 (i j : ι) : γ i * γ j * γ k - γ k * (γ i * γ j) =
      γ i * (if j = k then -2 else 0) - (if i = k then -2 else 0) * γ j := by
    rw [← hγ, ← hγ]
    noncomm_ring
  have h2 (i : ι) : X k i = -X i k := congrFun (congrFun hX i) k
  have h3 : (-2 : A) = algebraMap K _ (-2) := by
    rw [map_neg, map_ofNat]
  calc (∑ i, ∑ j, X i j • (γ i * γ j)) * γ k - γ k * ∑ i, ∑ j, X i j • (γ i * γ j)
      = ∑ i, ∑ j, X i j • (γ i * γ j * γ k - γ k * (γ i * γ j)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, smul_mul_assoc,
          mul_smul_comm, ← smul_sub]
    _ = ∑ i, X i k • (γ i * -2) - ∑ j, X k j • (-2 * γ j) := by
        simp only [h1, smul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp
        · rw [Finset.sum_comm]
          simp
    _ = (-4 : K) • ∑ i, X i k • γ i := by
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2, h3, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, smul_smul, ← sub_smul,
          smul_smul]
        congr 1
        ring

/-- The commutator of `∑ X i j γ i γ j` and `∑ Y i j γ i γ j` is `-4` times the sum for the
commutator of `X` and `Y`. -/
theorem sum_lie_sum (Y : Matrix ι ι K) :
    ⁅∑ i, ∑ j, X i j • (γ i * γ j), ∑ i, ∑ j, Y i j • (γ i * γ j)⁆ =
      (-4 : K) • ∑ i, ∑ j, ⁅X, Y⁆ i j • (γ i * γ j) := by
  have h1 (i j : ι) : ⁅∑ i, ∑ j, X i j • (γ i * γ j), γ i * γ j⁆ =
      (-4 : K) • ((∑ k, X k i • γ k) * γ j + γ i * ∑ k, X k j • γ k) := by
    rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← sum_mul_sub_mul_sum hγ hX,
      ← sum_mul_sub_mul_sum hγ hX, Ring.lie_def]
    noncomm_ring
  have h2 : ∑ i, ∑ j, Y i j • ((∑ k, X k i • γ k) * γ j) =
      ∑ i, ∑ j, (X * Y) i j • (γ i * γ j) := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.smul_sum, Finset.sum_smul,
      smul_mul_assoc, smul_smul, mul_comm (Y _ _)]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have h3 : ∑ i, ∑ j, Y i j • (γ i * ∑ k, X k j • γ k) =
      -∑ i, ∑ j, (Y * X) i j • (γ i * γ j) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.smul_sum, Finset.sum_smul,
      mul_smul_comm, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul, ← mul_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show X k j = -X j k from congrFun (congrFun hX j) k]
  calc ⁅∑ i, ∑ j, X i j • (γ i * γ j), ∑ i, ∑ j, Y i j • (γ i * γ j)⁆
      = ∑ i, ∑ j, Y i j • ⁅∑ i, ∑ j, X i j • (γ i * γ j), γ i * γ j⁆ := by
        simp only [← lie_smul, ← lie_sum]
    _ = (-4 : K) • (∑ i, ∑ j, (X * Y) i j • (γ i * γ j) -
          ∑ i, ∑ j, (Y * X) i j • (γ i * γ j)) := by
        simp only [h1, smul_comm _ (-4 : K), ← Finset.smul_sum]
        simp only [smul_add, Finset.sum_add_distrib, h2, h3, sub_eq_add_neg]
    _ = (-4 : K) • ∑ i, ∑ j, ⁅X, Y⁆ i j • (γ i * γ j) := by
        simp only [Ring.lie_def, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

end Published2.GammaMatrices
