import Canon.Lemmas.Cluster.PoissonMutation
import Canon.Published3.Cluster.CompatiblePoisson

/-!
# Coefficient matrices of Poisson brackets on clusters

## Main results

* `isPoissonCompatible_iff`: the official compatibility of a skew-symmetric coefficient matrix with
  an exchange matrix is the condition of the proof, for some diagonal.
* `exchangeForm_agreement`: the mutated coefficient matrix is the official one.
-/

open Matrix

namespace Published3.Links.PoissonCoefficients

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- **Compatible pairs.** A coefficient matrix is officially compatible with an exchange matrix
exactly when it is skew-symmetric and forms a pair with it for some diagonal. -/
theorem isPoissonCompatible_iff (f : κ → ι) (B : Matrix ι κ ℤ) (Ω : ι → ι → K) :
    Published3.Cluster.IsPoissonCompatible f B (of Ω) ↔
      (∀ i j, Ω i j = -Ω j i) ∧ ∃ d, _root_.Cluster.IsPoissonPair f B Ω d := by
  refine and_congr ⟨fun h i j => congrFun (congrFun h j) i, fun h => ?_⟩
    (exists_congr fun d => ⟨fun h l j => ?_, fun h => ?_⟩)
  · ext i j
    exact h j i
  · have := congrFun (congrFun h l) j
    simpa [Matrix.mul_apply, eq_comm] using this
  · ext l j
    simpa [Matrix.mul_apply, eq_comm] using h l j

/-- **Mutation of the coefficients.** The coefficient matrix in the neighbouring cluster is the
official one, for every exchange matrix and every matrix `Ω`. -/
theorem exchangeForm_agreement (f : κ → ι) (B : Matrix ι κ ℤ) (Ω : ι → ι → K) (k : κ) :
    of (_root_.Cluster.exchangeForm f B k Ω) =
      Published3.Cluster.mutatedCoefficients f B (of Ω) k := by
  have hrow : ∀ j, _root_.Cluster.exchangeRow f B k Ω j =
      (∑ i with 0 < B i k, (B i k : K) * Ω i j) - Ω (f k) j := fun j => by
    rw [_root_.Cluster.exchangeRow, Finset.sum_filter]
    refine congrArg (· - Ω (f k) j) (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs with h
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    · rw [Int.toNat_of_nonpos (not_lt.1 h), Nat.cast_zero, zero_mul]
  ext i j
  simp only [_root_.Cluster.exchangeForm, Published3.Cluster.mutatedCoefficients, hrow, of_apply]

end Published3.Links.PoissonCoefficients
