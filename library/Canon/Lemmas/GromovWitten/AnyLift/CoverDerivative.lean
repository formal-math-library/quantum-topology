/-
The derivative of the factor of the covers in a normal weight.
-/
import Canon.Lemmas.GromovWitten.AnyLift.ChernFlow
import Canon.Lemmas.GromovWitten.AnyLift.EdgeDerivative
import Canon.Lemmas.GromovWitten.AnyLift.TwoSidedParts

/-!
# The derivative of the factor of the covers

The factor of the covers of a cycle type is a product of edges.  Its logarithmic derivative in the
second weight cancels that of the flags at both ends, up to a multiple of the degree and a high
power of the inverse weight.

## Main results

* `GromovWitten.AnyLift.derivation_coverWeight`: the derivative.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The factor of the covers as a multiple of the product of the edges. -/
theorem coverWeight_eq_smul (a b : K) (μ : ℕ →₀ ℕ) :
    coverWeight a b μ = (μ.prod fun _ n => (n.factorial : ℚ)⁻¹) •
      ((cycleParts μ).map fun m => -edgeContribution 1 a b (-1) (-1) m).prod := by
  rw [Algebra.smul_def, prod_map_cycleParts, map_finsuppProd, ← Finsupp.prod_mul]
  rfl

/-- The parts of a cycle type of degree `d` have the sum `d`. -/
theorem sum_cycleParts {d : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes d) : (cycleParts μ).sum = d := by
  have h := prod_map_cycleParts Multiplicative.ofAdd μ
  rw [← mem_cycleTypes.1 hμ, Finsupp.weight_apply]
  refine Eq.trans ?_ (congrArg Multiplicative.toAdd h)
  simp

/-- **The derivative of the factor of the covers** in the second weight `b`, up to a high power of
`b⁻¹`. -/
theorem derivation_coverWeight (D : Derivation ℚ K K) {a b : K} (ha : D a = 0) (hb : D b = 1)
    {O : Subalgebra ℚ K} (hO : b⁻¹ ∈ O) (h0 : ∀ s : ℚ, b + s ≠ 0)
    (h1 : ∀ s : ℚ, (1 + s * b⁻¹)⁻¹ ∈ O) (N : ℕ) {d : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes d) :
    ∃ c ∈ O, D (coverWeight a b μ) =
      (d * ∑ i ∈ range (2 * N + 2), (-1) ^ i / (i + 1) * b⁻¹ ^ (i + 1) -
        legScalar ![1, a, b] N (coverFlags μ) - legScalar ![-1, a + 1, b + 1] N (coverFlags μ) +
        c * b⁻¹ ^ (2 * N + 3)) * coverWeight a b μ := by
  obtain ⟨c, hc, h⟩ := derivation_prod_edge D ha hb hO h0 h1 N (L := cycleParts μ)
    fun h => (pos_of_mem_cycleParts h).ne' rfl
  refine ⟨c, hc, ?_⟩
  rw [coverWeight_eq_smul, D.map_smul, h, mul_smul_comm, sum_cycleParts hμ]
  congr 2
  have h2 (p : ℕ) : ((coverFlags μ).map fun y => flagParameter ![1, a, b] y ^ (2 * p + 1)).sum =
      ((cycleParts μ).map fun m : ℕ => (m : K)⁻¹ ^ (2 * p + 1)).sum := by
    rw [coverFlags, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun m _ => by simp [flagParameter])
  have h3 (p : ℕ) : ((coverFlags μ).map fun y => flagParameter ![-1, a + 1, b + 1] y ^
      (2 * p + 1)).sum = -((cycleParts μ).map fun m : ℕ => (m : K)⁻¹ ^ (2 * p + 1)).sum := by
    rw [← Multiset.sum_map_neg, coverFlags, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun m _ => by
      simp [flagParameter, div_eq_mul_inv, pow_succ])
  have h4 : ∑ l ∈ Icc 1 N, (bernoulli (2 * l) : K) / (2 * l) *
      ((cycleParts μ).map fun m : ℕ => (m : K)⁻¹ ^ (2 * l - 1)).sum *
        (b⁻¹ ^ (2 * l) - (b + 1)⁻¹ ^ (2 * l)) =
      ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) * b⁻¹ ^ (2 * p + 2) *
        ((cycleParts μ).map fun m : ℕ => (m : K)⁻¹ ^ (2 * p + 1)).sum -
      ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
        (b + 1)⁻¹ ^ (2 * p + 2) *
          ((cycleParts μ).map fun m : ℕ => (m : K)⁻¹ ^ (2 * p + 1)).sum := by
    have := algebraRat.charZero K
    rw [← sum_sub_distrib, range_eq_Ico]
    refine (Finset.sum_Ico_add' _ 0 N 1).symm.trans (sum_congr rfl fun p _ => ?_)
    rw [eq_ratCast, show 2 * (p + 1) - 1 = 2 * p + 1 by omega, mul_add, mul_one]
    push_cast
    ring
  rw [h4, legScalar, legScalar, coverFlags, Multiset.card_map, ← coverFlags]
  simp only [h2, h3, mul_neg, sum_neg_distrib, Matrix.cons_val]
  ring

end GromovWitten.AnyLift
