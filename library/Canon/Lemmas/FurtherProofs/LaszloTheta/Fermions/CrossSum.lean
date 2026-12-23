/-
Pairs of powers on the two sides of a large power.
-/
import Canon.Lemmas.ConformalBlock.Propagation.SingularVector
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Pairs of powers on the two sides of a large power

The products of the coefficients of two Laurent series that carry a power below `m` to one from `m`
on and back are summed. The two such sums differ by the residue pairing.

## Main results

* `LaszloTheta.crossSum_eq`: the sum by the difference of the powers.
* `LaszloTheta.crossSum_sub`: the difference of the two sums is the residue pairing.
-/

noncomputable section

open CFT LieAlgebra LieAlgebra.AffineLaurent

namespace LaszloTheta

/-- The pairs of powers on the two sides of the power `m`. -/
def crossSum (f h : LaurentSeries ℂ) (m q : ℕ) : ℂ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range q,
    f.coeff (i - (m + j : ℕ)) * h.coeff ((m + j : ℕ) - i)

/-- The sum over the pairs, by their difference. -/
theorem crossSum_eq {f : LaurentSeries ℂ} (h : LaurentSeries ℂ) {m q : ℕ} (hm : q ≤ m)
    (hf : ∀ k < -(q : ℤ), f.coeff k = 0) : crossSum f h m q =
      ∑ s ∈ Finset.range q, (s + 1 : ℂ) * (f.coeff (-(s + 1 : ℤ)) * h.coeff (s + 1)) := by
  set φ : ℕ → ℂ := fun s => f.coeff (-(s + 1 : ℤ)) * h.coeff (s + 1)
  have hφ : ∀ s, q ≤ s → φ s = 0 := fun s hs => by simp only [φ]; rw [hf _ (by omega), zero_mul]
  have h1 : crossSum f h m q = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range q, φ (i + j) := by
    rw [crossSum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have := Finset.mem_range.1 hi
    simp only [φ]
    congr 2 <;> push_cast <;> omega
  have h2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range q, φ (i + j) =
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range (q - i), φ (i + j) := by
    rw [← Finset.sum_subset (Finset.range_mono hm) fun i _ hi => Finset.sum_eq_zero fun j _ =>
      hφ _ (le_add_right (not_lt.1 fun h => hi (Finset.mem_range.2 h)))]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
      fun j _ hj => hφ _ (Nat.sub_le_iff_le_add'.1
        (not_lt.1 fun h => hj (Finset.mem_range.2 h)))).symm
  rw [h1, h2, ← Finset.sum_range_diag_flip q fun i j => φ (i + j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun k hk => congrArg φ
    (Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

/-- The sums over the pairs of two series make up their residue pairing. -/
theorem crossSum_sub {f h : LaurentSeries ℂ} {m q : ℕ} (hm : q ≤ m)
    (hf : ∀ k < -(q : ℤ), f.coeff k = 0) (hh : ∀ k < -(q : ℤ), h.coeff k = 0) :
    crossSum h f m q - crossSum f h m q = LaurentSeries.residuePairing ℂ f h := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (j : ℂ) * f.coeff j * h.coeff (-j) =
      ∑ s ∈ Finset.range n, (s + 1 : ℂ) * (h.coeff (-(s + 1 : ℤ)) * f.coeff (s + 1)) -
        ∑ s ∈ Finset.range n, (s + 1 : ℂ) * (f.coeff (-(s + 1 : ℤ)) * h.coeff (s + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ,
        Finset.sum_Icc_succ_eq_add_endpoints, ih]
      push_cast
      ring_nf
  rw [crossSum_eq f hm hh, crossSum_eq h hm hf, ← key,
    Propagation.VanishesBelow.residuePairing_apply,
    FarTopology.ConformalBlocks.IsSeriesFamily.coeff_mul_eq_sum
      (Propagation.VanishesBelow.euler hf) hh]
  simp [LaurentSeries.coeff_eulerDerivation]

end LaszloTheta

end
