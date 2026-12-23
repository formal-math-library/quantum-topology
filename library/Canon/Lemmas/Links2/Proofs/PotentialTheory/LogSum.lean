/-
Sums of logarithms of distances and the logarithmic potential of point charges.
-/
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LogPotential
import Canon.Published2.PotentialTheory.PointCharges

/-!
# Sums of logarithms and the potential of point charges

In the proofs the weighted sum of the logarithms of the distances to finitely many points of the
plane is a real number at every point, `Canon.Manifold.logSum`.  Officially it is the logarithmic
potential of the charges with these weights, `Published2.PotentialTheory.logPotential`, which is
infinite at a charged point.  The two agree exactly away from the charged points.

## Main results

* `Published2.Links.PotentialTheory.logSum_eq_logPotential_iff`
* `Published2.Links.PotentialTheory.logSum_eq_logPotential`: away from the given points they agree.
-/

open Published2.PotentialTheory

noncomputable section

namespace Published2.Links.PotentialTheory

variable {n : ℕ}

/-- The charges with given weights at given points; the weights at equal points are added. -/
def charges (a : Fin n → ℂ) (w : Fin n → ℝ) : ℂ →₀ ℝ := ∑ i, Finsupp.single (a i) (w i)

variable (a : Fin n → ℂ) (w : Fin n → ℝ) (z : ℂ)

/-- At every point the sum of the proofs is the contribution of the charges at the other points. -/
theorem logSum_eq_sum : Canon.Manifold.logSum a w z =
    ∑ p ∈ (charges a w).support.erase z, charges a w p * Real.log ‖z - p‖ := by
  have h : Canon.Manifold.logSum a w z = (charges a w).sum fun p m => m * Real.log ‖z - p‖ := by
    rw [charges, ← Finsupp.sum_finsetSum_index (fun p => zero_mul _) fun p b c => add_mul b c _]
    exact Finset.sum_congr rfl fun i _ =>
      (Finsupp.sum_single_index (h := fun p m => m * Real.log ‖z - p‖) (zero_mul _)).symm
  rw [h, Finsupp.sum]
  exact (Finset.sum_erase _ (by simp)).symm

/-- At every point the official potential is the infinite contribution of the charge there, if there
is one, and the sum of the proofs. -/
theorem logPotential_eq_add : logPotential (charges a w) z =
    charges a w z * ⊥ + (Canon.Manifold.logSum a w z : EReal) := by
  have h (p : ℂ) (hp : p ∈ (charges a w).support.erase z) :
      (charges a w p : EReal) * ENNReal.log (edist z p) =
        ((charges a w p * Real.log ‖z - p‖ : ℝ) : EReal) := by
    rw [edist_dist, dist_eq_norm, ENNReal.log_ofReal_of_pos
      (norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hp).symm)), EReal.coe_mul]
  have hsum : (Canon.Manifold.logSum a w z : EReal) =
      ∑ p ∈ (charges a w).support.erase z, (charges a w p : EReal) * ENNReal.log (edist z p) := by
    rw [logSum_eq_sum, Finset.sum_congr rfl h]
    exact map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _
  rw [hsum, logPotential, Finsupp.sum]
  by_cases hz : z ∈ (charges a w).support
  · rw [← Finset.add_sum_erase _ _ hz, edist_self, ENNReal.log_zero]
  · rw [Finset.erase_eq_of_notMem hz, Finsupp.notMem_support_iff.1 hz, EReal.coe_zero, zero_mul,
      zero_add]

/-- **The logarithmic potential.**  The sum of logarithms of the proofs is the official potential
exactly at the points which carry no charge. -/
theorem logSum_eq_logPotential_iff :
    (Canon.Manifold.logSum a w z : EReal) = logPotential (charges a w) z ↔ charges a w z = 0 := by
  rw [logPotential_eq_add]
  rcases lt_trichotomy (charges a w z) 0 with h | h | h
  · simp [EReal.coe_mul_bot_of_neg h, h.ne]
  · simp [h]
  · simp [EReal.coe_mul_bot_of_pos h, h.ne']

/-- Away from the given points the sum of logarithms is the official potential. -/
theorem logSum_eq_logPotential (hz : ∀ i, z ≠ a i) :
    (Canon.Manifold.logSum a w z : EReal) = logPotential (charges a w) z := by
  refine (logSum_eq_logPotential_iff a w z).2 ?_
  rw [charges, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hz i)

end Published2.Links.PotentialTheory

end
