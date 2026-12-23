import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.TransportMutation
import Canon.Published2.QuantumCluster.Lattice
import Canon.Published3.Cluster.ScatteringMutation

/-!
# The map of exponents across a wall

The proof that theta functions do not depend on the seed moves exponents by a linear map, one on
each side of the wall of the mutation.  It is the official map `T_k` of that side, read in the
coordinates of the mutated basis.

## Main results

* `Published3.Links.CrossingMap.crossingMap_eq`: the two linear maps agree on each side.
* `Published3.Links.CrossingMap.crossingMap_self`: the piecewise linear maps agree.
-/

open Matrix

namespace Published3.Links.CrossingMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] (S : Canon.QuantumSeed v F ex) (i : ex)

/-- **The linear maps agree**: the coordinates of the image are the values of the mutated basis on
the image under the official map of the side. -/
theorem crossingMap_eq (x m : ι → ℤ) (j : ι) : (S.crossingMap i x m j : ℝ) =
    Published2.QuantumCluster.mutatedBasis (Matrix.of fun j _ => -S.B j i) i
        (fun j => (Pi.single j 1 : ι → ℝ)) j ⬝ᵥ
      Cluster.linearMutation (fun _ => 1) S.B i (if x i < 0 then -1 else 1) fun j => m j := by
  have hD : Cluster.multiplierLcm (fun _ : ι => (1 : ℕ+)) = 1 := by
    refine Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => ?_)
    simp
  have hB : S.B i i = 0 := S.B_self i
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  rw [Published2.QuantumCluster.mutatedBasis, Canon.QuantumSeed.crossingMap]
  by_cases hj : j = i
  · subst hj
    by_cases hx : x i < 0 <;>
      simp [hx, Canon.QuantumSeed.exchangeMap_apply_self, Cluster.linearMutation,
        LinearMap.transvection.apply, hB, h1.symm]
  · rw [if_neg hj, add_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct,
      zsmul_eq_mul]
    by_cases hx : x i < 0
    · simp [hx, hj, Canon.QuantumSeed.exchangeMap_def, Canon.QuantumSeed.exchangeNeg,
        Cluster.linearMutation, h1.symm, mul_comm]
    · have hm : (S.mutate i).B j i = -S.B j i := Canon.mutateExchangeMatrix_apply_col _ _ _
      have hp : max (S.B j i : ℝ) 0 = max (-(S.B j i : ℝ)) 0 + S.B j i := by
        rcases le_total 0 (S.B j i : ℝ) with h | h <;> simp [h]
      simp [hx, hj, Canon.QuantumSeed.exchangeMap_def, Canon.QuantumSeed.exchangeNeg,
        Cluster.linearMutation, LinearMap.transvection.apply, hB, hD, hm, hp, mul_add]
      ring

/-- **The piecewise linear maps agree.** -/
theorem crossingMap_self (m : ι → ℤ) (j : ι) : (S.crossingMap i m m j : ℝ) =
    Published2.QuantumCluster.mutatedBasis (Matrix.of fun j _ => -S.B j i) i
        (fun j => (Pi.single j 1 : ι → ℝ)) j ⬝ᵥ
      Cluster.piecewiseMutation (fun _ => 1) S.B i fun j => m j := by
  rw [crossingMap_eq, Cluster.piecewiseMutation]
  simp only [Int.cast_nonneg_iff]
  split_ifs <;> first | rfl | omega

end Published3.Links.CrossingMap
