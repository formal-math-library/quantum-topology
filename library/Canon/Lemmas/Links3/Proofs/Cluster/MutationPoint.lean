import Canon.Lemmas.Cluster.Scattering.Mutation.Family
import Canon.Lemmas.Links3.Proofs.Cluster.MutationShear
import Canon.Published3.Cluster.ScatteringMutation

/-!
# Exponents in a mutated seed

The scattering diagrams of a seed and of its mutation in the direction `k` are related by a
piecewise linear map, which is `T_{k,+}` where `m k ≥ 0` and `T_{k,-}` where `m k ≤ 0`. In the
proofs `Cluster.mutationPoint` gives the coordinates of the image of an exponent in the new seed.

## Main results

* `Published3.Links.MutationPoint.mutationPoint_eq`
-/

open Matrix Cluster

namespace Published3.Links.MutationPoint

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

/-- **Exponents in a mutated seed.** On the half space of the sign `s` the proofs send an exponent
`m` to the coordinates of the official `T_{k,s} m` in the basis dual to the mutated one, for the
exchange numbers `ε i k = -d k * B i k / D`, which are integers. The side `e` on which the proofs
compute is of no influence. -/
theorem mutationPoint_eq (hB : ∀ i j : ex, B i j = -B j i) {d : ι → ℕ+} (hd : HasMultipliers B d)
    (k : ex) (e s : ℤˣ) {m : ι → ℤ} (hm : IsMultiplierExponent d m) (hs : 0 ≤ s * m k) (i : ι) :
    (mutationPoint B d k e m i : ℝ) =
      Published2.QuantumCluster.mutatedBasis
          (Matrix.of fun j _ => -((d k : ℕ) * B j k / multiplierLcm d)) k
          (fun j => (Pi.single j 1 : ι → ℝ)) i ⬝ᵥ
        Published3.Cluster.linearMutation d B k s fun j => (m j : ℝ) := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
  have hD' : (multiplierLcm d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)
  -- the shifts of the negative side
  have hc : ∀ j ≠ (k : ι), max ((Matrix.of fun j (_ : ι) =>
      -((d k : ℕ) * B j k / multiplierLcm d) : Matrix ι ι ℤ) j k) 0 =
        mutationShift B d k (-1) j := by
    intro j _
    obtain ⟨a, ha⟩ := (hd j k).2
    rw [Matrix.of_apply, mutationShift, ha, Int.mul_ediv_cancel_left _ hD, neg_one_mul,
      Int.toNat_eq_max]
  -- it is enough to compute on the negative side
  have he : mutationPoint B d k e m = mutationPoint B d k (-1) m := by
    obtain rfl | rfl := Int.units_eq_one_or e
    · exact (mutationPoint_neg hB hd k 1 hm).symm
    · rfl
  obtain ⟨t, ht⟩ := hm k
  have ht' : ((d k : ℕ) * m k : ℝ) = multiplierLcm d * t := by exact_mod_cast ht
  have hE : (mutationExponent d k (-1) m : ℤ) = max t 0 := by
    rw [mutationExponent, ht, Int.mul_ediv_cancel_left _ hD, neg_neg, one_mul, Int.toNat_eq_max]
  -- the image under the linear map of the half space
  have hT : Published3.Cluster.linearMutation d B k s (fun j => (m j : ℝ)) =
      fun j => ((m j + max t 0 * B j k : ℤ) : ℝ) := by
    have hdk : (0 : ℤ) < (d k : ℕ) := Int.natCast_pos.2 (d k).pos
    have hD0 : (0 : ℤ) < multiplierLcm d := lt_of_le_of_ne (Int.natCast_nonneg _) hD.symm
    obtain rfl | rfl := Int.units_eq_one_or s
    · have h0 : 0 ≤ t := by
        have : 0 ≤ (multiplierLcm d : ℤ) * t := ht ▸ mul_nonneg hdk.le (by simpa using hs)
        exact nonneg_of_mul_nonneg_right this hD0
      have h1 : (d k : ℕ) / (multiplierLcm d : ℝ) * m k = t := by
        rw [div_mul_eq_mul_div, ht', mul_div_cancel_left₀ _ hD']
      funext j
      simp [Published3.Cluster.linearMutation, LinearMap.transvection.apply, max_eq_left h0, h1]
    · have h0 : t ≤ 0 := by
        have : (multiplierLcm d : ℤ) * t ≤ 0 :=
          ht ▸ mul_nonpos_of_nonneg_of_nonpos hdk.le (by simpa using hs)
        exact nonpos_of_mul_nonpos_right this hD0
      simp [Published3.Cluster.linearMutation, max_eq_right h0]
  rw [he, ← MutationShear.shearPoint_eq hc, hT, shearPoint_intCast, mutationPoint, Pi.add_apply,
    hE]
  refine congrArg Int.cast ?_
  obtain rfl | hi := eq_or_ne i (k : ι)
  · simp [hkk]
  · simp only [shearPoint_of_ne hi, hkk]
    ring

end Published3.Links.MutationPoint
