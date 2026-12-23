import Canon.Lemmas.Frobenius.Diagonal

/-!
# Permutations of the points of a diagonal Frobenius algebra

The functions on a finite set `ι` with values in a commutative ring `k` form a Frobenius algebra
whose counit is a weighted sum `f ↦ ∑ i, u i * f i` of the values.  A permutation `σ` of `ι` acts
on it by `f ↦ f ∘ σ`.  This file shows that the action respects the counit exactly if `σ` keeps
the weights, and multiplies the two legs of the coproduct of `1`, the first one moved by `σ`.
-/

namespace Frobenius

namespace Diagonal

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommRing k]

/-- A permutation of the points moves the multiples of the indicator functions. -/
theorem funLeft_single (σ : Equiv.Perm ι) (i : ι) (r : k) :
    LinearMap.funLeft k k σ (Pi.single i r) = Pi.single (σ.symm i) r := by
  funext j
  simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.eq_symm_apply]

variable [Fintype ι] (u : ι → kˣ) (σ : Equiv.Perm ι)

/-- A permutation of the points respects the weighted sum exactly if it keeps the weights. -/
theorem counit_funLeft_iff :
    (∀ f, counit u (LinearMap.funLeft k k σ f) = counit u f) ↔ ∀ i, u (σ i) = u i := by
  constructor
  · intro h i
    have := h (Pi.single (σ i) 1)
    rw [funLeft_single, counit_single, counit_single, Equiv.symm_apply_apply, mul_one,
      mul_one] at this
    exact (Units.ext this).symm
  · intro h f
    rw [counit_apply, counit_apply, ← Equiv.sum_comp σ fun i => (u i : k) * f i]
    simp [LinearMap.funLeft_apply, h]

/-- The product of the two legs of the coproduct of `1`, the first one moved by a permutation `σ`
of the points, is `(u i)⁻¹` at the points `i` that `σ` fixes and `0` at the others. -/
theorem mul'_funLeft_comul_one :
    LinearMap.mul' k (ι → k) ((LinearMap.funLeft k k σ).rTensor (ι → k) (comul u 1)) =
      fun i => if σ i = i then (((u i)⁻¹ : kˣ) : k) else 0 := by
  rw [comul_apply]
  simp only [Pi.one_apply, map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    funLeft_single]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [Equiv.eq_symm_apply]
  · intro i _ hi
    simp [hi.symm]
  · simp

end Diagonal

end Frobenius
