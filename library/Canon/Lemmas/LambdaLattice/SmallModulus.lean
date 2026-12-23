import Canon.Lemmas.LambdaLattice.WeightBound
import Canon.Lemmas.Subfactor.Gap.ChainTwo

/-!
# Standard λ-lattices of modulus less than `2`

In a standard λ-lattice with `d < 2` the algebra `A 0 1` is `ℂ`: a projection `p` of `A 0 1` other
than `0` and `1` would give `d = d * tr p + d * tr (1 - p) ≥ 2`.

## Main results

* `LambdaLattice.IsStandard.alg_zero_one_eq_bot`: `A 0 1 = ℂ`.
* `LambdaLattice.IsStandard.finrank_alg_zero_one`: its dimension is `1`.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- In a standard λ-lattice of modulus less than `2` the algebra `A 0 1` is `ℂ`. -/
theorem IsStandard.alg_zero_one_eq_bot (hst : L.IsStandard) (hd : L.modulus < 2) :
    L.alg 0 1 = ⊥ := by
  have := L.alg_finite 0 1
  have h10 : (1 : 𝔄) ≠ 0 := fun h => zero_ne_one' ℂ (by rw [← L.tr_one, h, map_zero])
  obtain ⟨p, hp, -⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 1) (one_mem _)
    (IsStarProjection.one 𝔄) h10
  refine eq_bot_of_isMinimalProjection_one ?_
  by_cases hp1 : p = 1
  · rwa [hp1] at hp
  have h1 := hst.one_le_modulus_pow_mul_tr hp.1 hp.2.1 hp.2.2.1
  have h2 := hst.one_le_modulus_pow_mul_tr (sub_mem (one_mem _) hp.1) hp.2.1.one_sub
    (sub_ne_zero.2 (Ne.symm hp1))
  rw [map_sub, L.tr_one, Complex.sub_re, Complex.one_re, pow_one] at h2
  rw [pow_one] at h1
  linarith

/-- In a standard λ-lattice of modulus less than `2` the algebra `A 0 1` is one dimensional. -/
theorem IsStandard.finrank_alg_zero_one (hst : L.IsStandard) (hd : L.modulus < 2) :
    finrank ℂ (L.alg 0 1) = 1 := by
  have : Nontrivial 𝔄 := nontrivial_of_ne (1 : 𝔄) 0 fun h =>
    zero_ne_one' ℂ (by rw [← L.tr_one, h, map_zero])
  rw [hst.alg_zero_one_eq_bot hd]
  exact Subalgebra.finrank_bot

end LambdaLattice
