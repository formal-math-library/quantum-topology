import Canon.Lemmas.Hopf.TwistedExponent

/-!
# The exponent of Etingof and Gelaki and extensions of the field

## Main results

* `Hopf.twistedExponent_baseChange`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {K : Type*} [Field K] [Algebra k K]
  (hH : Function.Bijective (antipode k : H → H))
  (hK : Function.Bijective (antipode K : K ⊗[k] H → K ⊗[k] H))

/-- The twisted powers commute with extension of scalars. -/
theorem twistedSweedlerPower_baseChange (n : ℕ) (h : H) :
    twistedSweedlerPower K (K ⊗[k] H) hK n ((1 : K) ⊗ₜ[k] h) =
      (1 : K) ⊗ₜ[k] twistedSweedlerPower k H hH n h := by
  have hS (m : ℕ) (h : H) : (((LinearEquiv.ofBijective (antipode K) hK).symm.toLinearMap :
      Module.End K (K ⊗[k] H)) ^ m) ((1 : K) ⊗ₜ[k] h) =
      (1 : K) ⊗ₜ[k] (((LinearEquiv.ofBijective (antipode k) hH).symm.toLinearMap :
        Module.End k H) ^ m) h := by
    rw [Module.End.pow_apply, Module.End.pow_apply]
    refine (Function.Semiconj.iterate_right (f := fun h : H => (1 : K) ⊗ₜ[k] h)
      (fun h => ((LinearEquiv.symm_apply_eq _).2 ?_).symm) m h).symm
    simp
  induction n generalizing h with
  | zero =>
    simp [twistedSweedlerPower, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  | succ n ih =>
    rw [twistedSweedlerPower, twistedSweedlerPower, LinearMap.convMul_apply, (ℛ k h).convMul_apply,
      TensorProduct.tmul_sum, TensorProduct.comul_tmul, CommSemiring.comul_apply, ← (ℛ k h).eq]
    simp [TensorProduct.tmul_sum, ih, hS, -TensorProduct.antipode_def]

/-- **The exponent does not change under extensions of the field.** -/
theorem twistedExponent_baseChange :
    twistedExponent K (K ⊗[k] H) hK = twistedExponent k H hH := by
  have key (n : ℕ) : twistedExponent K (K ⊗[k] H) hK ∣ n ↔ twistedExponent k H hH ∣ n := by
    rw [twistedExponent_dvd_iff, twistedExponent_dvd_iff]
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · refine Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective ?_
      refine (twistedSweedlerPower_baseChange hH hK n x).symm.trans ((h _).trans ?_)
      simp [Algebra.TensorProduct.one_def]
    · induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
      | tmul c x =>
        rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
          twistedSweedlerPower_baseChange hH, h]
        simp [Algebra.TensorProduct.one_def, smul_comm c]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

end Hopf
