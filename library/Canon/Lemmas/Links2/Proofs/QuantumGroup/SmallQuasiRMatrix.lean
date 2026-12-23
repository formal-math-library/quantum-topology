import Canon.Bridge.Proofs.HenningsSmall.SmallWeights
import Canon.Published2.SmallSl2.QuasiRMatrix
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix

/-!
# The quasi-R-matrices of the truncated quantum group of `sl₂`

The proofs work in the quotient `U'` of `U_ζ(sl₂)` by `E ^ ℓ` and `F ^ ℓ`, where the power `K ^ ℓ`
is free. The official quasi-R-matrix `Θ_ζ` belongs to the small quantum group `u_ζ(sl₂)`, the
quotient of `U'` by `K ^ ℓ = 1`. The element `Θ₋` of the proofs is given by the official formula,
and the other two elements of the proofs come from `Θ_ζ` by the inverse, the flip and the
conjugation by the official diagonal part `D_ζ`.

## Main results

* `Published2.Links.SmallQuasiRMatrix.thetaNeg_eq`: the formula for `Θ₋`.
* `Published2.Links.SmallQuasiRMatrix.projectionPair_thetaNeg`: the image of `Θ₋` is `Θ_ζ`.
* `Published2.Links.SmallQuasiRMatrix.projectionPair_truncTheta`: the image of `Θ` is the inverse of
  the flip of `Θ_ζ`.
* `Published2.Links.SmallQuasiRMatrix.projectionPair_thetaPos`: the image of `Θ₊` is the conjugate
  of that of `Θ` by `D_ζ`.
-/

noncomputable section

open TensorProduct QuantumGroup UqSl2

universe u

namespace Published2.Links.SmallQuasiRMatrix

variable {k : Type u} [Field k]

section Truncated

variable {q : kˣ} {ℓ : ℕ} [IsSmallRoot q ℓ]

/-- The coefficients of the official quasi-R-matrix. -/
def coefficient (q : kˣ) (n : ℕ) : k :=
  ((q : k)⁻¹ - q) ^ n / ((q : k) ^ (n * (n - 1) / 2) * QuantumGroup.qFactorial q n)

/-- The two series of coefficients are inverse to each other up to degree `ℓ`. -/
theorem coeff_mul {N : ℕ} (hN : N < ℓ) :
    PowerSeries.coeff N (PowerSeries.mk (coefficient q) * PowerSeries.mk (rCoeff q)) =
      if N = 0 then 1 else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ i ∈ Finset.range (N + 1), PowerSeries.coeff i (PowerSeries.mk (coefficient q)) *
      PowerSeries.coeff (N - i) (PowerSeries.mk (rCoeff q)) =
        (-1) ^ i * qm q ^ i.choose 2 * Gaussian.qBinom (qm q) N i * rCoeff q N := fun i hi => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, coefficient, SmallSlTwo.thetaCoeff_eq,
      mul_assoc _ (rCoeff q i), ← SmallDrinfeld.rCoeff_mul_qBinom hN
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  split_ifs with h
  · subst h
    simp [SmallR.rCoeff_zero]
  · rw [sum_neg_one_pow_mul_qBinom _ h, zero_mul]

/-- The element `Θ₋` of the truncated quantum group is given by the official formula. -/
theorem thetaNeg_eq : thetaNeg q ℓ = ∑ m ∈ Finset.range ℓ, coefficient q m •
    ((toTrunc q ℓ (gen .F) ^ m) ⊗ₜ[k] (toTrunc q ℓ (gen .E) ^ m)) := by
  set x : TruncU q ℓ ⊗[k] TruncU q ℓ := toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .F) with hx
  have hxn : x ^ ℓ = 0 := by
    rw [hx, Algebra.TensorProduct.tmul_pow, TruncU.E_pow_ell, zero_tmul]
  have h1 : truncTheta q ℓ =
      ∑ n ∈ Finset.range ℓ, PowerSeries.coeff n (PowerSeries.mk (rCoeff q)) • x ^ n := by
    simp [truncTheta, hx, Algebra.TensorProduct.tmul_pow]
  have h2 : (∑ n ∈ Finset.range ℓ, PowerSeries.coeff n (PowerSeries.mk (coefficient q)) • x ^ n) *
      truncTheta q ℓ = 1 := by
    rw [h1, TruncU.sum_mul_sum_of_pow_eq_zero hxn, Finset.sum_congr rfl fun n hn => by
      rw [coeff_mul (Finset.mem_range.1 hn)]]
    simp [IsSmallRoot.pos q (ℓ := ℓ)]
  rw [thetaNeg, ← left_inv_eq_right_inv h2 TruncU.truncTheta_mul_inv.1]
  simp [hx, Algebra.TensorProduct.tmul_pow]

end Truncated

section Odd

variable (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] SmallSlTwo.isSmallRoot

/-- The projection of the truncated quantum group to the official small one. -/
def projection : TruncU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ :=
  (SmallSlTwo.ofQuotient ζ ℓ).comp (truncToSmall ζ ℓ)

/-- The projection on two factors. -/
def projectionPair : TruncU ζ ℓ ⊗[k] TruncU ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
  Algebra.TensorProduct.map (projection ζ ℓ) (projection ζ ℓ)

/-- The values of the projection on the generators. -/
theorem projection_gen (g : Gen) :
    projection ζ ℓ (toTrunc ζ ℓ (gen g)) = SmallSlTwo.quotientGen ζ ℓ g := by
  rw [projection, AlgHom.comp_apply, TruncU.truncToSmall_toTrunc, SmallSlTwo.ofQuotient_gen]

/-- **The quasi-R-matrix `Θ₋`.** Its image in the small quantum group is the official one. -/
theorem projectionPair_thetaNeg :
    projectionPair ζ ℓ (thetaNeg ζ ℓ) = SmallSl2.quasiRMatrix ζ ℓ := by
  rw [thetaNeg_eq, map_sum, SmallSl2.quasiRMatrix]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, projectionPair, Algebra.TensorProduct.map_tmul, map_pow, map_pow, projection_gen,
    projection_gen]
  rfl

/-- **The quasi-R-matrix `Θ`.** Its image in the small quantum group is the inverse of the flip of
the official one. -/
theorem projectionPair_truncTheta :
    projectionPair ζ ℓ (truncTheta ζ ℓ) =
      Ring.inverse (TensorProduct.comm k _ _ (SmallSl2.quasiRMatrix ζ ℓ)) := by
  have h : TensorProduct.comm k _ _ (SmallSl2.quasiRMatrix ζ ℓ) =
      projectionPair ζ ℓ (truncThetaInv ζ ℓ) := by
    rw [← projectionPair_thetaNeg, thetaNeg_eq_sum, truncThetaInv]
    simp only [projectionPair, map_sum, map_smul, Algebra.TensorProduct.map_tmul,
      TensorProduct.comm_tmul]
  rw [h]
  exact (Ring.inverse_unit ⟨_, _, by rw [← map_mul, TruncU.truncTheta_mul_inv.2, map_one],
    by rw [← map_mul, TruncU.truncTheta_mul_inv.1, map_one]⟩).symm

/-- The official diagonal part is the Cartan factor of the proofs. -/
theorem map_weightPair [NeZero ℓ] :
    Algebra.TensorProduct.map (SmallSlTwo.ofQuotient ζ ℓ) (SmallSlTwo.ofQuotient ζ ℓ)
      (weightPair ζ ℓ (-1)) = SmallSl2.diagonalPart ζ ℓ := by
  rw [← cartanRInv_eq_weightPair hζ.out hodd.out, cartanInv_eq_sum, SmallSl2.diagonalPart]
  simp only [map_smul, map_sum, Algebra.TensorProduct.map_tmul, map_pow, SmallSlTwo.ofQuotient_gen,
    SmallSlTwo.quotientGen, qp, Units.val_pow_eq_pow_val, ← pow_mul, mul_assoc]

/-- **The quasi-R-matrix `Θ₊`.** Its image in the small quantum group is the conjugate of that of
`Θ` by the official diagonal part. -/
theorem projectionPair_thetaPos (hℓ : 2 ≤ ℓ) :
    projectionPair ζ ℓ (thetaPos ζ ℓ hℓ) = Ring.inverse (SmallSl2.diagonalPart ζ ℓ) *
      projectionPair ζ ℓ (truncTheta ζ ℓ) * SmallSl2.diagonalPart ζ ℓ := by
  have : NeZero ℓ := ⟨by omega⟩
  set f := Algebra.TensorProduct.map (SmallSlTwo.ofQuotient ζ ℓ) (SmallSlTwo.ofQuotient ζ ℓ)
  have hf : ∀ z, projectionPair ζ ℓ z =
      f (Algebra.TensorProduct.map (truncToSmall ζ ℓ) (truncToSmall ζ ℓ) z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h1 : f (weightPair ζ ℓ 1) * SmallSl2.diagonalPart ζ ℓ = 1 := by
    rw [← map_weightPair, ← map_mul, weightPair_mul_weightPair hζ.out, add_neg_cancel,
      weightPair_zero hζ.out, map_one]
  have h2 : SmallSl2.diagonalPart ζ ℓ * f (weightPair ζ ℓ 1) = 1 := by
    rw [← map_weightPair, ← map_mul, weightPair_mul_weightPair hζ.out, neg_add_cancel,
      weightPair_zero hζ.out, map_one]
  have h3 := congrArg f (map_twist_mul_weightPair hℓ hζ.out hodd.out 1 (truncTheta ζ ℓ))
  rw [map_mul, map_mul, ← hf, ← hf] at h3
  rw [show Ring.inverse (SmallSl2.diagonalPart ζ ℓ) = f (weightPair ζ ℓ 1) from
    Ring.inverse_unit ⟨_, _, h2, h1⟩, ← h3, mul_assoc, h1, mul_one]
  rfl

end Odd

end Published2.Links.SmallQuasiRMatrix
