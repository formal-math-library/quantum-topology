/-
The coefficients of the R-matrix of quantum `sl₂` in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumSl2.ThetaConvolution
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.RCoefficient

/-!
# The coefficients of the R-matrix of quantum `sl₂`

The proofs write the quasi-R-matrix of quantum `sl₂` in divided powers, with the coefficients
`Canon.rankOneRCoeff`, Laurent polynomials in the parameter; the official `QuantumSl2.thetaCoeff`
are its coefficients in ordinary powers, over `ℚ⟦h⟧` at the parameter `exp (h / 2)`.  The two agree
there, and this determines `Canon.rankOneRCoeff` at every unit of every commutative ring.

## Main statements

* `Published2.Links.RankOneCoefficient.rankOneRCoeff_vUnit`: agreement at `exp (h / 2)`.
* `Published2.Links.RankOneCoefficient.thetaCoeff_smul_pow_mul_pow`: the terms of the
  quasi-R-matrix agree.
* `Published2.Links.RankOneCoefficient.existsUnique_rankOneRCoeff`: agreement at every parameter.
-/

noncomputable section

open LaurentPolynomial QuantumSl2
open scoped PowerSeries

namespace Published2.Links.RankOneCoefficient

/-- The coefficient as `q ^ (t (t - 1) / 2) (q - q⁻¹) ^ t [t]!`. -/
theorem rankOneRCoeff_eq {R : Type*} [CommRing R] (q : Rˣ) (t : ℕ) :
    Canon.rankOneRCoeff q t = ((q ^ t.choose 2 : Rˣ) : R) * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ t *
      balancedFactorial q t := by
  have h1 : t * (t + 1) / 2 = t.choose 2 + t := by
    have := Nat.choose_two_right (t + 1)
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ' t 1, Nat.choose_one_right] at this
    rw [mul_comm, ← this, add_comm]
  have h2 : (q : R) * (1 - (((q ^ 2)⁻¹ : Rˣ) : R)) = (q : R) - ((q⁻¹ : Rˣ) : R) := by
    rw [mul_sub, mul_one, ← Units.val_mul]
    congr 2
    group
  rw [Canon.rankOneRCoeff, _root_.QuantumGroup.otherQFactorial_eq, h1, pow_add,
    Units.val_pow_eq_pow_val, ← h2, mul_pow]
  simp only [mul_assoc]
  rfl

/-- **The coefficients of the R-matrix of quantum `sl₂` agree** at the parameter `exp (h / 2)`:
that of `E ^ (t) ⊗ F ^ (t)`, in divided powers, is that of the `t`-th powers times the square of
the quantum factorial of `t`. -/
theorem rankOneRCoeff_vUnit (t : ℕ) :
    Canon.rankOneRCoeff vUnit t = thetaCoeff t * balancedFactorial vUnit t ^ 2 := by
  rw [rankOneRCoeff_eq, thetaCoeff, ← vDiff_eq_sub]
  linear_combination (-((vUnit ^ t.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ t *
    balancedFactorial vUnit t) * balancedFactorial_mul_inv t

/-- The term of degree `t` of the quasi-R-matrix of `U_h(sl₂)`, placed in any two factors of a
completed tensor power, is the same with the official coefficient and ordinary powers and with the
coefficient of the proofs and divided powers. -/
theorem thetaCoeff_smul_pow_mul_pow {n : ℕ} (i j : Fin n) (t : ℕ) :
    thetaCoeff t • (gen i .F ^ t * gen j .E ^ t) =
      Canon.rankOneRCoeff vUnit t •
        (dividedF i t * ((balancedFactorial vUnit t)⁻¹ • gen j .E ^ t)) := by
  rw [dividedF, smul_mul_smul_comm, smul_smul, rankOneRCoeff_vUnit]
  congr 1
  linear_combination (-thetaCoeff t * (1 + balancedFactorial vUnit t *
    (balancedFactorial vUnit t)⁻¹)) * balancedFactorial_mul_inv t

/-- Ring homomorphisms take the coefficient at a unit to the coefficient at its image. -/
theorem map_rankOneRCoeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : Rˣ) (t : ℕ) :
    φ (Canon.rankOneRCoeff q t) = Canon.rankOneRCoeff (Units.map (φ : R →* S) q) t := by
  simp [Canon.rankOneRCoeff, Canon.map_qFactorial]

/-- The evaluation of Laurent polynomials at a unit takes the variable to it. -/
theorem units_map_eval₂_T {R : Type*} [CommRing R] (q : Rˣ) :
    Units.map (eval₂ (Int.castRingHom R) q : ℤ[T;T⁻¹] →* R) (isUnit_T 1).unit = q :=
  Units.ext (by simp [IsUnit.unit_spec])

/-- **Agreement at every parameter**: there is exactly one integral Laurent polynomial whose value
at `exp (h / 2)` is the official coefficient times the square of the quantum factorial, and the
coefficient of the proofs at a unit `q` of a commutative ring is its value at `q`. -/
theorem existsUnique_rankOneRCoeff.{u} (t : ℕ) :
    ∃! P : ℤ[T;T⁻¹],
      eval₂ (Int.castRingHom ℚ⟦X⟧) vUnit P = thetaCoeff t * balancedFactorial vUnit t ^ 2 ∧
        ∀ (R : Type u) [CommRing R] (q : Rˣ),
          Canon.rankOneRCoeff q t = eval₂ (Int.castRingHom R) q P := by
  have hv : PowerSeries.expUnitB (1 / 2) = vUnit := Units.ext rfl
  refine ⟨Canon.rankOneRCoeff (isUnit_T 1).unit t, ⟨?_, fun R _ q => ?_⟩, fun P hP => ?_⟩
  · rw [map_rankOneRCoeff, units_map_eval₂_T, rankOneRCoeff_vUnit]
  · rw [map_rankOneRCoeff, units_map_eval₂_T]
  · refine expExpansion_injective (c := 1 / 2) (by norm_num) ?_
    rw [expExpansion, hv, hP.1, map_rankOneRCoeff, units_map_eval₂_T, rankOneRCoeff_vUnit]

end Published2.Links.RankOneCoefficient

end
