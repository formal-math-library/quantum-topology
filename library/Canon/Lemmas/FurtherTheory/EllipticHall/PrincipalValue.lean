/-
The principal specialisation of Macdonald functions for algebraically independent parameters.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.PrincipalValue
import Canon.Lemmas.FurtherTheory.EllipticHall.RepresentationExists
import Canon.SymmetricFunction.ModifiedMacdonald

/-!
# Macdonald's evaluation formula

The principal specialisation of a Macdonald function is a product over the boxes of its diagram,
for all algebraically independent parameters: over the algebraic closure these have square roots.

## Main results

* `FurtherTheory.integralFormFactor_ne_zero`: the factor of the integral form is not zero.
* `FurtherTheory.principalSpecialization_macdonald`: the evaluation formula.
-/

noncomputable section

namespace FurtherTheory

open EllipticHall SkeinStructure SymmetricFunction MvPolynomial

variable {K : Type*} [Field K] {q t : K}

/-- For algebraically independent parameters the factor of the integral form is not zero. -/
theorem integralFormFactor_ne_zero [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])
    (μ : YoungDiagram) : integralFormFactor q t μ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun b hb e => ?_
  have hb' : b.1 < μ.colLen b.2 :=
    YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
  have := (eq_zero_of_zpow_mul_zpow_eq_one hqt (a := (μ.rowLen b.1 - b.2 - 1 : ℕ))
    (b := (μ.colLen b.2 - b.1 : ℕ))
    (by rw [zpow_natCast, zpow_natCast]; exact (sub_eq_zero.1 e).symm)).2
  omega

/-- The principal specialisation over a larger field. -/
theorem map_principalSpecialization {L : Type*} [Field L] [Algebra K L] (t : K)
    (f : MvPolynomial ℕ K) :
    (principalSpecialization t (Polynomial.X : Polynomial K) f).map (algebraMap K L) =
      principalSpecialization (algebraMap K L t) (Polynomial.X : Polynomial L)
        (MvPolynomial.map (algebraMap K L) f) := by
  have h : (Polynomial.mapRingHom (algebraMap K L)).comp
      (principalSpecialization t (Polynomial.X : Polynomial K)).toRingHom =
      ((principalSpecialization (algebraMap K L t) (Polynomial.X : Polynomial L)).toRingHom).comp
        (MvPolynomial.map (algebraMap K L)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun m => ?_
    · simp
    · simp [principalSpecialization, Polynomial.map_prod, Polynomial.algebraMap_eq]
  exact RingHom.congr_fun h f

/-- **Macdonald's evaluation formula**: the principal specialisation of a Macdonald function is
`∏ (t^i - q^j a) / ∏ (1 - q^arm t^(leg + 1))` over the boxes `(i, j)`. -/
theorem principalSpecialization_macdonald [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])
    {μ : YoungDiagram} {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) :
    Polynomial.C (integralFormFactor q t μ) *
        principalSpecialization t (Polynomial.X : Polynomial K) P =
      ∏ b ∈ μ.cells, (Polynomial.C (t ^ b.1) - Polynomial.C (q ^ b.2) * Polynomial.X) := by
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := exists_sqrt hqt
  have hgen := Macdonald.independentParameters_of_ringHom f hfr hfv
  have hP' := isMacdonaldFunction_map (L := AlgebraicClosure K) hqt hP
  rw [← hr, ← hv] at hP'
  have hF : algebraMap K (AlgebraicClosure K) (integralFormFactor q t μ) = ∏ b ∈ μ.cells,
      (1 - ((r : AlgebraicClosure K) ^ 2) ^ (μ.rowLen b.1 - b.2 - 1) *
        ((v : AlgebraicClosure K) ^ 2) ^ (μ.colLen b.2 - b.1)) := by
    simp [integralFormFactor, hr, hv]
  refine Polynomial.map_injective (algebraMap K (AlgebraicClosure K)) (algebraMap K _).injective ?_
  rw [Polynomial.map_mul, map_principalSpecialization, ← hv,
    FixedPoint.principalSpecialization_macdonald hgen hP', Polynomial.map_C, ← hF, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ ((map_ne_zero _).2 (integralFormFactor_ne_zero hqt μ)), map_one,
    one_mul, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun b _ => by simp [hr, hv]

end FurtherTheory

end
