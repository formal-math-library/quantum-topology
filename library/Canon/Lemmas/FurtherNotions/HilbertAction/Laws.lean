/-
Laws of the classes of the tangent spaces of the nested Hilbert schemes.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.Isomorphism

/-!
# The fibres of the nested Hilbert scheme

The points of the nested Hilbert scheme over a point `I` of the Hilbert scheme form the
projectivisation of the ideal `I`: its functions are those of the plane and the sections of its
tautological line bundle are the elements of `I`.  By localisation their characters are sums over
the diagrams with one box more.

## Main results

* `FurtherNotions.HilbertAction.sum_tangentClass_div`: the functions.
* `FurtherNotions.HilbertAction.sum_inv_weight_mul_tangentClass_div`: the sections of the line bundle.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open EllipticHall EllipticHall.HallAlgebra FurtherTheory MvPolynomial SkeinStructure
  SkeinStructure.Macdonald SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

variable (K) in
/-- The homomorphism of symmetric functions with the value `1` at every power sum. -/
def eulerHom : MvPolynomial ℕ K →ₐ[K] K :=
  (aeval fun _ => 1).comp (powerSumCoords K : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K)

/-- Its value at a power sum. -/
theorem eulerHom_powerSum {k : ℕ} (hk : 0 < k) : eulerHom K (powerSum K k) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (congrArg (aeval fun _ => (1 : K)) (powerSumCoords_powerSum k)).trans (aeval_X _ _)

/-- The Euler characteristic of the class of a fixed point is `1`. -/
theorem eulerHom_modifiedMacdonald (hqt : AlgebraicIndependent ℚ ![q, t]) {μ : YoungDiagram}
    {H : MvPolynomial ℕ K} (h : IsModifiedMacdonald q t μ H) : eulerHom K H = 1 := by
  obtain ⟨σ, hσ⟩ := exists_localisation K
  obtain ⟨hσ1, hσ2⟩ := hσ q t hqt
  have ht : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1 := fun k =>
    (sub_ne_zero.1 (one_sub_inv_pow_ne_zero hqt (k + 1) k.succ_pos)).symm
  have key : (Polynomial.aeval (0 : K)).comp (principalSpecialization t⁻¹ Polynomial.X) =
      (eulerHom K).comp (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹) :=
    algHom_ext_powerSum fun k hk => by
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e := congrArg (Polynomial.aeval (0 : K))
        (SymmetricFunction.principalSpecialization_powerSum ht (Polynomial.X : Polynomial K) k)
      rw [AlgHom.comp_apply, AlgHom.comp_apply, FurtherTheory.powerSumScaling_powerSum, map_smul,
        eulerHom_powerSum k.succ_pos, smul_eq_mul, mul_one]
      refine eq_inv_of_mul_eq_one_left ?_
      simpa using e
  obtain ⟨f, rfl⟩ := (powerSumScaling_bijective hqt).2 H
  refine (AlgHom.congr_fun key f).symm.trans ?_
  rw [AlgHom.comp_apply, ← hσ1]
  have e := hσ2 (Finsupp.single μ 1) (fun _ => powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f)
    (fun ν hν => by
      obtain rfl : ν = μ := by simpa using Finsupp.support_single_subset hν
      exact h)
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul] at e
  rw [e]
  simp [HilbertScheme.exteriorEulerSeries, map_prod]

/-- **The functions on the nested Hilbert scheme** over a fixed point are those on the plane. -/
theorem sum_tangentClass_div (hqt : AlgebraicIndependent ℚ ![q, t]) (ν : YoungDiagram) :
    ∑ μ ∈ ν.upperCovers, tangentClass q t ν / nestedTangentClass q t ν μ =
      ((1 - q⁻¹) * (1 - t⁻¹))⁻¹ := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  have hH : ∀ μ, IsModifiedMacdonald q t μ (B μ) := fun μ => (hB μ _).2 rfl
  have e := congrArg (eulerHom K) (pieri_modified hqt hH ν)
  simp only [map_mul, map_sum, map_smul, eulerHom_powerSum one_pos, eulerHom_modifiedMacdonald hqt
    (hH _), smul_eq_mul, mul_one] at e
  refine Eq.trans ?_ ((congrArg (((1 - q⁻¹) * (1 - t⁻¹))⁻¹ * ·) e).symm.trans (mul_one _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pieriRatio_eq, tangentClass_eq, nestedTangentClass, ← div_eq_inv_mul, div_div, mul_comm]

/-- The complete functions have the value `1` as well. -/
theorem aeval_completeOfPowerSum (k : ℕ) : aeval (fun _ => (1 : K))
    (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ K)) k) = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [completeOfPowerSum]
    | succ k =>
      have h := congrArg (aeval fun _ => (1 : K))
        (succ_mul_completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ K)) k)
      rw [map_mul, map_sum, Finset.sum_congr rfl fun i hi => by
        rw [map_mul, aeval_X, ih (k - i) (by omega), one_mul], Finset.sum_const, Finset.card_range,
        map_add, map_natCast, map_one, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
      exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero k) (h.trans (mul_one _).symm)

/-- The symmetric operator followed by the values `1` is a homomorphism. -/
theorem aeval_symmetricOperator (q t : K) (g : MvPolynomial ℕ K) :
    aeval (fun _ => (1 : K)) (symmetricOperator q t g) =
      aeval (fun m => 1 - (1 - q⁻¹ ^ (m + 1)) * (1 - t⁻¹ ^ (m + 1))) g := by
  have h : ∀ p : Polynomial (MvPolynomial ℕ K), aeval (fun _ => (1 : K)) (Polynomial.lsum
      (fun k => LinearMap.mulLeft K
        (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ K)) k)) p) =
      Polynomial.eval₂ (aeval fun _ => (1 : K) : MvPolynomial ℕ K →ₐ[K] K).toRingHom 1 p := by
    intro p
    rw [Polynomial.lsum_apply, Polynomial.sum_def, map_sum, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.mulLeft_apply, map_mul, aeval_completeOfPowerSum, one_mul, one_pow, mul_one]
    rfl
  refine (h _).trans ?_
  refine RingHom.congr_fun (f := (Polynomial.eval₂RingHom
    (aeval fun _ => (1 : K) : MvPolynomial ℕ K →ₐ[K] K).toRingHom 1).comp
      (symmetricTranslation q t).toRingHom) (g := (aeval fun m =>
        1 - (1 - q⁻¹ ^ (m + 1)) * (1 - t⁻¹ ^ (m + 1)) : MvPolynomial ℕ K →ₐ[K] K).toRingHom)
    (MvPolynomial.ringHom_ext (fun a => ?_) fun m => ?_) g
  · simp [symmetricTranslation]
  · simp [symmetricTranslation]

/-- **The sections of the tautological line bundle** on the nested Hilbert scheme over the fixed
point of `ν` are the elements of its ideal. -/
theorem sum_inv_weight_mul_tangentClass_div (hqt : AlgebraicIndependent ℚ ![q, t])
    (ν : YoungDiagram) :
    ∑ μ ∈ ν.upperCovers, (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹) *
        (tangentClass q t ν / nestedTangentClass q t ν μ) =
      ((1 - q⁻¹) * (1 - t⁻¹))⁻¹ - ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹ := by
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  have hH : ∀ μ, IsModifiedMacdonald q t μ (B μ) := fun μ => (hB μ _).2 rfl
  have h1 : ∀ μ, aeval (fun _ => (1 : K)) (powerSumCoords K (B μ)) = 1 := fun μ =>
    eulerHom_modifiedMacdonald hqt (hH μ)
  have hM := mul_ne_zero (one_sub_inv_ne_zero hqt).1 (one_sub_inv_ne_zero hqt).2
  set M := (1 - q⁻¹) * (1 - t⁻¹) with hMdef
  have hD : ∀ μ, aeval (fun _ => (1 : K)) (symmetricOperator q t (powerSumCoords K (B μ))) =
      1 - M * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1)⁻¹ := fun μ => by
    rw [symmetricOperator_modifiedMacdonald hqt (hH μ), map_smul, h1, smul_eq_mul, mul_one]
    simp only [mul_inv, inv_pow, hMdef]
  have e0 := congrArg (eulerHom K) (pieri_modified hqt hH ν)
  simp only [map_mul, map_sum, map_smul, eulerHom_powerSum one_pos, eulerHom_modifiedMacdonald hqt
    (hH _), smul_eq_mul, mul_one] at e0
  have e1 := congrArg
    (fun f => aeval (fun _ => (1 : K)) (symmetricOperator q t (powerSumCoords K f)))
    (pieri_modified hqt hH ν)
  simp only [map_mul (powerSumCoords K), powerSumCoords_powerSum 0, aeval_symmetricOperator,
    map_mul, map_sum, map_smul, aeval_X] at e1
  simp only [← aeval_symmetricOperator, hD] at e1
  have hs : ∀ μ ∈ ν.upperCovers, ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1)⁻¹ =
      ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹ + ∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹ := by
    intro μ hμ
    have hc := YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 hμ)
    obtain ⟨b, hb⟩ := exists_sdiff_eq hc
    have := sum_sub_sum_eq hc.le fun b : ℕ × ℕ => (q ^ b.2 * t ^ b.1)⁻¹
    rw [hb, Finset.sum_singleton] at this
    rw [hb, Finset.prod_singleton, ← this, add_sub_cancel]
  have hr : ∀ μ, tangentClass q t ν / nestedTangentClass q t ν μ = M⁻¹ * pieriRatio q t⁻¹ ν μ :=
    fun μ => by
      rw [pieriRatio_eq, tangentClass_eq, nestedTangentClass, ← div_eq_inv_mul, div_div, mul_comm]
  have e3 : ∑ μ ∈ ν.upperCovers, pieriRatio q t⁻¹ ν μ •
      (1 - M * ∑ b ∈ μ.cells, (q ^ b.2 * t ^ b.1)⁻¹) = ∑ μ ∈ ν.upperCovers, pieriRatio q t⁻¹ ν μ •
      (1 - M * (∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹ +
        ∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹)) :=
    Finset.sum_congr rfl fun μ hμ => by rw [hs μ hμ]
  rw [e3] at e1
  simp only [hr]
  generalize ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹ = S at *
  have e2 : ∑ μ ∈ ν.upperCovers, pieriRatio q t⁻¹ ν μ •
      (1 - M * (S + ∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹)) =
      (1 - M * S) * ∑ μ ∈ ν.upperCovers, pieriRatio q t⁻¹ ν μ - M * M *
        ∑ μ ∈ ν.upperCovers, (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹) *
          (M⁻¹ * pieriRatio q t⁻¹ ν μ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_eq_mul]
    field_simp
    ring
  rw [e2, ← e0] at e1
  simp only [zero_add, pow_one, ← hMdef] at e1
  refine mul_left_cancel₀ (mul_ne_zero hM hM) ?_
  rw [mul_sub, mul_assoc M M M⁻¹, mul_inv_cancel₀ hM]
  linear_combination e1

end FurtherNotions.HilbertAction

end
