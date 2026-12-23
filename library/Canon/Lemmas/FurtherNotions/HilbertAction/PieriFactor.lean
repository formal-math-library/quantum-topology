/-
The coefficients of the Pieri rule as products over arms and legs.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.Plethysm
import Canon.Lemmas.FurtherTheory.EllipticHall.PrincipalValue
import Canon.Lemmas.FurtherNotions.HilbertAction.ArmsAndLegs
import Canon.Lemmas.FurtherNotions.HilbertAction.Pieri
import Canon.Lemmas.SymmetricFunction.PrincipalSpecialization

/-!
# The Pieri coefficients

## Main definitions

* `FurtherNotions.HilbertAction.pieriRatio`: the coefficient as a product over the boxes.

## Main results

* `FurtherNotions.HilbertAction.pow_mul_spectralWeight`: the coefficients of the Macdonald operator.
* `FurtherNotions.HilbertAction.pieri_macdonald`: the Pieri rule for the integral forms.
* `FurtherNotions.HilbertAction.pieri_modified`: the Pieri rule for the modified Macdonald functions.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open DAHA.TypeA Finset SkeinStructure SkeinStructure.Deformation SymmetricFunction

variable {K : Type*} [Field K]

/-- A factor of the Macdonald operator for an earlier row. -/
private theorem factor_of_lt {A B T : K} (hA : A ≠ 0) (hT : T ≠ 0) (l k : ℕ) :
    T * ((T⁻¹ * (A * T ^ (l + k + 1)) - A * B * T ^ l) / (A * T ^ (l + k + 1) - A * B * T ^ l)) =
      (1 - B * T⁻¹ ^ k) / (1 - B * T⁻¹ ^ (k + 1)) := by
  have h1 : ∀ k, T ^ (l + k) * T⁻¹ ^ k = T ^ l := fun k => by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, mul_one]
  rw [← mul_div_assoc, ← mul_div_mul_left (1 - B * T⁻¹ ^ k) _
    (mul_ne_zero hA (pow_ne_zero (l + k + 1) hT))]
  congr 1
  · linear_combination A * B * T * h1 k + A * T ^ (l + k + 1) * mul_inv_cancel₀ hT
  · linear_combination A * B * h1 (k + 1)

/-- A factor of the Macdonald operator for a later row. -/
private theorem factor_of_gt {A B C T : K} (hA : A ≠ 0) (hB : B ≠ 0) (hBC : B * C = 1) (hT : T ≠ 0)
    (j k : ℕ) :
    T * ((T⁻¹ * (A * B * T ^ j) - A * T ^ (j + k + 1)) / (A * B * T ^ j - A * T ^ (j + k + 1))) =
      (1 - C * T ^ (k + 1 + 1)) / (1 - C * T ^ (k + 1)) := by
  rw [← mul_div_assoc, ← mul_div_mul_left (1 - C * T ^ (k + 1 + 1)) _
    (mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero j hT))]
  congr 1
  · linear_combination A * T ^ (j + k + 2) * hBC + A * B * T ^ j * mul_inv_cancel₀ hT
  · linear_combination A * T ^ (j + k + 1) * hBC

/-- The coefficient of the Macdonald operator at a spectral point as a product over the rows. -/
theorem pow_mul_spectralWeight (q v : Kˣ) {n : ℕ} (ν : YoungDiagram) (j : Fin (n + 1)) :
    ((v : K) ^ 2) ^ n * spectralWeight q v n ν j =
      (∏ l ∈ range j, (1 - (q : K)⁻¹ ^ (ν.rowLen l - ν.rowLen j) *
          ((v : K) ^ 2)⁻¹ ^ ((j : ℕ) - l - 1)) /
        (1 - (q : K)⁻¹ ^ (ν.rowLen l - ν.rowLen j) * ((v : K) ^ 2)⁻¹ ^ ((j : ℕ) - l))) *
      ∏ l ∈ Ico ((j : ℕ) + 1) (n + 1), (1 - (q : K) ^ (ν.rowLen j - ν.rowLen l) *
          ((v : K) ^ 2) ^ (l + 1 - j)) /
        (1 - (q : K) ^ (ν.rowLen j - ν.rowLen l) * ((v : K) ^ 2) ^ (l - j)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hT : (v : K) ^ 2 ≠ 0 := pow_ne_zero 2 v.ne_zero
  have hx : ∀ j : ℕ, spectralPoint q v ν.rowLen j =
      (q : K)⁻¹ ^ ν.rowLen j * ((v : K) ^ 2) ^ j := fun j => by
    rw [spectralPoint, Units.val_inv_eq_inv_val]
  set T := (v : K) ^ 2
  have hcard : T ^ n = (∏ _l ∈ range j, T) * ∏ _l ∈ Ico ((j : ℕ) + 1) (n + 1), T := by
    rw [prod_const, prod_const, card_range, Nat.card_Ico, ← pow_add]
    congr 1
    have := j.2
    omega
  rw [spectralWeight, prod_erase_fin (fun l => (T⁻¹ * spectralPoint q v ν.rowLen j -
    spectralPoint q v ν.rowLen l) / (spectralPoint q v ν.rowLen j - spectralPoint q v ν.rowLen l)),
    hcard, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun l hl => ?_
    have hl := mem_range.1 hl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hl
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ν.rowLen_anti l j hl.le)
    rw [hx, hx, hd, Nat.add_sub_cancel_left, hk, show l + k + 1 - l - 1 = k by omega,
      show l + k + 1 - l = k + 1 by omega, pow_add (q : K)⁻¹]
    exact factor_of_lt (pow_ne_zero _ (inv_ne_zero hq)) hT l k
  · refine prod_congr rfl fun l hl => ?_
    have hl := (mem_Ico.1 hl).1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hl)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (ν.rowLen_anti j l (Nat.le_of_succ_le hl))
    rw [hx, hx, hd, Nat.add_sub_cancel_left, hk, show (j : ℕ) + k + 1 + 1 - j = k + 1 + 1 by omega,
      show (j : ℕ) + k + 1 - j = k + 1 by omega, pow_add (q : K)⁻¹]
    exact factor_of_gt (pow_ne_zero _ (inv_ne_zero hq)) (pow_ne_zero _ (inv_ne_zero hq))
      (by rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]) hT j k

/-- The coefficient of the Pieri rule: the product over the boxes of `ν` of the factors with the
arms and legs in `ν` over those with one arm and one leg in `μ`. -/
def pieriRatio (q T : K) (ν μ : YoungDiagram) : K :=
  ∏ b ∈ ν.cells, ((1 - q ^ (ν.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) *
      (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (ν.colLen b.2 - b.1 - 1))) /
    ((1 - q ^ (μ.rowLen b.1 - b.2 - 1) * T ^ (ν.colLen b.2 - b.1)) *
      (1 - q⁻¹ ^ (ν.rowLen b.1 - b.2) * T⁻¹ ^ (μ.colLen b.2 - b.1 - 1)))

/-- The value of a symmetric function at the point of the empty partition. -/
theorem spectralValue_bot_eq (q v : Kˣ) (ht : ∀ k : ℕ, ((v : K) ^ 2) ^ (k + 1) ≠ 1) (n : ℕ)
    (f : MvPolynomial ℕ K) :
    spectralValue q v n ⊥ f =
      principalSpecialization ((v : K) ^ 2) (((v : K) ^ 2) ^ (n + 1)) f := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun m => ?_) f
  rw [principalSpecialization_pow_X ht, spectralValue, AlgHom.comp_apply, projection,
    MvPolynomial.aeval_X]
  refine (JacobiTrudi.map_completeHom
    (rowEval (n := n) q v (⊥ : YoungDiagram).rowLen : Laurent K n →+* K) _ _).trans
      (congrArg (fun x => JacobiTrudi.completeHom x (m + 1)) (funext fun j => ?_))
  rw [RingHom.coe_coe, rowEval_mon_eps, DAHA.TypeA.rowLen_bot, pow_zero, one_mul]

variable [CharZero K]

/-- The value of the integral form at the point of the empty partition. -/
theorem integralFormFactor_mul_spectralValue {r v : Kˣ}
    (hqt : AlgebraicIndependent ℚ ![(r : K) ^ 2, (v : K) ^ 2]) {μ : YoungDiagram}
    {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P) (n : ℕ) :
    integralFormFactor ((r : K) ^ 2) ((v : K) ^ 2) μ * spectralValue (r ^ 2) v n ⊥ P =
      ∏ b ∈ μ.cells, (((v : K) ^ 2) ^ b.1 - ((r : K) ^ 2) ^ b.2 * ((v : K) ^ 2) ^ (n + 1)) := by
  have ht : ∀ k : ℕ, ((v : K) ^ 2) ^ (k + 1) ≠ 1 := fun k e => by
    have := (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := 0) (b := (k + 1 : ℕ))
      (by rw [zpow_zero, one_mul, zpow_natCast, e])).2
    omega
  have h := congrArg (Polynomial.aeval (((v : K) ^ 2) ^ (n + 1)))
    (FurtherTheory.principalSpecialization_macdonald hqt hP)
  rw [map_mul, Polynomial.aeval_C, ← principalSpecialization_eq_aeval,
    ← spectralValue_bot_eq (r ^ 2) v ht, map_prod] at h
  simpa using h

/-- The Pieri rule over a field with square roots of the parameters. -/
theorem pieri_of_sqrt {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v)
    (hqt : AlgebraicIndependent ℚ ![(r : K) ^ 2, (v : K) ^ 2])
    {P : YoungDiagram → MvPolynomial ℕ K}
    (hP : ∀ μ, IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ (P μ)) (ν : YoungDiagram) :
    (1 - (v : K) ^ 2) • (powerSum K 1 * ((((v : K) ^ 2)⁻¹ ^ (∑ b ∈ ν.cells, b.1) *
        integralFormFactor ((r : K) ^ 2) ((v : K) ^ 2) ν) • P ν)) =
      ∑ μ ∈ ν.upperCovers, pieriRatio ((r : K) ^ 2) ((v : K) ^ 2) ν μ •
        (((v : K) ^ 2)⁻¹ ^ (∑ b ∈ μ.cells, b.1) *
          integralFormFactor ((r : K) ^ 2) ((v : K) ^ 2) μ) • P μ := by
  obtain ⟨B, hB⟩ := FurtherTheory.exists_macdonaldBasis hqt
  obtain rfl : P = B := funext fun μ => (hB μ _).1 (hP μ)
  obtain ⟨n, hn, h0, hc⟩ := exists_pieri hgen B hP ν
  set q := (r : K) ^ 2
  set T := (v : K) ^ 2
  have hT : T ≠ 0 := hqt.ne_zero 1
  have h' : ∀ a k : ℕ, a ≠ 0 ∨ k ≠ 0 → q ^ a * T ^ k ≠ 1 := fun a k hak e => by
    have := FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt (a := a) (b := k)
      (by rw [zpow_natCast, zpow_natCast, e])
    omega
  set a : YoungDiagram → K := fun μ => T⁻¹ ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q T μ
  -- the values of the integral forms
  have hE : ∀ μ, a μ * spectralValue (r ^ 2) v n ⊥ (B μ) =
      ∏ b ∈ μ.cells, (1 - q ^ b.2 * (T⁻¹ ^ b.1 * T ^ (n + 1))) := fun μ => by
    rw [mul_assoc, integralFormFactor_mul_spectralValue hqt (hP μ), ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [mul_sub, ← mul_pow, inv_mul_cancel₀ hT, one_pow, mul_left_comm]
  have key : ∀ μ ∈ ν.upperCovers, (1 - T) * a ν * B.repr (powerSum K 1 * B ν) μ =
      pieriRatio q T ν μ * a μ := fun μ hμ => by
    have hcov := YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 hμ)
    obtain ⟨i, hi, hins, hcol, hrow, hcol'⟩ := exists_row_of_covBy hcov
    have hμn : μ.colLen 0 ≤ n + 1 := (DAHA.TypeA.colLen_le_card μ).trans (by
      rw [YoungDiagram.card_of_mem_upperCovers hμ]
      omega)
    have hνn : ν.colLen 0 ≤ n + 1 := (DAHA.TypeA.colLen_le_card ν).trans (by omega)
    have hin : i ≤ n := by
      have := ν.colLen_anti 0 (ν.rowLen i) (Nat.zero_le _)
      have := DAHA.TypeA.colLen_le_card ν
      omega
    refine mul_right_cancel₀ (spectralValue_bot_ne_zero hgen (hP μ) hμn) ?_
    have h1 := hc μ ⟨i, by omega⟩ hrow
    have h2 := prod_cells_div_mul h' hin hνn hcol hrow hcol'
    have h3 := pow_mul_spectralWeight (r ^ 2) v ν (⟨i, by omega⟩ : Fin (n + 1))
    have h4 : T⁻¹ ^ i * T ^ (n + 1) = T ^ (n + 1 - i) := by
      rw [inv_pow, pow_sub₀ _ hT (by omega), mul_comm]
    have h5 := hE μ
    rw [hins, prod_insert hi, h4, ← hE ν] at h5
    rw [Units.val_pow_eq_pow_val] at h3
    rw [← h3] at h2
    change pieriRatio q T ν μ * _ = _ at h2
    rw [mul_assoc _ (a μ), h5]
    linear_combination (1 - T) * a ν * h1 - a ν * spectralValue (r ^ 2) v n ⊥ (B ν) * h2
  have h1 : powerSum K 1 * B ν =
      ∑ μ ∈ ν.upperCovers, B.repr (powerSum K 1 * B ν) μ • B μ := by
    conv_lhs =>
      rw [← B.linearCombination_repr (powerSum K 1 * B ν), Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun μ hμ => ?_) _ fun _ _ => zero_smul _ _
    by_contra hn
    exact Finsupp.mem_support_iff.1 hμ (h0 μ fun h =>
      hn (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 h)))
  rw [mul_smul_comm, h1, smul_smul, smul_sum]
  exact sum_congr rfl fun μ hμ => by rw [smul_smul, key μ hμ, mul_smul]

/-- **The Pieri rule for the integral forms**, for all algebraically independent parameters. -/
theorem pieri_macdonald {q T : K} (hqt : AlgebraicIndependent ℚ ![q, T])
    {P : YoungDiagram → MvPolynomial ℕ K} (hP : ∀ μ, IsMacdonaldFunction q T μ (P μ))
    (ν : YoungDiagram) :
    (1 - T) • (powerSum K 1 * ((T⁻¹ ^ (∑ b ∈ ν.cells, b.1) * integralFormFactor q T ν) • P ν)) =
      ∑ μ ∈ ν.upperCovers, pieriRatio q T ν μ •
        (T⁻¹ ^ (∑ b ∈ μ.cells, b.1) * integralFormFactor q T μ) • P μ := by
  obtain ⟨f, r, v, hfr, hfv, hr, hv⟩ := FurtherTheory.exists_sqrt hqt
  have h := pieri_of_sqrt (Macdonald.independentParameters_of_ringHom f hfr hfv)
    (by rw [hr, hv]; exact FurtherTheory.algebraicIndependent_algebraMap hqt)
    (P := fun μ => MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (P μ))
    (fun μ => by rw [hr, hv]; exact FurtherTheory.isMacdonaldFunction_map hqt (hP μ)) ν
  refine MvPolynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective ?_
  rw [hr, hv] at h
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_sum, MvPolynomial.map_C, map_powerSum_ringHom]
  simpa [MvPolynomial.smul_eq_C_mul, pieriRatio, integralFormFactor] using h

/-- **The Pieri rule for the modified Macdonald functions**. -/
theorem pieri_modified {q t : K} (hqt : AlgebraicIndependent ℚ ![q, t])
    {H : YoungDiagram → MvPolynomial ℕ K} (hH : ∀ μ, IsModifiedMacdonald q t μ (H μ))
    (ν : YoungDiagram) :
    powerSum K 1 * H ν = ∑ μ ∈ ν.upperCovers, pieriRatio q t⁻¹ ν μ • H μ := by
  choose P hP hHP using hH
  have h := congrArg (powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹)
    (pieri_macdonald (FurtherTheory.algebraicIndependent_inv_right hqt) hP ν)
  have ht := FurtherTheory.one_sub_inv_pow_ne_zero hqt 1 one_pos
  rw [pow_one] at ht
  have hp : powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (powerSum K 1) =
      (1 - t⁻¹)⁻¹ • powerSum K 1 := by
    rw [FurtherTheory.powerSumScaling_powerSum _ 0, zero_add, pow_one]
  rw [map_smul, map_mul, hp, smul_mul_assoc, smul_smul, mul_inv_cancel₀ ht, one_smul, map_smul,
    inv_inv, ← hHP, map_sum] at h
  rw [h]
  exact sum_congr rfl fun μ _ => by rw [map_smul, map_smul, ← hHP]

end FurtherNotions.HilbertAction

end
