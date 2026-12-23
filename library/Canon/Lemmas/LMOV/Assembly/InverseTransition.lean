/-
The BPS functions lie in the valuation rings at the primes when the free energy does.
-/
import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Canon.Lemmas.LMOV.Assembly.LogIntegral
import Canon.Lemmas.SymmetricFunction.Exponential

/-!
# Dividing the power sums by `q⁻ᵐ - qᵐ`

The BPS functions are the coordinates of the series got from that of `f` by `p_m ↦ p_m / (q⁻ᵐ -
qᵐ)`.  The images `h'_n` of the complete functions satisfy `q⁻ⁿ h'_n = ∑ h_i q^(n - i) h'_(n-i)`,
so this keeps the integrality over a ring with `q`, `q⁻¹` and all `(q⁻ᵐ - qᵐ)⁻¹`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset MvPolynomial Homfly SymmetricFunction

namespace LMOV.Assembly

variable {k : ℕ}

/-- The difference `q⁻ᵐ - qᵐ`. -/
def powerDiff (m : ℕ) : AQField :=
  (((AQField.q ^ m)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ m

/-- The factor of a monomial through the differences. -/
theorem partsFactor_eq_prod (n : Fin k × ℕ →₀ ℕ) :
    partsFactor n = n.prod fun p e => powerDiff (p.2 + 1) ^ e :=
  rfl

/-- The differences are not zero. -/
theorem powerDiff_ne_zero {m : ℕ} (hm : 0 < m) : powerDiff m ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have h := partsFactor_ne_zero (Finsupp.single ((0 : Fin 1), j) 1)
  rwa [partsFactor_eq_prod, Finsupp.prod_single_index (by simp), pow_one] at h

/-- The operation `p_m ↦ p_m / (q⁻ᵐ - qᵐ)`. -/
def divideDiff : MvPolynomial (Fin k × ℕ) AQField →ₐ[AQField] MvPolynomial (Fin k × ℕ) AQField :=
  aeval fun p => C (powerDiff (p.2 + 1))⁻¹ * X p

/-- The coefficients of the image are divided by the factors of the monomials. -/
theorem coeff_divideDiff (x : MvPolynomial (Fin k × ℕ) AQField) (n : Fin k × ℕ →₀ ℕ) :
    (divideDiff x).coeff n = x.coeff n / partsFactor n := by
  classical
  induction x using MvPolynomial.induction_on' with
  | monomial m c =>
    have h : divideDiff (monomial m c) = monomial m (c * (partsFactor m)⁻¹) := by
      have e : (partsFactor m)⁻¹ = ∏ p ∈ m.support, ((powerDiff (p.2 + 1))⁻¹) ^ m p := by
        rw [partsFactor_eq_prod, Finsupp.prod, ← prod_inv_distrib]
        exact prod_congr rfl fun p _ => (inv_pow _ _).symm
      rw [divideDiff, aeval_monomial, Finsupp.prod, monomial_eq, algebraMap_eq, Finsupp.prod, e,
        map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
      exact congrArg _ (prod_congr rfl fun p _ => by rw [mul_pow, map_pow])
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hmn
    · rw [hmn, div_eq_mul_inv]
    · rw [zero_div]
  | add x y hx hy => rw [map_add, MvPolynomial.coeff_add, hx, hy, MvPolynomial.coeff_add, add_div]

variable (O : Subring AQField)

/-- The images of the complete functions of a family are integral. -/
theorem divideDiff_complete_mem (hq : (AQField.q : AQField) ∈ O)
    (hdiff : ∀ m, 0 < m → (powerDiff m)⁻¹ ∈ O) (i : Fin k) (j : ℕ) :
    divideDiff (familyHom 1 i (complete ℤ (j : ℤ))) ∈ schurPolys O := by
  classical
  set p : ℕ → MvPolynomial (Fin k × ℕ) AQField := fun r => X (i, 1 * r - 1)
  set p' : ℕ → MvPolynomial (Fin k × ℕ) AQField := fun r => C (powerDiff r)⁻¹ * X (i, 1 * r - 1)
  have hh : ∀ j : ℕ, familyHom 1 i (complete ℤ (j : ℤ)) = completeOfPowerSum p j := fun j => by
    cases j with
    | zero => rw [complete_zero, map_one, completeOfPowerSum]
    | succ j =>
      rw [complete_succ, familyHom, RingHom.comp_apply, map_X]
      exact aeval_X _ j
  have hh' : ∀ j : ℕ, divideDiff (completeOfPowerSum p j) = completeOfPowerSum p' j := fun j => by
    refine (map_completeOfPowerSum (divideDiff (k := k)).toRingHom.toRatAlgHom p j).trans
      (completeOfPowerSum_congr (fun r hr => ?_) j)
    show divideDiff (p r) = p' r
    simp only [p, p', divideDiff, aeval_X, one_mul, Nat.sub_add_cancel hr]
  have key : ∀ j : ℕ, C (((AQField.q⁻¹ : AQFieldˣ) : AQField)) ^ j * completeOfPowerSum p' j =
      ∑ x ∈ antidiagonal j, completeOfPowerSum p x.1 *
        (C (AQField.q : AQField) ^ x.2 * completeOfPowerSum p' x.2) := fun j => by
    simp only [← completeOfPowerSum_scale, ← completeOfPowerSum_add]
    refine completeOfPowerSum_congr (fun r hr => ?_) j
    have h : (((AQField.q⁻¹ : AQFieldˣ) : AQField)) ^ r * (powerDiff r)⁻¹ =
        1 + (AQField.q : AQField) ^ r * (powerDiff r)⁻¹ := by
      have h0 := powerDiff_ne_zero hr
      field_simp
      simp only [powerDiff, inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      ring
    simp only [p, p', ← map_pow, ← mul_assoc, ← map_mul, h, map_add, map_one, add_mul, one_mul]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [complete_zero, map_one, map_one]; exact one_mem _
    have e := key j
    rw [← add_sum_erase _ _ (show (0, j) ∈ antidiagonal j by simp)] at e
    have e' : C (powerDiff j) * completeOfPowerSum p' j =
        ∑ x ∈ (antidiagonal j).erase (0, j), completeOfPowerSum p x.1 *
          (C (AQField.q : AQField) ^ x.2 * completeOfPowerSum p' x.2) := by
      have h1 : completeOfPowerSum p 0 = 1 := by rw [completeOfPowerSum]
      have h2 : powerDiff j =
          ((AQField.q⁻¹ : AQFieldˣ) : AQField) ^ j - (AQField.q : AQField) ^ j := by
        rw [powerDiff, ← inv_pow, Units.val_pow_eq_pow_val]
      rw [h2, map_sub, map_pow, map_pow, sub_mul, e, h1, one_mul, add_sub_cancel_left]
    have hC : ∀ c ∈ O, (C c : MvPolynomial (Fin k × ℕ) AQField) ∈ schurPolys O :=
      fun c hc => Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
    have hmem : C (powerDiff j) * completeOfPowerSum p' j ∈ schurPolys O := by
      rw [e']
      refine sum_mem fun x hx => mul_mem ?_ (mul_mem (pow_mem (hC _ hq) _) ?_)
      · rw [← hh]; exact familyHom_mem_schurPolys O i _
      · rw [← hh', ← hh]
        simp only [mem_erase, HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.ext_iff] at hx
        exact ih _ (by omega)
    have hinv := mul_mem (hC _ (hdiff j hj)) hmem
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (powerDiff_ne_zero hj), map_one, one_mul] at hinv
    rwa [hh, hh']

/-- The images of the functions of one family are integral. -/
theorem divideDiff_familyHom_mem (hq : (AQField.q : AQField) ∈ O)
    (hdiff : ∀ m, 0 < m → (powerDiff m)⁻¹ ∈ O) (i : Fin k) (x : MvPolynomial ℕ ℤ) :
    divideDiff (familyHom 1 i x) ∈ schurPolys O := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast C a, map_intCast, map_intCast]
    exact intCast_mem _ a
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | mul_X x j hx =>
    rw [map_mul, map_mul, ← complete_succ]
    exact mul_mem hx (divideDiff_complete_mem O hq hdiff i _)

/-- The operation keeps integrality. -/
theorem divideDiff_mem_schurPolys (hq : (AQField.q : AQField) ∈ O)
    (hdiff : ∀ m, 0 < m → (powerDiff m)⁻¹ ∈ O) {x : MvPolynomial (Fin k × ℕ) AQField}
    (hx : x ∈ schurPolys O) : divideDiff x ∈ schurPolys O := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨A, rfl⟩
    · rw [divideDiff, aeval_C, algebraMap_eq]
      exact Subring.subset_closure (Or.inl ⟨c, hc, rfl⟩)
    · show divideDiff (schurProduct 1 A) ∈ schurPolys O
      rw [schurProduct_eq_prod_familyHom, map_prod]
      exact prod_mem fun i _ => divideDiff_familyHom_mem O hq hdiff i _
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The BPS functions lie in a ring with the inverses of the differences that holds all `f_A`. -/
theorem bps_mem_of_forall_freeEnergy_mem (hq : (AQField.q : AQField) ∈ O)
    (hdiff : ∀ m, 0 < m → (powerDiff m)⁻¹ ∈ O) {f P : (Fin k → YoungDiagram) → AQField}
    (h : IsBPSFamily f P) (hf : ∀ A, f A ∈ O) {B : Fin k → YoungDiagram}
    (hB : B ≠ fun _ => ⊥) : P B ∈ O := by
  have hF : partitionFunction f ∈ integralSeries O := fun A =>
    (schurCoord_partitionFunction f A).symm ▸ hf A
  have hmem := schurCoord_mem_of_mem_schurPolys O
    (divideDiff_mem_schurPolys O hq hdiff (truncation_mem_schurPolys O hF fun i => (B i).card)) B
  convert hmem using 1
  rw [eq_sum_tupleExpansion_mul h hB, schurCoord]
  refine sum_congr rfl fun n hn => ?_
  rw [MvPolynomial.coeff_coe, coeff_divideDiff,
    coeff_truncation _ fun i => (congrFun (mem_monomialsOfSize.1 hn) i).le,
    MvPowerSeries.coeff_apply]

variable (l : ℕ) [hl : Fact l.Prime]

/-- The inverses of the differences lie in the ring at `l`. -/
theorem inv_powerDiff_mem {m : ℕ} (hm : 0 < m) : (powerDiff m)⁻¹ ∈ primeRing l := by
  have hq : (AQField.q : AQField) ∈ primeRing l := by
    simpa [AQField.q] using zpow_var_mem l 1 1
  have h : (powerDiff m)⁻¹ =
      -((AQField.q : AQField) ^ m * ((AQField.q : AQField) ^ (2 * m) - 1)⁻¹) := by
    have h0 : (AQField.q : AQField) ^ m ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    rw [powerDiff, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      show ((AQField.q : AQField) ^ m)⁻¹ - (AQField.q : AQField) ^ m =
        -(((AQField.q : AQField) ^ (2 * m) - 1) / (AQField.q : AQField) ^ m) by
        field_simp; ring, inv_neg, inv_div, div_eq_mul_inv]
  rw [h]
  exact neg_mem (mul_mem (pow_mem hq m) (inv_pow_sub_one_mem l (by omega)))

/-- **The BPS functions are integral at `l`** when the functions of the free energy are. -/
theorem bps_mem_primeRing {f P : (Fin k → YoungDiagram) → AQField} (h : IsBPSFamily f P)
    (hf : ∀ A, f A ∈ primeRing l) {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) :
    P B ∈ primeRing l :=
  bps_mem_of_forall_freeEnergy_mem _ (by simpa [AQField.q] using zpow_var_mem l 1 1)
    (fun _ => inv_powerDiff_mem l) h hf hB

end LMOV.Assembly
