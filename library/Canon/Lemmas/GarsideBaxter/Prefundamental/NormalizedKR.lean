import Canon.Lemmas.GarsideBaxter.Borel.Existence
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Prefundamental.KRModules
import Canon.Lemmas.GarsideBaxter.Prefundamental.Translation
import Canon.Lemmas.GarsideBaxter.Prefundamental.WeightTwist
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem

/-!
# Normalised Kirillov–Reshetikhin modules

The module `L((1 - B q_i^{-2k} z) / (1 - B z))` at the node `i` is the restriction of
`W^{(i)}_{k,a}`, `a = B q_i^{1-2k}`, twisted by `[-k ω_i]`.  So its dimensions are those of the
Kirillov–Reshetikhin module, and in each depth its ℓ-weights are its highest one times finitely
many series that do not depend on `k`, rescaled by `B q_i`.  For every `k` and `B` the module
exists and lies in category `O`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_twist_kirillovReshetikhin`
* `GarsideBaxter.Prefundamental.finrank_weightSpace_normalizedKR`
* `GarsideBaxter.Prefundamental.exists_finset_lWeight_normalizedKR`
* `GarsideBaxter.Prefundamental.exists_normalizedKR`: the family of these modules.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne
open GarsideBaxter.Borel (eNought rootWeight)
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The weight `-kω_i` times the series of the string of length `k` ending at `B` is the family at
`(B, B q_i^{-2k})`. -/
theorem constantLWeight_mul_monomialLWeight_stringExponent (i : I) (k : ℕ) (B : ℂˣ) :
    QuantumAffine.Borel.constantLWeight
          (QuantumAffine.Borel.weightCharacter C q (-Pi.single i (k : ℤ))) *
        Baxter.monomialLWeight C q
          (stringExponent (qPow C q i) i k (B * qPow C q i * (qPow C q i ^ (2 * k))⁻¹)) =
      familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ) := by
  have h0 : QuantumAffine.Borel.constantLWeight
      (QuantumAffine.Borel.weightCharacter C q (0 : I → ℤ)) = 1 := by
    funext j
    simp [QuantumAffine.Borel.constantLWeight, QuantumAffine.Borel.weightCharacter]
  rw [monomialLWeight_stringExponent, familyLWeight_eq_mul, ← mul_assoc, ← mul_assoc,
    ← constantLWeight_weightCharacter_add, neg_add_cancel, h0, one_mul]
  congr 2 <;> simp [mul_assoc, mul_comm, mul_left_comm]

variable [Fintype I]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The normalised module is the restriction twisted by `[-k ω_i]`.** -/
theorem exists_twist_kirillovReshetikhin {i : I} {k : ℕ} {B : ℂˣ} {V : TypeOneModule C q}
    (hV : IsKirillovReshetikhin C q V i k (B * qPow C q i * (qPow C q i ^ (2 * k))⁻¹))
    {M : ModuleCat.{0} (borel C q)}
    (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M
      (familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ))) :
    ∃ ψ : QuantumAffine.Borel.restrict C q V ≃ₗ[ℂ] M,
      (∀ (s : ℤˣ) j v, QuantumAffine.Borel.k C q s j • ψ v =
        ((QuantumAffine.Borel.weightCharacter C q (-Pi.single i (k : ℤ)) j ^ (s : ℤ) : ℂˣ) : ℂ) •
          ψ (QuantumAffine.Borel.k C q s j • v)) ∧
      (∀ j v, QuantumAffine.Borel.e C q j • ψ v = ψ (QuantumAffine.Borel.e C q j • v)) ∧
      ∀ p v, eNought C q p • ψ v = ψ (eNought C q p • v) := by
  obtain ⟨N, ψ, hk, he, h0⟩ := exists_weightTwist hC hind hq
    (QuantumAffine.Borel.restrict C q V)
    (QuantumAffine.Borel.weightCharacter C q (-Pi.single i (k : ℤ)))
  have hN := isSimpleOfLWeight_twist hk he h0 hC hind hq
    (isSimpleOfLWeight_kirillovReshetikhin hC hind hq hV)
  rw [constantLWeight_mul_monomialLWeight_stringExponent] at hN
  obtain ⟨f⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq hN hM
  refine ⟨ψ ≪≫ₗ f.restrictScalars ℂ, fun s j v => ?_, fun j v => ?_, fun p v => ?_⟩ <;>
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, ← map_smul f]
  · rw [hk]
    exact f.toLinearMap.map_smul_of_tower _ _
  · rw [he]
  · rw [h0]

variable {i : I} {k : ℕ} {B : ℂˣ} {V : TypeOneModule C q}
  (hV : IsKirillovReshetikhin C q V i k (B * qPow C q i * (qPow C q i ^ (2 * k))⁻¹))
  {M : ModuleCat.{0} (borel C q)}
  (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M
    (familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ)))
include hV hM

/-- The normalised module lies in category `O`. -/
theorem isCategoryO_normalizedKR : QuantumAffine.Borel.IsCategoryO C q M := by
  obtain ⟨ψ, hk, -⟩ := exists_twist_kirillovReshetikhin hC hind hq hV hM
  exact isCategoryO_twist hk (Baxter.isCategoryO_restrict V)

/-- **The weight spaces of the normalised module are those of `W^{(i)}_{k,a}`.** -/
theorem finrank_weightSpace_normalizedKR (y : I → ℤ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q M (QuantumAffine.Borel.weightCharacter C q y)) =
      finrank ℂ (QuantumAffine.weightSpace C q V (Pi.single i (k : ℤ) + y)) := by
  obtain ⟨ψ, hk, -⟩ := exists_twist_kirillovReshetikhin hC hind hq hV hM
  rw [← finrank_weightSpace_restrict, ← finrank_weightSpace_twist hk]
  rw [← weightCharacter_add_eq_mul, neg_add_cancel_left]

omit hV hM in
/-- **The ℓ-weights of the normalised modules at a given depth**: finitely many families of series
such that for every length `k` and every right end `B` the weight space is spanned by vectors of
the highest ℓ-weight times one of the families, rescaled by `B q_i`. -/
theorem exists_finset_lWeight_normalizedKR (i : I) (n : I → ℕ) :
    ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ (k : ℕ) (B : ℂˣ) (V : TypeOneModule C q)
      (M : ModuleCat.{0} (borel C q)),
      IsKirillovReshetikhin C q V i k (B * qPow C q i * (qPow C q i ^ (2 * k))⁻¹) →
      QuantumAffine.Borel.IsSimpleOfLWeight C q M
          (familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ)) →
        QuantumAffine.Borel.weightSpace C q M (rootWeight C q (-fun l => (n l : ℤ))) ≤
          ⨆ β ∈ F, Borel.lWeightSpace C q M fun j =>
            familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ) j *
              PowerSeries.rescale ((B * qPow C q i : ℂˣ) : ℂ)
                (Baxter.monomialLWeight C q (-aProduct C q β) j) := by
  obtain ⟨F, hF⟩ := exists_finset_lWeight_kirillovReshetikhin hC hind hq i n
  refine ⟨F, fun k B V M hV hM => ?_⟩
  obtain ⟨ψ, hk, he, h0⟩ := exists_twist_kirillovReshetikhin hC hind hq hV hM
  set r := qPow C q i
  have hwt : rootWeight C q (-fun l => (n l : ℤ)) =
      QuantumAffine.Borel.weightCharacter C q (-Pi.single i (k : ℤ)) *
        QuantumAffine.Borel.weightCharacter C q
          (Pi.single i (k : ℤ) - C.toWeight fun l => (n l : ℤ)) := by
    rw [← weightCharacter_add_eq_mul, sub_eq_add_neg, neg_add_cancel_left, rootWeight,
      C.toWeight_neg]
  rw [hwt, weightSpace_twist hk]
  refine (Submodule.map_mono (hF k _ V hV)).trans ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun β => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hβ => le_iSup₂_of_le β hβ (le_of_eq ?_)
  rw [← lWeightSpace_twist hk he h0 hC hind hq, inv_mul_cancel_right]
  congr 1
  funext j
  rw [Pi.mul_apply, ← constantLWeight_mul_monomialLWeight_stringExponent (C := C) (q := q) i k B,
    Pi.mul_apply]
  simp only [r, mul_assoc]

omit hV hM in
/-- **The family of normalised Kirillov–Reshetikhin modules.** -/
theorem exists_normalizedKR (i : I) :
    ∃ M : ℕ → ℂˣ → ModuleCat.{0} (borel C q),
      (∀ k B, QuantumAffine.Borel.IsSimpleOfLWeight C q (M k B)
        (familyLWeight i (B : ℂ) (B / qPow C q i ^ (2 * k) : ℂˣ))) ∧
      (∀ k B, QuantumAffine.Borel.IsCategoryO C q (M k B)) ∧
      (∀ n : I → ℕ, ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ k B Θ,
        QuantumAffine.Borel.weightSpace C q (M k B) (rootWeight C q (-fun j => (n j : ℤ))) ⊓
            QChar.phiSpace C q (M k B) Θ ≠ ⊥ →
          ∃ β ∈ F, ∀ j, Θ j = familyLWeight i (B : ℂ) (B / qPow C q i ^ (2 * k) : ℂˣ) j *
            PowerSeries.rescale ((B : ℂ) * qPow C q i)
              (Baxter.monomialLWeight C q (-aProduct C q β) j)) ∧
      ∀ k B (b : ℂˣ) (W : TypeOneModule C q), IsKirillovReshetikhin C q W i k b → ∀ y : I → ℤ,
        finrank ℂ (QuantumAffine.Borel.weightSpace C q (M k B)
            (QuantumAffine.Borel.weightCharacter C q y)) =
          finrank ℂ (QuantumAffine.weightSpace C q W (Pi.single i (k : ℤ) + y)) := by
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    Borel.phi_mem_borel hC hind hq j m
  have hpow : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn he =>
    hn (injective_pow_iff_not_isOfFinOrder.mpr hq (he.trans (pow_zero q).symm))
  choose V hV using fun (k : ℕ) (B : ℂˣ) => exists_typeOneModule_isKirillovReshetikhin (C := C)
    hC hpow i k (B * qPow C q i * (qPow C q i ^ (2 * k))⁻¹)
  choose M hM using fun (k : ℕ) (B : ℂˣ) => Borel.exists_isSimpleOfLWeight (C := C) (q := q)
    (Borel.not_isOfFinOrder_qPow hq) hφ
    (familyLWeight i (B : ℂ) ((B * (qPow C q i ^ (2 * k))⁻¹ : ℂˣ) : ℂ)) fun j => by simp
  have hMO : ∀ k B, QuantumAffine.Borel.IsCategoryO C q (M k B) := fun k B =>
    isCategoryO_normalizedKR hC hind hq (hV k B) (hM k B)
  refine ⟨M, fun k B => by rw [div_eq_mul_inv]; exact hM k B, hMO, fun n => ?_,
    fun k B b W hW y => ?_⟩
  · obtain ⟨F, hF⟩ := exists_finset_lWeight_normalizedKR hC hind hq i n
    refine ⟨F, fun k B Θ hΘ => ?_⟩
    by_contra! hne
    refine hΘ (disjoint_iff.1 ?_)
    refine Disjoint.symm (Disjoint.mono_right ((hF k B (V k B) (M k B) (hV k B) (hM k B)).trans
      (iSup₂_le fun β hβ => ?_)) (QChar.iSupIndep_phiSpace hφ (V := M k B) Θ))
    refine (QChar.lWeightSpace_eq_phiSpace hφ (hMO k B) _).trans_le
      (le_iSup₂_of_le _ ?_ le_rfl)
    intro he
    obtain ⟨j, hj⟩ := hne β hβ
    exact hj (by rw [← he, div_eq_mul_inv, ← Units.val_mul])
  · set r := qPow C q i
    set B' := b * r ^ (2 * k) * r⁻¹ with hB'
    have hb : B' * r * (r ^ (2 * k))⁻¹ = b := by simp [hB']
    rw [← finrank_weightSpace_normalizedKR hC hind hq (B := B') (V := W)
      (by rw [hb]; exact hW) (hM k B') y]
    refine finrank_weightSpace_eq_of_rescale hC hind hq (B'⁻¹ * B)
      (fun j => (rescale_familyLWeight i j _ _ _).symm) (hM k B') ?_ _
    rw [← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left,
      show B' * (r ^ (2 * k))⁻¹ * (B'⁻¹ * B) = B * (r ^ (2 * k))⁻¹ by
        rw [mul_comm B', mul_assoc, mul_inv_cancel_left, mul_comm]]
    exact hM k B

end GarsideBaxter.Prefundamental
