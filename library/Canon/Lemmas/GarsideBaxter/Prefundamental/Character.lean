import Canon.Lemmas.GarsideBaxter.Prefundamental.Duality
import Canon.Lemmas.GarsideBaxter.Prefundamental.Limit
import Canon.Lemmas.GarsideBaxter.Prefundamental.NormalizedKR
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryInversion
import Canon.Lemmas.GarsideBaxter.Prefundamental.TensorBound
import Canon.Lemmas.GarsideBaxter.QChar.TensorSpectrum

/-!
# The characters of positive prefundamental modules

The ℓ-weights of `L⁺_{i,a}` are `Ψ_{i,a}` times constants. Its weight spaces are those of
`L⁻_{i,a}` at the inverse parameter, which are the limits of those of the Kirillov–Reshetikhin
modules at the inverse parameter, hence at `q`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_eq_mul_constantLWeight`
* `GarsideBaxter.Prefundamental.exists_forall_finrank_eq_plus`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsHighestLWeight IsSimpleOfLWeight
  prefundamentalLWeight constantLWeight weightCharacter)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- A point of the family is bounded by the tensor product of two prefundamental modules. -/
theorem qCharacter_le_prefundamental {i : I} {ρ σ : ℂˣ} {M Lm Lp : ModuleCat.{0} (borel C q)}
    (hM : IsSimpleOfLWeight C q M (familyLWeight i (ρ : ℂ) σ))
    (hm : IsSimpleOfLWeight C q Lm (prefundamentalLWeight i ρ (-1))) (hmO : IsCategoryO C q Lm)
    (hp : IsSimpleOfLWeight C q Lp (prefundamentalLWeight i σ 1)) (hpO : IsCategoryO C q Lp)
    (Θ : I → PowerSeries ℂ) :
    Borel.qCharacter C q M Θ ≤
      lCharacterMul (Borel.qCharacter C q Lm) (Borel.qCharacter C q Lp) Θ := by
  obtain ⟨T, hT⟩ := exists_tensorProduct hC hind hq ![Lm, Lp]
  exact qCharacter_le_of_isTensorProduct hC hind hq hT hm hp
    (by rwa [mul_comm, ← familyLWeight_eq_mul]) hmO hpO
    (QChar.qCharacter_of_isTensorProduct hC hind hq hmO hpO hT) Θ

/-- The weight spaces of the points of the family are bounded in each depth. -/
theorem exists_finrank_weightSpace_family_le (i : I) (n : I → ℕ) :
    ∃ N : ℕ, ∀ (ρ σ : ℂˣ) (M : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q M (familyLWeight i (ρ : ℂ) σ) →
        finrank ℂ (QuantumAffine.Borel.weightSpace C q M
          (rootWeight C q (-fun j => (n j : ℤ)))) ≤ N := by
  obtain ⟨Lm, hm, -⟩ := exists_prefundamental hC hind hq i 1 (-1)
  obtain ⟨Lp, hp, -⟩ := exists_prefundamental hC hind hq i 1 1
  refine ⟨∑ m ∈ Finset.Iic n,
    finrank ℂ (QuantumAffine.Borel.weightSpace C q Lm
        (rootWeight C q (-fun j => (m j : ℤ)))) *
      finrank ℂ (QuantumAffine.Borel.weightSpace C q Lp
        (rootWeight C q (-fun j => ((n j - m j : ℕ) : ℤ)))), fun ρ σ M hM => ?_⟩
  obtain ⟨L₁, h₁, hO₁⟩ := exists_prefundamental hC hind hq i ρ (-1)
  obtain ⟨L₂, h₂, hO₂⟩ := exists_prefundamental hC hind hq i σ 1
  obtain ⟨T, hT⟩ := exists_tensorProduct hC hind hq ![L₁, L₂]
  have h := finrank_weightSpace_le_sum hC hind hq hT h₁ h₂
    (by rwa [mul_comm, ← familyLWeight_eq_mul]) hO₁ hO₂ (ω₁ := 1) (ω₂ := 1)
    (fun j => by rw [constantCoeff_prefundamentalLWeight]; rfl)
    (fun j => by rw [constantCoeff_prefundamentalLWeight]; rfl) n
  have h1 : ∀ (V : ModuleCat.{0} (borel C q)) (ω : I → ℂˣ),
      finrank ℂ (QuantumAffine.Borel.weightSpace C q V (1 * ω)) =
        finrank ℂ (QuantumAffine.Borel.weightSpace C q V ω) := fun V ω => by rw [one_mul]
  rw [mul_assoc, h1, h1] at h
  refine h.trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [h1, h1]
  rw [finrank_weightSpace_eq_of_prefundamental hC hind hq hm h₁,
    finrank_weightSpace_eq_of_prefundamental hC hind hq hp h₂]

/-- **The ℓ-weights of `L⁺_{i,a}` are `Ψ_{i,a}` times constants.** -/
theorem exists_eq_mul_constantLWeight {i : I} {a : ℂˣ} {L : ModuleCat.{0} (borel C q)}
    (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1)) (hLO : IsCategoryO C q L)
    {Θ : I → PowerSeries ℂ} (hΘ : lWeightSpace C q L Θ ≠ ⊥) :
    ∃ ω : I → ℂˣ, Θ = prefundamentalLWeight i a 1 * constantLWeight ω := by
  obtain ⟨M, hMs, hMO, hF, -⟩ := exists_normalizedKR hC hind hq i
  exact exists_constantLWeight_of_plus hC hind hq i M hMs hMO
    (fun n => (exists_finrank_weightSpace_family_le hC hind hq i n).imp fun _ hN k B =>
      hN _ _ _ (hMs k B)) hF hL hLO hΘ

/-- The weights of the normalised modules of a node and a length do not depend on the point of
the string. -/
theorem finrank_weightSpace_eq_of_isKirillovReshetikhin {i : I} {k : ℕ} {b b' : ℂˣ}
    {W W' : TypeOneModule C q} (hW : IsKirillovReshetikhin C q W i k b)
    (hW' : IsKirillovReshetikhin C q W' i k b') (y : I → ℤ) :
    finrank ℂ (QuantumAffine.weightSpace C q W (Pi.single i (k : ℤ) + y)) =
      finrank ℂ (QuantumAffine.weightSpace C q W' (Pi.single i (k : ℤ) + y)) := by
  obtain ⟨M, -, -, -, hMW⟩ := exists_normalizedKR hC hind hq i
  exact (hMW k 1 b W hW y).symm.trans (hMW k 1 b' W' hW' y)

/-- **The weight spaces of `L⁻_{i,a}` are the limits of those of the Kirillov–Reshetikhin
modules.** -/
theorem exists_forall_finrank_eq_kirillovReshetikhin {i : I} {a : ℂˣ}
    {L : ModuleCat.{0} (borel C q)}
    (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a (-1))) (hLO : IsCategoryO C q L)
    {y : I → ℤ} {n : I → ℕ}
    (hy : weightCharacter C q y = rootWeight C q (-fun j => (n j : ℤ))) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (b : ℂˣ) (W : TypeOneModule C q), IsKirillovReshetikhin C q W i k b →
      finrank ℂ (QuantumAffine.weightSpace C q W (Pi.single i (k : ℤ) + y)) =
        finrank ℂ (QuantumAffine.Borel.weightSpace C q L (weightCharacter C q y)) := by
  obtain ⟨M, hMs, hMO, hF, hMW⟩ := exists_normalizedKR hC hind hq i
  choose Lp hp hpO using fun k : ℕ =>
    exists_prefundamental hC hind hq i (a / qPow C q i ^ (2 * k)) 1
  obtain ⟨K, hK⟩ := exists_forall_finrank_eq_minus hC hind hq i M hMs hMO
    (fun n => (exists_finrank_weightSpace_family_le hC hind hq i n).imp fun _ hN k B =>
      hN _ _ _ (hMs k B)) hF hL hLO Lp
    hp hpO
    (fun k Θ => qCharacter_le_prefundamental hC hind hq (hMs k a) hL hLO (hp k) (hpO k) Θ) n
  exact ⟨K, fun k hk b W hW => by rw [← hMW k a b W hW y, hy, hK k hk]⟩

/-- **The character of `L⁺_{i,a}` is the limit of those of the Kirillov–Reshetikhin modules.** -/
theorem exists_forall_finrank_eq_plus {i : I} {a : ℂˣ} {L : ModuleCat.{0} (borel C q)}
    (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1)) (y : I → ℤ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (b : ℂˣ) (W : TypeOneModule C q), IsKirillovReshetikhin C q W i k b →
      finrank ℂ (QuantumAffine.weightSpace C q W (Pi.single i (k : ℤ) + y)) =
        finrank ℂ (QuantumAffine.Borel.weightSpace C q L (weightCharacter C q y)) := by
  by_cases hy : ∃ n : I → ℕ, weightCharacter C q y = rootWeight C q (-fun j => (n j : ℤ))
  swap
  · -- outside the root lattice below the top there are no weights
    obtain ⟨M, hMs, -, -, hMW⟩ := exists_normalizedKR hC hind hq i
    refine ⟨0, fun k _ b W hW => ?_⟩
    have h0 : QuantumAffine.Borel.weightSpace C q L (weightCharacter C q y) = ⊥ := by
      by_contra h
      exact hy (exists_eq_rootWeight hC hind hq hL.2
        (fun j => constantCoeff_prefundamentalLWeight i j a 1) h)
    have h1 : QuantumAffine.Borel.weightSpace C q (M k 1) (weightCharacter C q y) = ⊥ := by
      by_contra h
      exact hy (exists_eq_rootWeight hC hind hq (hMs k 1).2
        (fun j => constantCoeff_familyLWeight i j _ _) h)
    rw [← hMW k 1 b W hW y, h0, h1, finrank_bot, finrank_bot]
  obtain ⟨n, hn⟩ := hy
  set q' := q⁻¹ with hq'def
  have hq' : ¬ IsOfFinOrder q' := by rwa [hq'def, isOfFinOrder_inv_iff]
  have hqq : q * q' = 1 := mul_inv_cancel q
  have hinv : weightCharacter C q' y = (weightCharacter C q y)⁻¹ := funext fun j => by
    rw [Pi.inv_apply, weightCharacter, weightCharacter, Borel.qPow_eq_inv C hqq, inv_zpow]
  have hn' : weightCharacter C q' y = rootWeight C q' (-fun j => (n j : ℤ)) := by
    rw [hinv, hn, rootWeight_eq_inv hqq]
  obtain ⟨L', hL', hLO'⟩ := exists_prefundamental hC hind hq' i a (-1)
  obtain ⟨N, hN, hdim, -⟩ := exists_prefundamental_pos hC hind hq hqq i a L' hL'
  obtain ⟨K, hK⟩ :=
    exists_forall_finrank_eq_kirillovReshetikhin hC hind hq' hL' hLO' hn'
  refine ⟨K, fun k hk b W hW => ?_⟩
  have hpow : ∀ m : ℕ, m ≠ 0 → q' ^ m ≠ 1 := fun m hm he =>
    hm (injective_pow_iff_not_isOfFinOrder.mpr hq' (he.trans (pow_zero q').symm))
  obtain ⟨W', hW'⟩ := exists_typeOneModule_isKirillovReshetikhin (C := C) hC hpow i k b
  obtain ⟨V, hV, hVdim⟩ := exists_isKirillovReshetikhin_inv hqq hW'
  rw [finrank_weightSpace_eq_of_isKirillovReshetikhin hC hind hq hW hV, hVdim, hK k hk b W' hW',
    hinv, ← hdim, finrank_weightSpace_eq_of_prefundamental hC hind hq hL hN]

end GarsideBaxter.Prefundamental
