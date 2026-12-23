import Canon.Lemmas.GarsideBaxter.Prefundamental.Counting
import Canon.Lemmas.GarsideBaxter.Prefundamental.NormalizedKR

/-!
# The prefundamental modules as limits along the family

Fix a node `i` and let `r = q_i`. With the right end `B` fixed the normalised Kirillov–Reshetikhin
ℓ-weights are the family `(1 - B r^{-2k} z) / (1 - B z)`, which passes through `Ψ_{i,B}⁻¹`; with
`a` fixed they are `(1 - a z) / (1 - a r^{2k} z)`, which passes through `Ψ_{i,a}`. The modules
`M k B` below stand for the normalised Kirillov–Reshetikhin modules, with the properties used.

## Main statements

* `GarsideBaxter.Prefundamental.exists_constantLWeight_of_plus`: the ℓ-weights of `L⁺` are
  `Ψ_{i,a}` times constants.
* `GarsideBaxter.Prefundamental.exists_forall_finrank_eq_minus`: the weight spaces of `L⁻` are
  those of the normalised modules of large length.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsHighestLWeight IsSimpleOfLWeight
  prefundamentalLWeight constantLWeight)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The weights of a module whose highest ℓ-weight has constant terms `1` are `ᾱ^{-n}`. -/
theorem exists_eq_rootWeight {V : ModuleCat.{0} (borel C q)} {Ψ : I → PowerSeries ℂ}
    (hΨ : IsHighestLWeight C q V Ψ) (h1 : ∀ j, PowerSeries.constantCoeff (Ψ j) = 1)
    {ν : I → ℂˣ} (hν : QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥) :
    ∃ n : I → ℕ, ν = rootWeight C q (-fun j => (n j : ℤ)) := by
  obtain ⟨x, -, hx⟩ := (Submodule.ne_bot_iff _).1 hν
  have := nontrivial_of_ne x 0 hx
  obtain ⟨ω, v, -, -, hω, hv, -, -, htop⟩ := exists_highestVector hC hind hq hΨ
  obtain rfl : ω = 1 := funext fun j => Units.ext (by rw [hω j, h1]; rfl)
  obtain ⟨n, hn⟩ := below_of_weightSpace_ne_bot hv htop hν
  exact ⟨n, by rw [rootWeight_neg, eq_inv_iff_mul_eq_one]; exact hn.symm⟩

variable (i : I)
  (M : ℕ → ℂˣ → ModuleCat.{0} (borel C q))
  (hMs : ∀ k B, IsSimpleOfLWeight C q (M k B)
    (familyLWeight i (B : ℂ) (B / qPow C q i ^ (2 * k) : ℂˣ)))
  (hMO : ∀ k B, IsCategoryO C q (M k B))
  (hbound : ∀ n : I → ℕ, ∃ N, ∀ k B, finrank ℂ (QuantumAffine.Borel.weightSpace C q (M k B)
    (rootWeight C q (-fun j => (n j : ℤ)))) ≤ N)
  (hF : ∀ n : I → ℕ, ∃ F : Finset (I × ℂˣ →₀ ℕ), ∀ k B Θ,
    QuantumAffine.Borel.weightSpace C q (M k B) (rootWeight C q (-fun j => (n j : ℤ))) ⊓
        QChar.phiSpace C q (M k B) Θ ≠ ⊥ →
      ∃ β ∈ F, ∀ j, Θ j = familyLWeight i (B : ℂ) (B / qPow C q i ^ (2 * k) : ℂˣ) j *
        PowerSeries.rescale ((B : ℂ) * qPow C q i) (Baxter.monomialLWeight C q (-aProduct C q β) j))

omit hMs hMO hbound hF in
/-- An ℓ-weight with nonzero space seen in its weight space. -/
theorem exists_weightSpace_inf_phiSpace_ne_bot {V : ModuleCat.{0} (borel C q)}
    (hV : IsCategoryO C q V) {Θ : I → PowerSeries ℂ} (hΘ : lWeightSpace C q V Θ ≠ ⊥) :
    ∃ ν : I → ℂˣ, (∀ j, PowerSeries.constantCoeff (Θ j) = (ν j : ℂ)) ∧
      QuantumAffine.Borel.weightSpace C q V ν ≠ ⊥ ∧
      QuantumAffine.Borel.weightSpace C q V ν ⊓ QChar.phiSpace C q V Θ ≠ ⊥ := by
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    phi_mem_borel hC hind hq j m
  obtain ⟨ν, hν, hle⟩ := QChar.exists_weight_of_lWeightSpace_ne_bot hφ hV hΘ
  refine ⟨ν, hν, fun h => hΘ (eq_bot_iff.2 (h ▸ hle)), ?_⟩
  rwa [← QChar.lWeightSpace_eq_phiSpace hφ hV, inf_eq_right.2 hle]

include hMs hMO hbound hF

/-- **The ℓ-weights of a positive prefundamental module are its highest one times constants.** -/
theorem exists_constantLWeight_of_plus {a : ℂˣ} {L : ModuleCat.{0} (borel C q)}
    (hL : IsSimpleOfLWeight C q L (prefundamentalLWeight i a 1)) (hLO : IsCategoryO C q L)
    {Θ : I → PowerSeries ℂ} (hΘ : lWeightSpace C q L Θ ≠ ⊥) :
    ∃ ω : I → ℂˣ, Θ = prefundamentalLWeight i a 1 * constantLWeight ω := by
  obtain ⟨ν, hν, hν0, hΘν⟩ := exists_weightSpace_inf_phiSpace_ne_bot hC hind hq hLO hΘ
  obtain ⟨n, rfl⟩ := exists_eq_rootWeight hC hind hq hL.2
    (fun j => constantCoeff_prefundamentalLWeight i j a 1) hν0
  obtain ⟨N, hN⟩ := hbound n
  obtain ⟨F, hF'⟩ := hF n
  set r := qPow C q i with hr
  have hinj : Function.Injective fun k : ℕ => ((r ^ (2 * k) : ℂˣ) : ℂ) := fun k l h => by
    have := injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_qPow hq i) (Units.ext h)
    omega
  obtain ⟨β, -, hβ⟩ := exists_offset_of_specialisation hC hind hq (i := i)
    (ρ := Polynomial.C (a : ℂ) * Polynomial.X) (σ := Polynomial.C (a : ℂ)) (r : ℂ) (s₀ := 0)
    (L := L) (by simpa [familyLWeight_zero_left] using hL) n
    (N := N) (Set.infinite_range_of_injective hinj) F
    (by
      rintro _ ⟨k, rfl⟩
      have hMk := hMs k (a * r ^ (2 * k))
      have hρ : (Polynomial.C (a : ℂ) * Polynomial.X).eval (((r ^ (2 * k) : ℂˣ)) : ℂ) =
          ((a * r ^ (2 * k) : ℂˣ) : ℂ) := by simp
      refine ⟨M k (a * r ^ (2 * k)), ?_, (hMO _ _).2.1 _, hN _ _, fun Θ hΘ => ?_⟩
      swap
      · obtain ⟨β, hβ, h⟩ := hF' _ _ Θ hΘ
        refine ⟨β, hβ, fun j => ?_⟩
        dsimp only
        rw [hρ, Polynomial.eval_C, h j, mul_div_cancel_right]
      dsimp only
      rw [hρ, Polynomial.eval_C]
      simpa only [← hr, mul_div_cancel_right] using hMk) hΘν
  refine ⟨fun j => rootWeight C q (-fun j => (n j : ℤ)) j, funext fun j => ?_⟩
  have h := hβ j
  have hc := hν j
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul,
    PowerSeries.rescale_zero_apply, familyLWeight_zero_left] at h
  rw [h, map_mul, constantCoeff_prefundamentalLWeight, one_mul, PowerSeries.constantCoeff_C] at hc
  rw [h, hc, Pi.mul_apply, constantLWeight]

/-- **The weight spaces of a negative prefundamental module are the limits along the family.**
The modules `Lp k` are the positive prefundamental modules of the other ends of the strings and
`hle` is the bound by the tensor product. -/
theorem exists_forall_finrank_eq_minus {B : ℂˣ} {Lm : ModuleCat.{0} (borel C q)}
    (hm : IsSimpleOfLWeight C q Lm (prefundamentalLWeight i B (-1))) (hmO : IsCategoryO C q Lm)
    (Lp : ℕ → ModuleCat.{0} (borel C q))
    (hp : ∀ k, IsSimpleOfLWeight C q (Lp k)
      (prefundamentalLWeight i (B / qPow C q i ^ (2 * k)) 1))
    (hpO : ∀ k, IsCategoryO C q (Lp k))
    (hle : ∀ k Θ, Borel.qCharacter C q (M k B) Θ ≤
      lCharacterMul (Borel.qCharacter C q Lm) (Borel.qCharacter C q (Lp k)) Θ)
    (n : I → ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, finrank ℂ (QuantumAffine.Borel.weightSpace C q (M k B)
        (rootWeight C q (-fun j => (n j : ℤ)))) =
      finrank ℂ (QuantumAffine.Borel.weightSpace C q Lm
        (rootWeight C q (-fun j => (n j : ℤ)))) := by
  set r := qPow C q i with hr
  have hinj : Function.Injective fun k : ℕ => (((r ^ (2 * k))⁻¹ : ℂˣ) : ℂ) := fun k l h => by
    have := injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_qPow hq i)
      (inv_injective (Units.ext h))
    omega
  -- the points of the family
  have hpt : ∀ k, (Polynomial.C (B : ℂ) * Polynomial.X).eval (((r ^ (2 * k))⁻¹ : ℂˣ) : ℂ) =
      ((B / r ^ (2 * k) : ℂˣ) : ℂ) := fun k => by
    simp [div_eq_mul_inv]
  have hMk : ∀ k, IsSimpleOfLWeight C q (M k B) (familyLWeight i
      ((Polynomial.C (B : ℂ)).eval (((r ^ (2 * k))⁻¹ : ℂˣ) : ℂ))
      ((Polynomial.C (B : ℂ) * Polynomial.X).eval (((r ^ (2 * k))⁻¹ : ℂˣ) : ℂ))) := fun k => by
    rw [hpt, Polynomial.eval_C]
    exact hMs k B
  have hL0 : IsSimpleOfLWeight C q Lm (familyLWeight i ((Polynomial.C (B : ℂ)).eval 0)
      ((Polynomial.C (B : ℂ) * Polynomial.X).eval 0)) := by
    simpa [familyLWeight_zero_right] using hm
  -- purity
  have hmΘ : ∀ Θ, lWeightSpace C q Lm Θ ≠ ⊥ → ∃ β, ∀ j, Θ j = prefundamentalLWeight i B (-1) j *
      PowerSeries.rescale ((B : ℂ) * r) (Baxter.monomialLWeight C q (-aProduct C q β) j) := by
    intro Θ hΘ
    obtain ⟨ν, -, hν0, hΘν⟩ := exists_weightSpace_inf_phiSpace_ne_bot hC hind hq hmO hΘ
    obtain ⟨m, rfl⟩ := exists_eq_rootWeight hC hind hq hm.2
      (fun j => constantCoeff_prefundamentalLWeight i j B (-1)) hν0
    obtain ⟨N, hN⟩ := hbound m
    obtain ⟨F, hF'⟩ := hF m
    obtain ⟨β, -, hβ⟩ := exists_offset_of_specialisation hC hind hq (r : ℂ) hL0 m (N := N)
      (Set.infinite_range_of_injective hinj) F
      (by
        rintro _ ⟨k, rfl⟩
        refine ⟨M k B, hMk k, (hMO k B).2.1 _, hN k B, fun Θ hΘ => ?_⟩
        obtain ⟨β, hβ, h⟩ := hF' k B Θ hΘ
        exact ⟨β, hβ, fun j => by simp only [hpt, Polynomial.eval_C]; exact h j⟩) hΘν
    exact ⟨β, fun j => by simpa [familyLWeight_zero_right] using hβ j⟩
  have hc : (B : ℂ) * r ≠ 0 := mul_ne_zero B.ne_zero r.ne_zero
  -- at most those of `Lm`
  have hupper : ∀ k, finrank ℂ (QuantumAffine.Borel.weightSpace C q (M k B)
        (rootWeight C q (-fun j => (n j : ℤ)))) ≤
      finrank ℂ (QuantumAffine.Borel.weightSpace C q Lm
        (rootWeight C q (-fun j => (n j : ℤ)))) := by
    intro k
    refine finrank_weightSpace_le_of_qCharacter_le hC hind hq (i := i) (a := B / r ^ (2 * k))
      (B := B) hc (hMO k B) hmO (qCharacter_top_le_one hC hind hq (hpO k) (hp k)) (hle k)
      (fun Θ hΘ => ?_) hmΘ
      (fun Θ hΘ => exists_constantLWeight_of_plus hC hind hq i M hMs hMO hbound hF (hp k) (hpO k)
        hΘ) _
    obtain ⟨ν, -, hν0, hΘν⟩ := exists_weightSpace_inf_phiSpace_ne_bot hC hind hq (hMO k B) hΘ
    obtain ⟨m, rfl⟩ := exists_eq_rootWeight hC hind hq (hMs k B).2
      (fun j => constantCoeff_familyLWeight i j _ _) hν0
    obtain ⟨F, hF'⟩ := hF m
    obtain ⟨β, -, h⟩ := hF' k B Θ hΘν
    exact ⟨β, fun j => by rw [h j, familyLWeight_eq_mul, Pi.mul_apply]⟩
  -- at least those of `Lm` at all but finitely many points
  have := hmO.2.1 (rootWeight C q (-fun j => (n j : ℤ)))
  obtain ⟨T, hT⟩ := exists_finset_finrank_le_of_specialisation hC hind hq hL0 n
  obtain ⟨K, hK⟩ := ((T.finite_toSet).preimage hinj.injOn).bddAbove
  refine ⟨K + 1, fun k hk => le_antisymm (hupper k) (hT _ (fun h => ?_) (M k B) (hMk k)
    ((hMO k B).2.1 _))⟩
  exact absurd (hK h) (by omega)

end GarsideBaxter.Prefundamental
