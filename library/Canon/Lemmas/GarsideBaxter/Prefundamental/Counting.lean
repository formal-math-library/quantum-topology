import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Prefundamental.FamilyWeights

/-!
# Counting the ℓ-weights of a product of prefundamental modules

Let `L⁻` have ℓ-weights `Ψ_{i,B}⁻¹` times rescaled products of factors `A⁻¹`, and `L⁺` ℓ-weights
`Ψ_{i,a}` times constants, the top once. If the q-character of `M` is at most the product of
theirs and its ℓ-weights are `Ψ_{i,a} Ψ_{i,B}⁻¹` times such products, then only the top of `L⁺`
contributes, so every weight space of `M` is at most as big as that of `L⁻`.

## Main statements

* `GarsideBaxter.Prefundamental.finrank_weightSpace_le_of_qCharacter_le`
* `GarsideBaxter.Prefundamental.qCharacter_top_le_one`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight prefundamentalLWeight
  constantLWeight)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The highest ℓ-weight of a module of category `O` occurs at most once. -/
theorem qCharacter_top_le_one {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V)
    {Ψ : I → PowerSeries ℂ} (hΨ : IsSimpleOfLWeight C q V Ψ) :
    Borel.qCharacter C q V Ψ ≤ 1 := by
  have := nontrivial_of_isSimpleOfLWeight hΨ
  obtain ⟨ω, v, hv0, -, hω, hv, -, -, htop⟩ := exists_highestVector hC hind hq hΨ.2
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    phi_mem_borel hC hind hq j m
  have hle : lWeightSpace C q V Ψ ≤ QuantumAffine.Borel.weightSpace C q V ω :=
    (QChar.lWeightSpace_eq_phiSpace hφ hV Ψ).trans_le
      (QChar.phiSpace_le_weightSpace hφ hV.1 fun j => (hω j).symm)
  have := hV.2.1 ω
  have h1 : finrank ℂ (QuantumAffine.Borel.weightSpace C q V ω) = 1 := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (weightSpace_top_eq_span hC hq hv htop))]
    exact finrank_span_singleton hv0
  rw [Borel.qCharacter]
  exact_mod_cast (Submodule.finrank_mono hle).trans_eq h1

/-- **Counting.** Only the top of `L⁺` contributes to the ℓ-weights of `M`. -/
theorem finrank_weightSpace_le_of_qCharacter_le {i : I} {a B : ℂˣ} {c : ℂ} (hc : c ≠ 0)
    {M Lm Lp : ModuleCat.{0} (borel C q)} (hM : IsCategoryO C q M) (hLm : IsCategoryO C q Lm)
    (htop : Borel.qCharacter C q Lp (prefundamentalLWeight i a 1) ≤ 1)
    (hle : ∀ Θ, Borel.qCharacter C q M Θ ≤
      lCharacterMul (Borel.qCharacter C q Lm) (Borel.qCharacter C q Lp) Θ)
    (hMΘ : ∀ Θ, lWeightSpace C q M Θ ≠ ⊥ → ∃ β, ∀ j, Θ j =
      prefundamentalLWeight i a 1 j * prefundamentalLWeight i B (-1) j *
        PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j))
    (hmΘ : ∀ Θ, lWeightSpace C q Lm Θ ≠ ⊥ → ∃ β, ∀ j, Θ j = prefundamentalLWeight i B (-1) j *
        PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j))
    (hpΘ : ∀ Θ, lWeightSpace C q Lp Θ ≠ ⊥ → ∃ ω : I → ℂˣ,
      Θ = prefundamentalLWeight i a 1 * constantLWeight ω)
    (ν : I → ℂˣ) :
    finrank ℂ (QuantumAffine.Borel.weightSpace C q M ν) ≤
      finrank ℂ (QuantumAffine.Borel.weightSpace C q Lm ν) := by
  classical
  have hφ : ∀ (j : I) (m : ℕ), toLoop C q (phi C q 1 j m) ∈ borel C q := fun j m =>
    phi_mem_borel hC hind hq j m
  set U := prefundamentalLWeight i a (-1) with hU
  have hUa : prefundamentalLWeight i a 1 * U = 1 := Baxter.prefundamentalLWeight_mul_neg i a
  have hne : ∀ (V : ModuleCat.{0} (borel C q)) Θ, Borel.qCharacter C q V Θ ≠ 0 →
      lWeightSpace C q V Θ ≠ ⊥ := fun V Θ h h0 =>
    h (by rw [Borel.qCharacter, h0, finrank_bot, Nat.cast_zero])
  set P := (QChar.finite_setOf_lWeightSpace_ne_bot hφ hM ν).toFinset
  set P' := (QChar.finite_setOf_lWeightSpace_ne_bot hφ hLm ν).toFinset
  have hPmem : ∀ Θ ∈ P, lWeightSpace C q M Θ ≠ ⊥ ∧
      ∀ j, PowerSeries.constantCoeff (Θ j) = (ν j : ℂ) := fun Θ hΘ =>
    (QChar.finite_setOf_lWeightSpace_ne_bot hφ hM ν).mem_toFinset.1 hΘ
  -- the only term of the product
  have hterm : ∀ Θ ∈ P, Borel.qCharacter C q M Θ ≤ Borel.qCharacter C q Lm (Θ * U) := by
    intro Θ hΘ
    obtain ⟨β, hβ⟩ := hMΘ Θ (hPmem Θ hΘ).1
    have hsplit : Θ * U * prefundamentalLWeight i a 1 = Θ := by
      rw [mul_assoc, mul_comm U, hUa, mul_one]
    refine (hle Θ).trans ?_
    rw [lCharacterMul, finsum_eq_single _ (Θ * U, prefundamentalLWeight i a 1) fun p hp => ?_]
    · rw [if_pos hsplit]
      refine mul_le_of_le_one_right ?_ htop
      rw [Borel.qCharacter]
      exact Int.natCast_nonneg _
    · split_ifs with heq
      · by_contra h0
        obtain ⟨β', hβ'⟩ := hmΘ p.1 (hne Lm _ (left_ne_zero_of_mul h0))
        obtain ⟨ω, hω⟩ := hpΘ p.2 (hne Lp _ (right_ne_zero_of_mul h0))
        have key : ∀ j, PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j) =
            PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β') j) *
              PowerSeries.C (ω j : ℂ) := by
          intro j
          have h1 : prefundamentalLWeight i a 1 j * U j = 1 := congrFun hUa j
          have h2 : prefundamentalLWeight i B 1 j * prefundamentalLWeight i B (-1) j = 1 :=
            congrFun (Baxter.prefundamentalLWeight_mul_neg i B) j
          have h3 : p.1 j * p.2 j = Θ j := congrFun heq j
          rw [hβ j, hβ' j, congrFun hω j, Pi.mul_apply, constantLWeight] at h3
          linear_combination (-(U j * prefundamentalLWeight i B 1 j)) * h3 -
            (PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j)) * h1 -
            (PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β) j)) *
              (prefundamentalLWeight i a 1 j * U j) * h2 +
            (PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β') j)) *
              PowerSeries.C (ω j : ℂ) * h1 +
            (PowerSeries.rescale c (Baxter.monomialLWeight C q (-aProduct C q β') j)) *
              PowerSeries.C (ω j : ℂ) * (prefundamentalLWeight i a 1 j * U j) * h2
        obtain ⟨-, rfl⟩ := eq_one_of_rescale_mul hC hq hc key
        have hp2 : p.2 = prefundamentalLWeight i a 1 := by
          rw [hω]
          funext j
          simp [constantLWeight]
        refine hp (Prod.ext ?_ hp2)
        rw [← heq, hp2, mul_assoc, hUa, mul_one]
      · rfl
  have hcc : ∀ Θ ∈ P, ∀ j, PowerSeries.constantCoeff ((Θ * U) j) = (ν j : ℂ) := fun Θ hΘ j => by
    rw [Pi.mul_apply, map_mul, (hPmem Θ hΘ).2 j, constantCoeff_prefundamentalLWeight, mul_one]
  have hinj : Set.InjOn (fun Θ => Θ * U) (P : Set (I → PowerSeries ℂ)) := fun Θ _ Θ' _ h => by
    have h' := congrArg (· * prefundamentalLWeight i a 1) h
    simpa [mul_assoc, mul_comm U, hUa] using h'
  have hS : ∀ Θ ∈ P.image (fun Θ => Θ * U) ∪ P', ∀ j,
      PowerSeries.constantCoeff (Θ j) = (ν j : ℂ) := by
    intro Θ hΘ
    rcases Finset.mem_union.1 hΘ with h | h
    · obtain ⟨Θ', hΘ', rfl⟩ := Finset.mem_image.1 h
      exact hcc Θ' hΘ'
    · exact ((QChar.finite_setOf_lWeightSpace_ne_bot hφ hLm ν).mem_toFinset.1 h).2
  have e1 := QChar.finrank_weightSpace_eq_sum hφ hM ν (P := P) (fun Θ hΘ => (hPmem Θ hΘ).2)
    fun Θ h h' => (QChar.finite_setOf_lWeightSpace_ne_bot hφ hM ν).mem_toFinset.2 ⟨h', h⟩
  have e2 := QChar.finrank_weightSpace_eq_sum hφ hLm ν
    (P := P.image (fun Θ => Θ * U) ∪ P') hS
    fun Θ h h' => Finset.mem_union_right _
      ((QChar.finite_setOf_lWeightSpace_ne_bot hφ hLm ν).mem_toFinset.2 ⟨h', h⟩)
  rw [e1, e2]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset Finset.subset_union_left)
  rw [Finset.sum_image hinj]
  exact Finset.sum_le_sum fun Θ hΘ => Int.ofNat_le.1 (hterm Θ hΘ)

end GarsideBaxter.Prefundamental
