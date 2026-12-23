/-
Normalised characters of sums of characters of the Borel algebra of sl(2).
-/
import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.GarsideBaxter.Examples.BorelSlTwo
import Canon.Lemmas.GarsideBaxter.Examples.CharacterClasses
import Canon.Lemmas.GarsideBaxter.QChar.LWeight

/-!
# Normalised characters of sums of characters

For `sl(2)`, the characters of copies of one `[μ]` and of sums of distinct ones, and, for `q` not
a root of unity, the finite sums with a greatest weight: they are in category `O`, with one
ℓ-weight of that weight. The examples of `GarsideBaxter.SlTwoModels.pair` have the weights `1`
and `q^{-2(n+1)}`.
-/

namespace GarsideBaxter

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

variable {q : ℂˣ}
  (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0)

/-- A vector of weight `ω` of a sum of one-dimensional modules `[μ p]` involves only those with
`μ p = ω`. -/
theorem eq_of_mem_weightSpace {ι : Type} (μ : ι → ℂˣ) {ω : Fin 1 → ℂˣ} {f : ι →₀ ℂ}
    (hf : RepModule.toCat (diagHom hv μ) f ∈
      QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (RepModule.cat (diagHom hv μ)) ω)
    {p : ι} (hp : f p ≠ 0) : μ p = ω 0 := by
  have := (QChar.mem_weightSpace.1 hf) 0
  rw [RepModule.smul_toCat, ← map_smul, (RepModule.toCat _).injective.eq_iff] at this
  have e := DFunLike.congr_fun this p
  rw [diagHom_apply, borelCharacter_k, Finsupp.smul_apply, smul_eq_mul, Units.val_one,
    zpow_one] at e
  exact Units.ext (mul_right_cancel₀ hp e)

/-- The character of a sum of distinct one-dimensional modules. -/
theorem diag_character {ι : Type} (μ : ι → ℂˣ) (hμ : Function.Injective μ) :
    (∀ p, Borel.character CartanDatum.slTwo q (RepModule.cat (diagHom hv μ)) (fun _ => μ p) = 1) ∧
      ∀ ω, (∀ p, ω 0 ≠ μ p) →
        Borel.character CartanDatum.slTwo q (RepModule.cat (diagHom hv μ)) ω = 0 := by
  refine ⟨fun p => ?_, fun ω hω => ?_⟩
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule.cat (diagHom hv μ)) (fun _ => μ p) =
        Submodule.span ℂ {RepModule.toCat (diagHom hv μ) (Finsupp.single p 1)} from
      le_antisymm (fun u hu => ?_) ((Submodule.span_singleton_le_iff_mem ..).2
        (single_mem_weightSpace hv μ p 1)), finrank_span_singleton]
    · rfl
    · exact (RepModule.toCat _).map_eq_zero_iff.not.2 (by simp)
    · obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom hv μ)).surjective u
      refine Submodule.mem_span_singleton.2 ⟨f p, ?_⟩
      rw [← map_smul]
      refine congrArg _ (Finsupp.ext fun r => ?_)
      rcases eq_or_ne r p with rfl | hr
      · simp
      · have : f r = 0 := by_contra fun h => hr (hμ (eq_of_mem_weightSpace hv μ hu h))
        simp [hr, this]
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule.cat (diagHom hv μ)) ω = ⊥ from (Submodule.eq_bot_iff _).2 fun u hu => ?_,
      finrank_bot]
    · rfl
    · obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom hv μ)).surjective u
      rw [LinearEquiv.map_eq_zero_iff]
      exact Finsupp.ext fun p => by_contra fun h => hω p (eq_of_mem_weightSpace hv μ hu h).symm

open Classical in
/-- The character of `m` copies of `[μ]` is `m [μ]`. -/
theorem copies_character (μ : ℂˣ) (m : ℕ) (ω : Fin 1 → ℂˣ) :
    Borel.character CartanDatum.slTwo q (RepModule.cat (diagHom hv fun _ : Fin m => μ)) ω =
      if ω 0 = μ then (m : ℤ) else 0 := by
  split_ifs with hω
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule.cat (diagHom hv fun _ : Fin m => μ)) ω = ⊤ from ?_, finrank_top,
      ← (RepModule.toCat (diagHom hv fun _ : Fin m => μ)).finrank_eq]
    · simp
    · refine Submodule.eq_top_iff'.2 fun u => ?_
      obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom hv fun _ : Fin m => μ)).surjective u
      rw [← Finsupp.sum_single f, map_finsuppSum,
        show ω = fun _ => μ from funext fun i => Fin.eq_zero i ▸ hω]
      exact Submodule.sum_mem _ fun p _ => single_mem_weightSpace hv (fun _ => μ) p (f p)
  · rw [Borel.character, show QuantumAffine.Borel.weightSpace CartanDatum.slTwo q
        (RepModule.cat (diagHom hv fun _ : Fin m => μ)) ω = ⊥ from ?_, finrank_bot]
    · rfl
    · refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      obtain ⟨f, rfl⟩ := (RepModule.toCat (diagHom hv fun _ : Fin m => μ)).surjective u
      rw [LinearEquiv.map_eq_zero_iff]
      exact Finsupp.ext fun p => by_contra fun hp =>
        hω (eq_of_mem_weightSpace hv (fun _ => μ) hu hp).symm

variable (hq : ¬ IsOfFinOrder q)

/-- In category `O` a sum of modules `[μ p]` has one ℓ-weight of each of its weights. -/
theorem charSum_lWeight {ι : Type} (μ : ι → ℂˣ) (t : ℂˣ)
    (hO : QuantumAffine.Borel.IsCategoryO CartanDatum.slTwo q (charSum hq μ))
    (hmem : ∃ p, μ p = t) :
    ∃! Ψ : Fin 1 → PowerSeries ℂ,
      Borel.lWeightSpace CartanDatum.slTwo q (charSum hq μ) Ψ ≠ ⊥ ∧
        ∀ i, PowerSeries.constantCoeff (Ψ i) = (t : ℂ) := by
  set ι' := RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)
  have hline : ∀ p c, ι' (Finsupp.single p c) ∈ QChar.phiSpace CartanDatum.slTwo q (charSum hq μ)
      (QuantumAffine.Borel.constantLWeight fun _ => μ p) := fun p c => by
    rw [← mul_one c, ← Finsupp.smul_single', map_smul]
    refine Submodule.smul_mem _ c (Submodule.mem_iInf _ |>.2 fun x => ?_)
    rw [QChar.phiPlus_eq (phi_mem hq) x]
    exact Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 (phi_basisVector hq μ p x.1 x.2))
  refine ⟨QuantumAffine.Borel.constantLWeight fun _ => t, ⟨?_, fun i => ?_⟩, fun Ψ hΨ => ?_⟩
  · obtain ⟨p, rfl⟩ := hmem
    rw [QChar.lWeightSpace_eq_phiSpace (phi_mem hq) hO]
    exact (Submodule.ne_bot_iff _).2 ⟨_, hline p 1, ι'.map_eq_zero_iff.not.2 (by simp)⟩
  · exact PowerSeries.constantCoeff_C _
  · obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hΨ.1
    rw [QChar.lWeightSpace_eq_phiSpace (phi_mem hq) hO] at hu
    by_contra hne
    refine hu0 (Submodule.disjoint_def.1
      ((QChar.iSupIndep_phiSpace (phi_mem hq)).pairwiseDisjoint hne) u hu ?_)
    have hw := QChar.phiSpace_le_weightSpace (phi_mem hq) hO.1 (ω := fun _ => t) hΨ.2 hu
    obtain ⟨f, rfl⟩ := ι'.surjective u
    rw [← f.sum_single, map_finsuppSum]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [show t = μ p from (eq_of_mem_weightSpace _ μ hw (Finsupp.mem_support_iff.1 hp)).symm]
    exact hline p _

/-- A finite sum of modules `[μ p]`, all below one of them, has a normalised character. -/
theorem charSum_top {ι : Type} [Finite ι] (μ : ι → ℂˣ) (t : ℂˣ)
    (hbound : ∀ p, ∃ n : ℕ, μ p = t * qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ)))
    (hmem : ∃ p, μ p = t) :
    QuantumAffine.Borel.IsCategoryO CartanDatum.slTwo q (charSum hq μ) ∧
      (∃! Ψ : Fin 1 → PowerSeries ℂ,
        Borel.lWeightSpace CartanDatum.slTwo q (charSum hq μ) Ψ ≠ ⊥ ∧
          ∀ i, PowerSeries.constantCoeff (Ψ i) = (t : ℂ)) ∧
      ∀ ω, QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq μ) ω ≠ ⊥ →
        ω ∈ Borel.weightsBelow CartanDatum.slTwo q fun _ => t := by
  set ι' := RepModule.toCat (diagHom (SlTwo.qPow_sub_inv_ne_zero hq) μ)
  have : FiniteDimensional ℂ (charSum hq μ) := Module.Finite.equiv ι'
  have hbelow : ∀ ω, QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq μ) ω ≠ ⊥ →
      ω ∈ Borel.weightsBelow CartanDatum.slTwo q fun _ => t := fun ω hω => by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨f, rfl⟩ := ι'.surjective u
    obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hu0 (by rw [e, map_zero])
    obtain ⟨n, hn⟩ := hbound p
    refine ⟨fun _ => n, funext fun i => ?_⟩
    rw [Fin.eq_zero i, ← eq_of_mem_weightSpace _ μ hu hp, hn]
    simp only [QuantumAffine.Borel.weightCharacter, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply,
      Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_mul]
  have hO : QuantumAffine.Borel.IsCategoryO CartanDatum.slTwo q (charSum hq μ) :=
    ⟨Submodule.eq_top_iff'.2 fun u => by
      obtain ⟨f, rfl⟩ := ι'.surjective u
      rw [← f.sum_single, map_finsuppSum]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.mem_iSup_of_mem _ (single_mem_weightSpace _ μ p _),
      fun _ => inferInstance, {fun _ => t}, fun ω hω =>
        ⟨_, Finset.mem_singleton_self _, hbelow ω hω⟩⟩
  exact ⟨hO, charSum_lWeight hq μ t hO hmem, hbelow⟩

include hq in
/-- The powers `q^{-2n}` are distinct. -/
theorem power_injective :
    Function.Injective fun n : ℕ => qPow CartanDatum.slTwo q 0 ^ (-2 * (n : ℤ)) := fun a b h => by
  simp only [qPow_slTwo] at h
  have := injective_zpow_iff_not_isOfFinOrder.2 hq h
  omega

/-- The weights `1` and `q^{-2(n+1)}`. -/
noncomputable abbrev pair (q : ℂˣ) (n : ℕ) : Fin 2 → ℂˣ :=
  fun p => qPow CartanDatum.slTwo q 0 ^ (-2 * ((![0, n + 1] p : ℕ) : ℤ))

include hq in
/-- The two weights differ. -/
theorem pair_injective (n : ℕ) : Function.Injective (pair q n) := fun a b h => by
  have := power_injective hq h
  fin_cases a <;> fin_cases b <;> simp at this ⊢

/-- The two-weight modules, normalised at `1`. -/
theorem pair_top (n : ℕ) :
    QuantumAffine.Borel.IsCategoryO CartanDatum.slTwo q (charSum hq (pair q n)) ∧
      (∃! Ψ : Fin 1 → PowerSeries ℂ,
        Borel.lWeightSpace CartanDatum.slTwo q (charSum hq (pair q n)) Ψ ≠ ⊥ ∧
          ∀ i, PowerSeries.constantCoeff (Ψ i) = ((1 : ℂˣ) : ℂ)) ∧
      ∀ ω, QuantumAffine.Borel.weightSpace CartanDatum.slTwo q (charSum hq (pair q n)) ω ≠ ⊥ →
        ω ∈ Borel.weightsBelow CartanDatum.slTwo q fun _ => 1 :=
  charSum_top hq _ 1 (fun p => ⟨_, (one_mul _).symm⟩) ⟨0, by simp [pair]⟩

end SlTwoModels

end GarsideBaxter
