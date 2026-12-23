/-
q-characters of modules whose ℓ-weights are one ℓ-weight times constant ones.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.LCharacter
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.QChar.LWeight

/-!
# q-characters that are one ℓ-weight times a character

If every ℓ-weight of an object of category `O` is a normalised `Ψ` times a constant ℓ-weight,
then the weight `ω` carries the single ℓ-weight `Ψ [ω]`, so the q-character is `[Ψ]` times the
character.

## Main statements

* `GarsideBaxter.Prefundamental.character_eq_qCharacter_of_shape`
* `GarsideBaxter.Prefundamental.qCharacter_eq_lCharacterMul_of_shape`
-/

open Module PowerSeries QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO constantLWeight)

namespace GarsideBaxter.Prefundamental

open GarsideBaxter.Borel (lWeightSpace lClass lCharacterMul ofCharacter)

/-- The constant ℓ-weight determines its weight. -/
theorem constantLWeight_injective {I : Type} :
    Function.Injective (constantLWeight : (I → ℂˣ) → I → PowerSeries ℂ) := fun _ _ h =>
  funext fun i => Units.ext (PowerSeries.C_injective (congrFun h i))

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (hV : IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
  (hΨ : ∀ j, constantCoeff (Ψ j) = 1)
  (h : ∀ Φ, lWeightSpace C q V Φ ≠ ⊥ → ∃ ω : I → ℂˣ, Φ = Ψ * constantLWeight ω)
include hC hind hq hV hΨ h

/-- The weight `ω` carries the single ℓ-weight `Ψ [ω]`. -/
theorem character_eq_qCharacter_of_shape (ω : I → ℂˣ) :
    Borel.character C q V ω = Borel.qCharacter C q V (Ψ * constantLWeight ω) := by
  have hcc : ∀ (μ : I → ℂˣ) i, constantCoeff ((Ψ * constantLWeight μ) i) = (μ i : ℂ) :=
    fun μ i => by simp [constantLWeight, hΨ]
  rw [Borel.character, Borel.qCharacter, QChar.finrank_weightSpace_eq_sum
    (fun i m => Borel.phi_mem_borel hC hind hq i m) hV ω (P := {Ψ * constantLWeight ω}) ?_ ?_,
    Finset.sum_singleton]
  · simpa using hcc ω
  · intro Φ hΦ hne
    obtain ⟨μ, rfl⟩ := h Φ hne
    obtain rfl : μ = ω := funext fun i => Units.ext ((hcc μ i).symm.trans (hΦ i))
    exact Finset.mem_singleton_self _

/-- **The q-character is `[Ψ]` times the character.** -/
theorem qCharacter_eq_lCharacterMul_of_shape :
    Borel.qCharacter C q V =
      lCharacterMul (lClass Ψ) (ofCharacter (Borel.character C q V)) := by
  classical
  have hne : ∀ i, constantCoeff (Ψ i) ≠ 0 := fun i => (hΨ i).symm ▸ one_ne_zero
  have hinv : Ψ⁻¹ * Ψ = 1 := Baxter.inv_mul_self_of_constantCoeff_ne_zero hne
  funext Φ
  rw [Baxter.lCharacterMul_lClass hne]
  simp only [Borel.ofCharacter]
  by_cases hω : ∃ ω, Φ = Ψ * constantLWeight ω
  · obtain ⟨ω, rfl⟩ := hω
    rw [← mul_assoc, hinv, one_mul]
    refine Eq.symm ((finsum_eq_single _ ω fun μ hμ => ?_).trans ?_)
    · exact if_neg fun e => hμ (constantLWeight_injective e).symm
    · rw [if_pos rfl, character_eq_qCharacter_of_shape hC hind hq hV hΨ h]
  · refine Eq.trans ?_ (Eq.symm (finsum_eq_zero_of_forall_eq_zero fun μ =>
      if_neg fun e => hω ⟨μ, ?_⟩))
    · rw [Borel.qCharacter, show lWeightSpace C q V Φ = ⊥ from
        by_contra fun hbot => hω (h Φ hbot), finrank_bot, Nat.cast_zero]
    · rw [← e, ← mul_assoc, mul_comm Ψ, hinv, one_mul]

end GarsideBaxter.Prefundamental
