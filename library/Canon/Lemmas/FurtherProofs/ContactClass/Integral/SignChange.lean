/-
Coefficients that differ by signs of the generators.
-/
import Canon.FloerAnalysis.Naturality.IntegralLift
import Canon.Lemmas.FloerTheory.Naturality.InducedBijection
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Classes

/-!
# Changes of signs

Two complexes over the integers on the same generators whose coefficients differ by signs of the
generators have isomorphic homology.  The isomorphism changes neither the reductions modulo two nor
the generators on which a class lives.

## Main results

* `FurtherProofs.ContactClass.exists_equiv_of_signs`: the isomorphism.
-/

open FloerAnalysis HeegaardFloer Function
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {G : Type*} {L : Set ℤ}

/-- The chains with the signs `ε` of the generators. -/
private def signChange (ε : G → ℤˣ) (L : Set ℤ) : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ) :=
  Finsupp.lsum ℤ fun p => (ε p.1 : ℤ) • Finsupp.lsingle p

private theorem signChange_single (ε : G → ℤˣ) (p : G × L) (r : ℤ) :
    signChange ε L (Finsupp.single p r) = Finsupp.single p ((ε p.1 : ℤ) * r) := by
  simp [signChange]

private theorem signChange_apply (ε : G → ℤˣ) (v : G × L →₀ ℤ) (p : G × L) :
    signChange ε L v p = (ε p.1 : ℤ) * v p := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, Finsupp.add_apply, mul_add]
  | single q r =>
    rw [signChange_single]
    by_cases h : q = p
    · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]

private theorem involutive_signChange (ε : G → ℤˣ) : Involutive (signChange ε L) := fun v =>
  Finsupp.ext fun p => by
    rw [signChange_apply, signChange_apply, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]

variable {c c' : G → G → ℤ → ℤ}

private theorem signChange_comp {ε : G → ℤˣ} (h : ∀ x y n, c' x y n = ε x * ε y * c x y n) :
    signChange ε L ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ signChange ε L := by
  refine Finsupp.lhom_ext fun p r => ?_
  have e : ∀ f : G × L → (G × L →₀ ℤ), signChange ε L (∑ᶠ q, f q) = ∑ᶠ q, signChange ε L (f q) :=
    (LinearEquiv.ofInvolutive _ (involutive_signChange ε)).toAddEquiv.map_finsum
  rw [LinearMap.comp_apply, LinearMap.comp_apply, signChange_single, levelDifferential,
    levelDifferential, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
    mul_comm, mul_smul, e]
  refine congrArg (fun v : G × L →₀ ℤ => r • v) (.trans (finsum_congr fun q => ?_)
    (smul_finsum _ _).symm)
  rw [signChange_single, Finsupp.smul_single, h, smul_eq_mul, mul_assoc, ← mul_assoc,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

/-- **Coefficients that differ by signs of the generators** have isomorphic homology, with the same
reductions and the same generators. -/
theorem exists_equiv_of_signs {ε : G → ℤˣ} (h : ∀ x y n, c' x y n = ε x * ε y * c x y n) :
    ∃ E : levelHomology c L ≃ₗ[ℤ[X]] levelHomology c' L,
      (∀ {d : G → G → ℤ → ZMod 2} (a) (g : levelHomology d L), IsModTwoReduction a g →
        IsModTwoReduction (E a) g) ∧ ∀ (T : Set G) a, IsClassOn T a → IsClassOn T (E a) := by
  have hU : signChange ε L ∘ₗ lowerLevel ℤ G L = lowerLevel ℤ G L ∘ₗ signChange ε L := by
    classical
    refine Finsupp.lhom_ext fun p r => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signChange_single, lowerLevel,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
    split_ifs with hp
    · simp [signChange_single, Finsupp.smul_single, mul_comm]
    · rw [map_zero, smul_zero, smul_zero]
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c') (signChange_comp h) hU
  refine ⟨.ofBijective m (FloerTheory.InducesOnHomology.bijective_of_bijective hm
    (involutive_signChange ε).bijective), fun a g hg => ?_, fun T a ha => ?_⟩
  · obtain ⟨⟨v, hv⟩, w, rfl, hvw, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨hfv, e⟩ := hm.2.2 v hv
    refine ⟨⟨_, hfv⟩, w, e.symm, hvw.trans (Finsupp.ext fun p => ?_), rfl⟩
    simp only [LinearEquiv.symm_apply_apply, Finsupp.mapRange_apply, signChange_apply]
    rcases Int.units_eq_one_or (ε p.1) with h | h <;> simp [h]
  · obtain ⟨v, hv, hT, rfl⟩ := ha
    obtain ⟨hfv, e⟩ := hm.2.2 v hv
    exact ⟨_, hfv, fun p hp => hT p <| Finsupp.mem_support_iff.2 fun h0 =>
      Finsupp.mem_support_iff.1 hp (by rw [signChange_apply, h0, mul_zero]), e.symm⟩

end FurtherProofs.ContactClass

end
