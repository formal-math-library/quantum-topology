/-
Linear maps acting on the sections of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularSections
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# Linear maps on sections of the punctured strip

A real linear map of the values that keeps real vectors commutes with the changes of variable on
jets, so it acts on the sections of class `W^{1,p}` of the strip without the punctures, on
representatives pointwise.

## Main results

* `FloerTheory.BorderedUniqueness.exists_puncturedSectionMap`: the action.
-/

open MeasureTheory Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m n : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The triple of a linear map commutes with changes of variable. -/
theorem jetLift_jetPull (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)) (h : ℝ) (D : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ)
    (j : TR.Jet m) : jetPull h D c (Stab.jetLift L j) = Stab.jetLift L (jetPull h D c j) := by
  obtain ⟨v, a, b⟩ := j
  simp [jetPull_apply, Stab.jetLift]

/-- **A linear map that keeps real vectors acts on sections.** -/
theorem exists_puncturedSectionMap (L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ))
    (hL : ∀ v ∈ CR.realSubspace m, L v ∈ CR.realSubspace n) :
    ∃ T : PuncturedSections m hC p →L[ℝ] PuncturedSections n hC p,
      ∀ ξ : PuncturedSections m hC p,
        (⇑(T ξ : Lp (TR.Jet n) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
          fun x => Stab.jetLift L ((ξ : Lp (TR.Jet m) p (puncturedMeasure C)) x)) ∧
        ∀ x, rep (T ξ) x = L (rep ξ x) := by
  set K : Lp (TR.Jet m) p (puncturedMeasure C) →L[ℝ] Lp (TR.Jet n) p (puncturedMeasure C) :=
    (Stab.jetLift L).compLpL p (puncturedMeasure C)
  have hpull : ∀ (A : Set (ℝ × ℝ)) (τ : ℝ × ℝ → ℝ × ℝ) (h : ℝ × ℝ → ℝ)
      (D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (c : ℝ × ℝ → ℂ) (f : ℝ × ℝ → TR.Jet m) (x : ℝ × ℝ),
      substitutionFun A τ (fun y => jetPull (h y) (D y) (c y)) (fun y => Stab.jetLift L (f y)) x =
        Stab.jetLift L (substitutionFun A τ (fun y => jetPull (h y) (D y) (c y)) f x) := by
    intro A τ h D c f x
    by_cases hx : x ∈ A
    · simp only [substitutionFun, indicator_of_mem hx, jetLift_jetPull]
    · simp only [substitutionFun, indicator_of_notMem hx, map_zero]
  have hK : ∀ η, ⇑(K η) =ᵐ[puncturedMeasure C] fun x => Stab.jetLift L (η x) :=
    (Stab.jetLift L).coeFn_compLpL
  have hmain : ∀ η, mainRestrict hC (K η) = (Stab.jetLift L).compLp (mainRestrict hC η) :=
    fun η => Lp.ext <| by
      filter_upwards [coeFn_substitution
          (exists_isSubstitution_mainRestrict (Fin n → ℂ) hC).choose_spec (K η),
        (exists_isSubstitution_mainRestrict (Fin n → ℂ) hC).choose_spec.congr_ae (hK η),
        coeFn_substitution (exists_isSubstitution_mainRestrict (Fin m → ℂ) hC).choose_spec η,
        (Stab.jetLift L).coeFn_compLp (mainRestrict hC η)] with x h₁ h₂ h₃ h₄
      exact (h₁.trans h₂).trans ((hpull _ _ _ _ _ _ x).trans
        ((congrArg (Stab.jetLift L) h₃.symm).trans h₄.symm))
  have hcorner : ∀ (c : C) η,
      cornerRestrict hC c (K η) = (Stab.jetLift L).compLp (cornerRestrict hC c η) :=
    fun c η => Lp.ext <| by
      filter_upwards [coeFn_substitution
          (exists_isSubstitution_cornerRestrict (Fin n → ℂ) hC c).choose_spec (K η),
        (exists_isSubstitution_cornerRestrict (Fin n → ℂ) hC c).choose_spec.congr_ae (hK η),
        coeFn_substitution (exists_isSubstitution_cornerRestrict (Fin m → ℂ) hC c).choose_spec η,
        (Stab.jetLift L).coeFn_compLp (cornerRestrict hC c η)] with x h₁ h₂ h₃ h₄
      exact (h₁.trans h₂).trans ((hpull _ _ _ _ _ _ x).trans
        ((congrArg (Stab.jetLift L) h₃.symm).trans h₄.symm))
  have hmem : ∀ ξ : PuncturedSections m hC p,
      K (ξ : Lp (TR.Jet m) p (puncturedMeasure C)) ∈ puncturedSpace (CR.realSubspace n) hC p :=
    fun ξ => mem_puncturedSpace.2
      ⟨hmain _ ▸ Stab.compLp_mem_stripSections L hL (mainPart ξ),
        fun c => hcorner c _ ▸ Stab.compLp_mem_stripSections L hL (cornerPart c ξ)⟩
  set T := (K.comp (puncturedSpace (CR.realSubspace m) hC p).subtypeL).codRestrict _ hmem
  refine ⟨T, fun ξ => ⟨hK _, fun x => ?_⟩⟩
  by_cases hx : x ∈ puncturedStrip C
  · have h₀ : mainPart (T ξ) = Stab.sectionMap L hL (mainPart ξ) := Subtype.ext (hmain _)
    have hc : ∀ c : C, cornerPart c (T ξ) = Stab.sectionMap L hL (cornerPart c ξ) := fun c =>
      Subtype.ext (hcorner c _)
    simp only [rep_apply _ hx, h₀, hc, map_add, map_sum, map_smul]
    exact congrArg₂ (· + ·) (congrArg _ (Stab.rep_sectionMap (hL := hL) (mainPart ξ) x))
      (Finset.sum_congr rfl fun c _ =>
        congrArg _ (Stab.rep_sectionMap (hL := hL) (cornerPart c ξ) _))
  · rw [rep_of_notMem _ hx, rep_of_notMem _ hx, map_zero]

end FloerTheory.BorderedUniqueness

end
