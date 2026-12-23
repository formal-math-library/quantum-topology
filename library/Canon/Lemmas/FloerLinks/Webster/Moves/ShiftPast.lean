import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.Slices

/-!
# Shifts past the functors of slices

Every shift `(a)[t]` commutes up to isomorphism with derived tensor products, hence with the
functors of positive crossings and of caps.

## Main results

* `FloerLinks.Webster.nonempty_shift_comp_derivedTensor_iso`
* `FloerLinks.Webster.nonempty_shiftAll_comp_isPositiveCrossing_iso`,
  `FloerLinks.Webster.nonempty_shiftAll_comp_isCap_iso`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}

/-- A derived tensor product commutes with every shift. -/
theorem nonempty_shift_comp_derivedTensor_iso (h : HasUpperResolutions C Q D ls ν)
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) (a t : ℤ) :
    Nonempty (shift C Q D ls ν a t ⋙ K ≅ K ⋙ shift C Q D ls' ν' a t) := by
  obtain ⟨_, α, hα⟩ := hK
  obtain ⟨γ, -⟩ := exists_derivedShiftIso C Q D h α a t
    (termwiseShiftIso C Q D _ _ a t (finiteBimoduleShiftIso _ _ _ _ P (-a)))
  exact ⟨γ⟩

variable [Fintype I] [DecidableEq I]

/-- The functor of a positive crossing commutes with every shift. -/
theorem nonempty_shiftAll_comp_isPositiveCrossing_iso [NeZero D] {lam : Fin l → I → ℕ}
    {i : Fin (l - 1)} (hres : ∀ ν, HasUpperResolutions C Q D lam ν)
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (hΦ : IsPositiveCrossing C D Q lam i Φ) (a t : ℤ) :
    Nonempty (shiftAll C Q D lam a t ⋙ Φ ≅
      Φ ⋙ shiftAll C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) a t) := by
  choose K hK e using hΦ
  exact ⟨glueShiftIso C Q D id K Φ (fun ν => (e ν).some) a t
    fun ν => (nonempty_shift_comp_derivedTensor_iso (hres ν) (hK ν) a t).some⟩

omit [Fintype I] in
/-- The functor of a cap commutes with every shift. -/
theorem nonempty_shiftAll_comp_isCap_iso {w : List I} {lamPlus : Fin (l + 2) → I → ℕ}
    {j : Fin (l + 1)} (hres : ∀ ν, HasUpperResolutions C Q D lamPlus ν)
    {Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (hΦ : IsCap C D Q w lamPlus j Φ) (a t : ℤ) :
    Nonempty (shiftAll C Q D lamPlus a t ⋙ Φ ≅
      Φ ⋙ shiftAll C Q D (lamPlus ∘ gapSkip j) a t) := by
  choose K hK e using hΦ
  exact ⟨glueShiftIso C Q D (fun ν => ν + capContent C w lamPlus j) K Φ (fun ν => (e ν).some) a t
    fun ν => (nonempty_shift_comp_derivedTensor_iso (hres _) (hK ν) a t).some⟩

end FloerLinks.Webster

end
