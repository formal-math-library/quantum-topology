/-
Fundamental classes of a fibre on which the Euler class takes a given value.
-/
import Canon.Lemmas.StableMappingClass.Capping.ClosedFibre
import Canon.Lemmas.StableMappingClass.FibreIntegral.CappingTransfer
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.StableMappingClass.Kappa

/-!
# Fundamental classes of a fibre on which the Euler class takes a given value

With rational coefficients each multiple other than zero of the fundamental class of a closed
surface is a generator too.  So the value of the Euler class on the generator may be any number
other than zero, and this number is the integral of the Euler class.

## Main results

* `FurtherTheorems.MMMClass.exists_integral_of_value`.
-/

open Set Function groupCohomology StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.MMMClass

/-- On a surface of genus two, for each number `c` other than zero, the Euler class has the integral
`c` for some fundamental class of the fibre. -/
theorem exists_integral_of_value {c : ℚ} (hc₀ : c ≠ 0) :
    ∃ (S₁ : Type) (_ : TopologicalSpace S₁) (_ : ChartedSpace (EuclideanHalfSpace 2) S₁)
      (_ : IsManifold (𝓡∂ 2) ∞ S₁) (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (Sg : Surface.ClosedOriented (Surface.standard 2) 2) (f : S₁ → Surface.standard 2)
      (x : Surface.standard 2)
      (cap : Surface.Mod o₁ (∅ : Set S₁) →*
        Surface.Mod Sg.orientation ({x} : Set (Surface.standard 2)))
      (t : Surface.Mod o₁ (∅ : Set S₁))
      (e : groupCohomology (Rep.trivial ℚ (Surface.Mod Sg.orientation ({x} : Set _)) ℚ) 2)
      (T : ∀ n : ℕ, (Fin n → Surface.Mod Sg.orientation (∅ : Set (Surface.standard 2))) →
        FibreChain ℚ (Surface.Mod Sg.orientation (∅ : Set (Surface.standard 2)))
          (Surface.Mod Sg.orientation ({x} : Set _)) (n + 2))
      (w : cocycles (Rep.trivial ℚ (Surface.Mod Sg.orientation (∅ : Set _)) ℚ) 0),
      IsGluingOn o₁ Sg.orientation f 0 1 ∧ x ∉ range f ∧
        IsPointedExtensionHom o₁ Sg.orientation x cap f ∧ IsLeftBoundaryTwist o₁ t ∧
        IsExtensionClass cap t e ∧ IsFibreValue (forgetMarked Sg.orientation {x}) e (T 0 ![]) c ∧
        IsFibreIntegral (forgetMarked Sg.orientation {x}) T (cupPow e 0) (π _ 0 w) ∧
        ∀ y, iCocycles _ 0 w y = c := by
  obtain ⟨S₁, _, _, _, o₁, Sg, f, x, cap, t, h₁, hf, hx, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact 2
  have hS := Sg.isOfType
  have := hS.t2Space
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace (Surface.standard 2) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PathConnectedSpace (Surface.standard 2) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hp := forgetMarked_singleton_surjective Sg.orientation x
  obtain ⟨e, he⟩ := exists_isExtensionClass (k := ℚ) hs hc
    (not_isOfFinOrder_boundaryTwist h₁ one_le_two ht) hk
  obtain ⟨ρ, hρ⟩ := he.exists_closedFibre hS le_rfl hf hx hcap ht
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ one_le_two ρ
  obtain ⟨κ, ⟨T, hv, hT⟩, -⟩ := existsUnique_isTransferIntegral hp e₂
    (fun i hi => isZero_groupHomology_surfaceGroup ℚ one_le_two ρ _ hi) (by norm_num) hρ c
    (n := 0) e
  obtain ⟨hT', z, w, hz, rfl, hw⟩ := id hT
  refine ⟨S₁, _, _, _, o₁, Sg, f, x, cap, t, e, T, w, hf, hx, hcap, ht, he, hv,
    ⟨fun y hy => exists_fibreBoundary_eq_sub_smul hp e₂ hc₀ hv hy,
      fun a d hd => eq_zero_of_fibreBoundary_eq_smul hc₀ hv hd, hT⟩, fun y => ?_⟩
  rw [hw, Subsingleton.elim y ![]]
  exact IsFibreValue.unique ⟨hT'.1 _, z, hz, rfl⟩ hv

end FurtherTheorems.MMMClass

end
