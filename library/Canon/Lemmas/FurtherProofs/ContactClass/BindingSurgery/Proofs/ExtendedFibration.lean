import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Proofs.UniqueFibration

/-!
# The fibration of a page-framed surgery

A fibration of the complement of a knot extends over a surgery that is framed by its pages, and it
does so in one way up to isotopy.

## Main results

* `FurtherProofs.ContactClass.exists_isExtendedFibration`
-/

open Set FloerAnalysis HeegaardFloer
open scoped ContDiff Manifold

namespace FurtherProofs.ContactClass

/-- **The fibration of the complement of a knot extends over a page-framed surgery, and the
extension is unique up to isotopy**: any other one is carried to it by a diffeomorphism that is
isotopic to the identity. -/
theorem exists_isExtendedFibration {X X₀ : BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀} {T : Knot.Tube K}
    {c : X.carrier × unitInterval → W.bordism.carrier} {π : X.carrier → ℂ}
    (hW : W.IsTwoHandle T c) (hT : Manifold3.IsPageFramed K π T)
    (hπ : ∀ x ∉ range (K 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) :
    ∃ π₀, IsExtendedFibration W T c π π₀ ∧ ∀ π₁, IsExtendedFibration W T c π π₁ →
      ∃ f : X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier, Manifold.IsSmoothlyIsotopicRefl f ∧
        ∀ y, π₁ (f y) = π₀ y := by
  obtain ⟨D, hD⟩ := exists_dualTube_of_isTwoHandle hW
  have h : IsExtendedFibration W T c π (dualAngle D π) := by
    refine ⟨contMDiff_dualAngle D hT fun x hx => (hπ x hx).1, fun y =>
      ⟨norm_dualAngle D hT (fun x hx => (hπ x hx).2.1) y,
        mfderiv_dualAngle_ne_zero D hT (fun x hx => ⟨(hπ x hx).1, (hπ x hx).2.2⟩) y⟩,
      fun x hx x₀ he => ?_⟩
    obtain ⟨y, rfl⟩ := D.toBase.surjective x
    obtain rfl : x₀ = y :=
      congrArg Prod.snd (W.bordism.injective_outCollar (he.trans (hD y hx).symm) :)
    refine dualAngle_of_notMem D fun hy => hx ?_
    obtain ⟨t, ht⟩ := (D.toBase_mem_core_iff x₀).2 hy
    exact T.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (T.core 0 t).trans ht⟩
  exact ⟨_, h, fun π₁ h₁ => exists_isotopic_of_isExtendedFibration hW hT h h₁⟩

end FurtherProofs.ContactClass
