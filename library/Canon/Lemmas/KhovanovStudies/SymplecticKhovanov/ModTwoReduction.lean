/-
Floer cohomology with signs reduced modulo two.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.StripSigns
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness

/-!
# Signed counts of strips modulo two

Each rigid strip with a sign counts once modulo two, so over the field with two elements the
differential with signs is the one without, for every system of orientations that gives every
rigid strip a sign.

## Main results

* `KhovanovStudies.SymplecticKhovanov.differentialOver_zmod_two`: the differentials agree.
* `KhovanovStudies.SymplecticKhovanov.nonempty_cohomologyOver_zmod_two`: so do the cohomologies.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer EmbeddedKahler

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {D : FloerData Y η L₀ θ₀ L₁ θ₁}

/-- Over the field with two elements the differential with signs is the one without. -/
theorem differentialOver_zmod_two {o : CoherentOrientation {D.J} D.firstSet D.secondSet}
    (hs : SignsEveryStrip o) :
    D.differentialOver (ZMod 2) o = D.differential := by
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun y => finsum_congr fun x => ?_)
  rw [intCast_signedCount_eq_ncard hs (FurtherNotions.KahlerFloer.finite_rigidStrips D x.2 y.2)]

/-- So the cohomology with coefficients in the field with two elements is that without signs. -/
theorem nonempty_cohomologyOver_zmod_two {o : CoherentOrientation {D.J} D.firstSet D.secondSet}
    (hs : SignsEveryStrip o) (k : ℤ) :
    Nonempty (D.cohomologyOver (ZMod 2) o k ≃ₗ[ZMod 2] D.cohomology k) := by
  have h : ∀ f, f = D.differential → Nonempty (gradedCohomology f
      (fun i => Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x i}) k ≃ₗ[ZMod 2]
      gradedCohomology D.differential
        (fun i => Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x i}) k) := by
    rintro f rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact h _ (differentialOver_zmod_two hs)

end KhovanovStudies.SymplecticKhovanov

end
