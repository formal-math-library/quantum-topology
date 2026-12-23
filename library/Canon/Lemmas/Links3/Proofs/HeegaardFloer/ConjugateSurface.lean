import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateSurface
import Canon.Lemmas.Links3.RiemannSurface.Conjugate

/-!
# The conjugate of a Riemann surface

The proofs have a conjugate surface and anti-biholomorphic maps of their own. The conjugate surface
is the official one, up to a biholomorphic map that does not move the points, and the
anti-biholomorphic maps of Riemann surfaces are the official ones.

## Main definitions and results

* `conjugateBiholomorph`, `conjugateBiholomorph_toConj`: the conjugate surface.
* `isAntiBiholomorphic_iff`: the anti-biholomorphic maps.
-/

open HeegaardFloer

namespace Published3.Links.ConjugateSurface

section Surface

variable (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The conjugate surface.** The identity map, from the conjugate of a Riemann surface in the
proofs to the official conjugate, is biholomorphic. -/
def conjugateBiholomorph :
    RiemannSurface.Biholomorph (Conjugation.ConjSurface S) (Published3.ConjugateSurface S) where
  toEquiv := ((Conjugation.toConj S).symm.trans (Published3.ConjugateSurface.of S)).toEquiv
  mdifferentiable_toFun :=
    have h₁ : IsAntiholomorphic (Published3.ConjugateSurface.of S) :=
      Published3.ConjugateSurface.isAntiholomorphic_of
    have h₂ : IsAntiholomorphic (Conjugation.toConj S).symm :=
      (Conjugation.isAntiBiholomorphic_toConj (S := S)).symm.apply
    mdifferentiable_comp (S := Conjugation.ConjSurface S) (S' := S) h₁ h₂
  mdifferentiable_invFun :=
    have h₁ : IsAntiholomorphic (Conjugation.toConj S) :=
      (Conjugation.isAntiBiholomorphic_toConj (S := S)).apply
    have h₂ : IsAntiholomorphic (Published3.ConjugateSurface.of S).symm :=
      Published3.ConjugateSurface.mdifferentiable_of_comp_iff.1
        (isAntiBiholomorphic_iff.2 Published3.ConjugateSurface.isAntiholomorphic_of).2
    mdifferentiable_comp (S := Published3.ConjugateSurface S) (S' := S) h₁ h₂

/-- The points stay where they are. -/
@[simp]
theorem conjugateBiholomorph_toConj (p : S) : (conjugateBiholomorph S).toEquiv
    (Conjugation.toConj S p) = Published3.ConjugateSurface.of S p :=
  rfl

end Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- **Anti-biholomorphic maps** of Riemann surfaces are the official ones. -/
theorem isAntiBiholomorphic_iff (h : S ≃ₜ S') :
    Conjugation.IsAntiBiholomorphic h ↔ Published3.IsAntiBiholomorphic h :=
  Iff.trans ⟨fun H => ⟨H.1, H.2⟩, fun H => ⟨H.1, H.2⟩⟩ isAntiBiholomorphic_iff_injective.symm

end Published3.Links.ConjugateSurface
