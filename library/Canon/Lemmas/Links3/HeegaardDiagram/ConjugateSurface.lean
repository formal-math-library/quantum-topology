import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.Links3.RiemannSurface.Conjugate

/-!
# Curves on the conjugate of a Riemann surface

The identity map from a Riemann surface to its conjugate is a diffeomorphism
(`Published3.ConjugateSurface.diffeomorph`), and conjugates the velocities of the curves on the
surface (`Published3.ConjugateSurface.velocity_of_comp`).
-/

open scoped Manifold ContDiff ComplexConjugate

namespace Published3.ConjugateSurface

variable (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The identity map from a surface to its conjugate, as a diffeomorphism of real surfaces. -/
def diffeomorph : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ConjugateSurface S where
  toEquiv := (of S).toEquiv
  contMDiff_toFun := contMDiff_of
  contMDiff_invFun := contMDiff_of_symm

variable {S}

/-- The velocity of a closed curve on the conjugate surface is the conjugate of its velocity. -/
theorem velocity_of_comp (c : Circle → S) (s : Circle) :
    HeegaardFloer.velocity (of S ∘ c) s = conj (HeegaardFloer.velocity c s) :=
  deriv.star

end Published3.ConjugateSurface
