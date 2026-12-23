/-
The map of symmetric products in the proofs about changes of the surface.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Published2.SymmetricProduct.Biholomorphism

/-!
# The map of symmetric products given by a biholomorphism

The proofs start from a biholomorphism that is only known to be smooth over the complex numbers.
It is analytic, and their map of symmetric products is the official one.

## Main results

* `Published2.Links.SymmetricProduct.symMap_eq`: the two maps are equal.
-/

open scoped Manifold ContDiff

namespace Published2.Links.SymmetricProduct

/-- The map of symmetric products of the proofs is the official one. -/
theorem symMap_eq {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (d : ℕ) :
    FloerAnalysis.Transport.symMap (d := d) σ = Published2.SymmetricProduct.biholomorphism
      ⟨σ.toEquiv, FloerAnalysis.Transport.contMDiff_omega (σ.mdifferentiable (by simp)),
        FloerAnalysis.Transport.contMDiff_omega (σ.symm.mdifferentiable (by simp))⟩ d :=
  rfl

end Published2.Links.SymmetricProduct
