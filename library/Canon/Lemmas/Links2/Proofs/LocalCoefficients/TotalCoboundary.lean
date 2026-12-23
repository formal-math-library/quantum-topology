/-
The coboundary of twisted cochains of all degrees at once.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Coboundary
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedTotal

/-!
# The total coboundary

A function on the singular simplices of all dimensions is a cochain in each degree.  Its coboundary
`Canon.EdgeTwist.totalCoboundary` is the coboundary with local coefficients in each degree.

## Main results

* `Published2.Links.LocalCoefficients.totalCoboundary_eq`: the coboundaries agree in each degree.
-/

open Canon

namespace Published2.Links.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- **The total coboundary.**  For every system `θ` of units on the singular edges of a space, the
coboundary of a function `Φ` on the singular simplices of all dimensions is zero in degree `0`, and
in degree `n + 1` it is the coboundary of the part of `Φ` of degree `n`, as a cochain with
coefficients in the system of rank one of the inverse units. -/
theorem totalCoboundary_eq (θ : EdgeTwist X R) (Φ : AnySimplex X → R) :
    (∀ σ, θ.totalCoboundary Φ ⟨0, σ⟩ = 0) ∧ ∀ n σ, θ.totalCoboundary Φ ⟨n + 1, σ⟩ =
      LocalCoefficients.coboundary (LocalCoefficients.ofUnits (edgeTwistEquiv θ.inv)) n
        (fun τ ↦ Φ ⟨n, τ⟩) σ :=
  ⟨θ.totalCoboundary_zero Φ, fun n σ ↦
    (θ.totalCoboundary_succ Φ σ).trans (congrFun (coboundary_eq θ n _) σ)⟩

end Published2.Links.LocalCoefficients
