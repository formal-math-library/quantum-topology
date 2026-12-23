/-
The Floer complex with signs of two subsets of a manifold.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer

/-!
# The signed complex of two subsets

With a coherent system of orientations the rigid strips between the common points of two subsets of
a manifold have signs, and their numbers are the matrix of an endomorphism over every commutative
ring.  The differential of Floer data over the ring is the case of two Lagrangian submanifolds and
compatible structures.

## Main definitions

* `SeidelSmith.signedDifferential R o J`: the endomorphism.
* `SeidelSmith.SignedCohomology R o J deg k`: its cohomology, for degrees of the common points.

## Main results

* `SeidelSmith.differentialOver_eq_signedDifferential`: the differential of Floer data.
-/

open Set HeegaardFloer EmbeddedKahler
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The Floer differential over the ring `R` of two subsets: a common point `y` goes to the sum of
the common points `x` weighted by the signed number of rigid strips from `x` to `y`. -/
def signedDifferential (R : Type*) [CommRing R] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (↥(Tα ∩ Tβ) →₀ R) →ₗ[R] (↥(Tα ∩ Tβ) →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x : ↥(Tα ∩ Tβ),
    Finsupp.single x (o.signedCount J x y (fun _ => True) : R)

/-- The cohomology of this differential in the degree `k`, for given degrees of the points. -/
abbrev SignedCohomology (R : Type*) [CommRing R] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) (k : ℤ) : Type _ :=
  gradedCohomology (signedDifferential R o J) (fun i => Finsupp.supported R R {x | deg x.1 = i}) k

/-- The differential of Floer data over a ring is the signed one. -/
theorem differentialOver_eq_signedDifferential {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E}
    {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    D.differentialOver R o = signedDifferential R o D.J :=
  rfl

end SeidelSmith
