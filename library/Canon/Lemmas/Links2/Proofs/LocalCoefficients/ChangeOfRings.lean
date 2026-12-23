import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Change of the coefficient ring of a local system of rank one

A system of local coefficients over a ring `R` is a functor to the `R`-modules. A ring homomorphism
`φ : R → S` carries it to a system over `S` by the extension of scalars. For a system of rank one,
given by a unit of `R` for each singular edge, this is the system given by the images of the units.
-/

noncomputable section

open CategoryTheory Canon

open scoped ChangeOfRings

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R S : Type} [CommRing R] [CommRing S]

/-- **Change of rings.** For every ring homomorphism, the images of the units on edges,
`EdgeTwist.mapRing`, give the extension of scalars of the system of rank one: an element `s ⊗ r` of
the fibre corresponds to the product of `s` and the image of `r`. -/
def extendScalarsIso (θ : EdgeTwist X R) (φ : R →+* S) :
    ofUnits (edgeTwistEquiv θ) ⋙ ModuleCat.extendScalars φ ≅
      ofUnits (edgeTwistEquiv (θ.mapRing φ)) :=
  letI := φ.toAlgebra
  NatIso.ofComponents (fun _ => (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso)
    fun {x y} γ => by
      refine ModuleCat.ExtendScalars.hom_ext fun (r : R) => ?_
      induction γ using _root_.Quotient.inductionOn with | _ p => ?_
      show φ ((θ.val (Hurewicz.pathSimplex p) : R) * r) * (1 : S) =
        φ (θ.val (Hurewicz.pathSimplex p) : R) * (φ r * (1 : S))
      rw [map_mul, mul_assoc]

/-- The isomorphism sends `s ⊗ r` to `s` times the image of `r`. -/
theorem extendScalarsIso_hom_app_tmul (θ : EdgeTwist X R) (φ : R →+* S) (x : FundamentalGroupoid X)
    (s : S) (r : R) :
    ((extendScalarsIso θ φ).hom.app x).hom (s ⊗ₜ[R,φ] r) = (s * φ r : S) :=
  mul_comm (φ r) s

end Published2.Links.LocalCoefficients
