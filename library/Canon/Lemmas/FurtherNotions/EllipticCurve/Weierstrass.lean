import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.Lemmas.FurtherNotions.EllipticCurve.Universal

/-!
# Weierstrass curves are elliptic curves

## Main results

* `FurtherNotions.WeierstrassScheme.isEllipticCurve`: a Weierstrass curve with invertible discriminant
  is an elliptic curve.
* `FurtherNotions.WeierstrassScheme.totalBaseChange`: base change gives a morphism of elliptic curves
  over different rings.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R) [W.IsElliptic]

/-- A Weierstrass curve with invertible discriminant is an elliptic curve. -/
theorem isEllipticCurve : IsEllipticCurve (.of R) (Under.mk (zeroSection W)) :=
  ⟨isProper_structureMap W, smoothOfRelativeDimension_structureMap W,
    geometricallyConnected_structureMap W, exists_grpObj W⟩

/-- A Weierstrass curve with invertible discriminant, as an elliptic curve over its ring. -/
def total : EllipticCurve.Total.{u} := ⟨.of R, ⟨_, isEllipticCurve W⟩⟩

/-- The base change of a Weierstrass curve, as a morphism of elliptic curves. -/
def totalBaseChange (A : Type u) [CommRing A] [Algebra R A] : total (W⁄A) ⟶ total W where
  ring := CommRingCat.ofHom (algebraMap R A)
  map := baseChangeMap W A
  isPullback := isPullback_baseChangeMap W A
  zero_comp := zeroSection_baseChangeMap W A

end FurtherNotions.WeierstrassScheme
