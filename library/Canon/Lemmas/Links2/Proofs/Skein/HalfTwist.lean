import Canon.Lemmas.Links2.Proofs.Skein.MapEquiv
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Curves

/-!
# The half twists of the four-punctured sphere

The proofs use a half plane without three points as their model of the sphere with four punctures.
A half twist exchanges two neighbouring points. The algebra map that the proofs attach to a power of
a half twist is the official isomorphism of the skein algebra that belongs to this diffeomorphism.

## Main definition

* `Published2.Links.SkeinAlgebra.halfTwistPow`: a power of a half twist, as a diffeomorphism.

## Main results

* `Published2.Links.SkeinAlgebra.halfTwistPow_add`: the powers of a half twist multiply.
* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_twistHom`: the maps of skein algebras agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

open Canon.Skein.FourPuncturedSphere

/-- The `k`-th power of a half twist of the half plane without three points, with its inverse, the
power of exponent `-k`. -/
def halfTwistPow (v : Fin 2) (k : ℤ) :
    markedPlane ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ markedPlane where
  toFun := twistMap v k
  invFun := twistMap v (-k)
  left_inv p := by rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]
  right_inv p := by rw [twistMap_twistMap, add_neg_cancel, twistMap_zero, id]
  contMDiff_toFun := contMDiff_twistMap v k
  contMDiff_invFun := contMDiff_twistMap v (-k)

theorem halfTwistPow_zero (v : Fin 2) : halfTwistPow v 0 = Diffeomorph.refl _ _ _ :=
  Diffeomorph.ext fun p => congrFun (twistMap_zero v) p

/-- The powers of a half twist multiply as they should. -/
theorem halfTwistPow_add (v : Fin 2) (j k : ℤ) :
    halfTwistPow v (j + k) = (halfTwistPow v k).trans (halfTwistPow v j) :=
  Diffeomorph.ext fun p => (twistMap_twistMap v j k p).symm

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The maps of skein algebras of a power of a half twist agree.** -/
theorem kauffmanBracketEquiv_twistHom (hF : Module.finrank ℝ (ℝ × ℝ) = 2) (v : Fin 2) (k : ℤ)
    (x : Canon.SkeinAlgebra orientation R A) :
    kauffmanBracketEquiv orientation hF R A (twistHom R A v k x) =
      Published2.SkeinAlgebra.mapEquiv (halfTwistPow v k)
        (preserves_ofOther (isOrientationPreserving_twistMap v k)) R A
        (kauffmanBracketEquiv orientation hF R A x) :=
  kauffmanBracketEquiv_inducedMap hF hF R A _ _ (isOrientationPreserving_twistMap v k) x

end Published2.Links.SkeinAlgebra
