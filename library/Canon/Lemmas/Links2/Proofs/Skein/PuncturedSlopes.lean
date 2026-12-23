/-
The curves of the once-punctured torus and the modular group in its skein algebra.
-/
import Canon.Lemmas.Links2.Proofs.Skein.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSlopes
import Canon.Published2.PuncturedTorusSkein

/-!
# Slopes in the skein algebra of the once-punctured torus

The proofs have a class of every coprime slope in the skein algebra of the once-punctured torus, and
an automorphism of this algebra for every integral matrix of determinant one.  The isomorphism with
the official skein algebra, which moves the puncture to `(1, 1)`, takes them to the official classes
and to the official action of `SL(2, ℤ)`.

## Main results

* `Published2.Links.TorusCurves.puncturedSkeinEquiv_slopeClass`
* `Published2.Links.TorusCurves.puncturedSkeinEquiv_puncturedLinear`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.TorusCurves

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **Classes of slopes.**  For coprime `p` and `q` the class of the slope `(p, q)` in the proofs is
the official element labelled `(p, q)`. -/
theorem puncturedSkeinEquiv_slopeClass {p q : ℤ} (h : IsCoprime p q) :
    puncturedSkeinEquiv A (Canon.Skein.Torus.slopeClass A h) =
      PuncturedTorusSkein.slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
        R A (p, q) :=
  (puncturedSkeinEquiv_curve A _).trans (congrArg _ (image_puncturedLine p q h))

/-- **The action of the modular group.**  The automorphism of the skein algebra given in the proofs
by an integral matrix of determinant one is the official action of this matrix. -/
theorem puncturedSkeinEquiv_puncturedLinear {a b c d : ℤ} (h : a * d - b * c = 1)
    (x : Canon.SkeinAlgebra Canon.Skein.Torus.puncturedOrientation R A) :
    puncturedSkeinEquiv A (Canon.Skein.Torus.puncturedLinear A h x) =
      PuncturedTorusSkein.linearAction
        (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) R A
        ⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩ (puncturedSkeinEquiv A x) := by
  refine (puncturedSkeinEquiv_puncturedSymmetry A h _ x).trans ?_
  rfl

end Published2.Links.TorusCurves
