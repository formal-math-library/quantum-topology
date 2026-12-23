/-
The homeomorphism of torus knot complements used for the trefoils is the published one.
-/
import Canon.Lemmas.APolynomial.TrefoilKnots
import Canon.Published2.TorusKnotMirror

/-!
# The complements of a torus knot and of its mirror image

The A-polynomial of the left-handed trefoil is found with a homeomorphism between the complements
of `T(p, -q)` and `T(p, q)`, the restriction of a linear isometry of `ℝ⁴`.  It is the homeomorphism
`Published2.TorusKnotMirror.complementHomeomorph`, the restriction of `(z, w) ↦ (z, w̄)`.

## Main results

* `Published2.Links.TorusKnotMirror.sphereConjSnd_eq_reflection`: the two reflections of the
  3-sphere are equal.
* `Published2.Links.TorusKnotMirror.complementMirror_eq_complementHomeomorph`: the two
  homeomorphisms of the complements are equal, for all coprime `p` and `q`.
-/

namespace Published2.Links.TorusKnotMirror

/-- The conjugation of the second complex coordinate, defined as a linear isometry of `ℝ⁴`
restricted to the unit sphere, is the reflection `(z, w) ↦ (z, w̄)` of the 3-sphere. -/
theorem sphereConjSnd_eq_reflection :
    Knot.sphereConjSnd = Published2.TorusKnotMirror.reflection := by
  ext x i
  fin_cases i <;> rfl

/-- For all coprime `p` and `q`, the homeomorphism from the complement of the torus knot `T(p, -q)`
to the complement of `T(p, q)` that is used for the trefoils is equal to the homeomorphism between
the complements of a torus knot and its mirror image. -/
theorem complementMirror_eq_complementHomeomorph (p q : ℤ) (h : Int.gcd p q = 1) :
    Knot.TorusKnotTube.complementMirror p q h (Int.gcd_neg.trans h) =
      Published2.TorusKnotMirror.complementHomeomorph p q h := by
  ext x : 2
  exact congrArg (fun e => e x.1) sphereConjSnd_eq_reflection

end Published2.Links.TorusKnotMirror
