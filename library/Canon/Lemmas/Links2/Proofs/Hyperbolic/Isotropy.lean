/-
The rotations of the tangent space in the proofs are the official isotropy representation.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Frame
import Canon.Published2.Isotropy

/-!
# The isotropy representation

The proofs about infinitesimal rigidity give the rotation of the tangent space of hyperbolic 3-space
at the point `(0, 1)` by a formula in the entries of a matrix,
`SpineCalculus.InfinitesimalRigidity.tangentRot`. For the matrices of `SU(2)` this is the official
isotropy representation `Published2.Isotropy.isotropy`.

## Main result

* `Published2.Links.Isotropy.tangentRot_eq`
-/

open Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

namespace Published2.Links.Isotropy

/-- **The rotations agree**: for every matrix `U` of `SU(2)`, which are the matrices whose isometry
fixes the point `(0, 1)`, the formula of the proofs gives the official action of `U` on the tangent
vectors at this point. -/
theorem tangentRot_eq (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : ℂ × ℝ) :
    tangentRot (Published2.Isotropy.toSL U) v = Published2.Isotropy.isotropy U v :=
  (fderiv_moebius_basePoint (Published2.Isotropy.moebius_toSL U) v).symm

end Published2.Links.Isotropy
