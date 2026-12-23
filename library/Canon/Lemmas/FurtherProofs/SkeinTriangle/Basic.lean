/-
The projective plane as a branched double cover of the symmetric matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneChart

/-!
# The projective plane over the symmetric matrices

The real parts of the matrices `z zᴴ`, up to multiples of the identity, are all real symmetric
matrices up to these multiples.  A vector `z` is determined by them up to phases and complex
conjugation.  So the projective plane times the positive numbers is a double cover of these
matrices, less zero.  It is branched along the matrices of rank one.

## Main definitions

* `FurtherProofs.SkeinTriangle.coneMap`: the double cover.
* `FurtherProofs.SkeinTriangle.cone`: the matrices of rank one.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)
open FurtherProofs.InstantonKnot.Circuit (share root)

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- The real part of the matrix `z zᴴ`, up to multiples of the identity: its diagonal as a complex
number and the other entries.  Here `z` has the squared length `x.1` and lies on the line `x.2`. -/
def coneMap (x : ℝ × ProjectivePlane) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  x.1 • (∑ k, (share k x.2 : ℂ) * root k,
    WithLp.toLp 2 fun k => (pairing x.2 (k + 1, k + 2)).re)

/-- The matrices `v vᵀ` for the vectors `v ≠ 0`, up to multiples of the identity. -/
def cone : Set (ℂ × EuclideanSpace ℝ (Fin 3)) :=
  {A | ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
    A = (∑ k, (v k : ℂ) ^ 2 * root k, WithLp.toLp 2 fun k => v (k + 1) * v (k + 2))}

end FurtherProofs.SkeinTriangle
