/-
Charts of the cotangent bundle of three-space that are bent along a cone.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# Charts along a cone

Near a smooth cone `L` there is a field `N` of displacements that moves a neighbourhood of `L` onto
`L` and commutes with the scalings of the covectors.  It bends the straight chart `v ↦ x + v` at a
point `x` to one whose derivative at zero is still the identity, and in which `L` is its tangent
space if `x` is on `L`.  Maps near a given map are sections in these charts, read in the complex
frame of an almost complex structure.

## Main definitions

* `KnotContact.IsRetraction L N`: the fields of displacements.
* `KnotContact.bend N x v`: the bent chart at `x`.
* `KnotContact.nearby N J x v`: the same chart in the complex frame of `J`.
* `KnotContact.boundarySpace N J x`: the tangent space of `L` at `x` in the complex frame of `J`.
-/

open Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The displacements `N` move a neighbourhood of `L` onto `L`, are zero on `L` and commute with the
scalings of the covectors. -/
structure IsRetraction (L : Set Phase) (N : Phase → Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}
  map_scale : ∀ x : Phase, x.2 ≠ 0 → ∀ c : ℝ, 0 < c → N (scaleFibre c x) = scaleFibre c (N x)
  eq_zero : ∀ x ∈ L, N x = 0
  add_mem : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, y + N y ∈ L

/-- The chart at `x` bent by the displacements `N`. -/
def bend (N : Phase → Phase) (x v : Phase) : Phase :=
  x + v + (N (x + v) - N x - fderiv ℝ N x v)

/-- The chart at `x` bent by the displacements `N`, in the complex frame of `J`. -/
def nearby (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) (v : Vec) : Phase :=
  bend N x (complexFrame J x v)

/-- The directions at `x` that the displacements `N` keep, in the complex frame of `J`. -/
def boundarySpace (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) :
    Submodule ℝ Vec :=
  ((fderiv ℝ N x).comp (complexFrame J x)).ker

end KnotContact

end
