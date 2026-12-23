/-
The closed 3-manifold spun from a planar domain, in the proofs and officially.
-/
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Canon.Published2.SpunDomain

/-!
# Spun planar domains

The official `Published2.spunDomain V f` is defined for every function `f` and every normed space
`V`.  The proofs spin the domain `f ≤ 0` of the plane, for a defining function `f`; their closed
3-manifold `Manifold.SpunDomain.IsDefining.Carrier` is the official set for the plane `V`.

## Main results

* `Published2.Links.SpunDomain.homeomorph`: the homeomorphism between the two.
* `Published2.Links.SpunDomain.range_val`: the manifold of the proofs as a subset of `ℝ² × ℝ²`.
-/

noncomputable section

namespace Published2.Links.SpunDomain

open Manifold.SpunDomain (Plane IsDefining)

variable {f : Plane → ℝ} (h : IsDefining f)

/-- **Spun planar domains agree.**  For every defining function `f` the manifold of the proofs is
the official spun domain of `f`, with the plane as the space of the vectors. -/
def homeomorph : h.Carrier ≃ₜ spunDomain Plane f :=
  Homeomorph.refl _

/-- The homeomorphism keeps the place of every point in `ℝ² × ℝ²`. -/
@[simp] theorem coe_homeomorph (x : h.Carrier) : (homeomorph h x : Plane × Plane) = h.val x :=
  rfl

/-- The manifold of the proofs lies in `ℝ² × ℝ²` as the official spun domain. -/
theorem range_val : Set.range h.val = spunDomain Plane f :=
  Subtype.range_val

end Published2.Links.SpunDomain
