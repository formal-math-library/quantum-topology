import Canon.Lemmas.Topology.WedgeWellPointed
import Canon.Published2.WedgeSum

/-!
# Wedge sums of pointed spaces

`PointedTopCat.iWedge X` is the wedge sum of a family `X` of pointed spaces as a pointed space. It
is the official wedge sum of the spaces with their base points.

## Main results

* `Published2.Links.WedgeSum.homeomorph`: the wedge sums are homeomorphic.
* `Published2.Links.WedgeSum.homeomorph_pt`, `Published2.Links.WedgeSum.homeomorph_ι` and
  `Published2.Links.WedgeSum.homeomorph_sigmaToWedge`: the homeomorphism respects the base points,
  the inclusions of the summands and the maps from the disjoint union.
-/

universe u

open PointedTopCat

namespace Published2.Links.WedgeSum

variable {J : Type u} (X : J → PointedTopCat.{u})

/-- **Wedge sums agree**: for every family of pointed spaces the wedge sum of the proofs is
homeomorphic to the official one. -/
def homeomorph : (iWedge X).right ≃ₜ WedgeSum.Wedge fun j => (X j).pt where
  toFun := Quot.map (Sum.map (fun _ => PUnit.unit) id) (by
    rintro _ _ ⟨rfl, j, rfl⟩
    exact ⟨j, rfl, rfl⟩)
  invFun := Quot.map (Sum.map (fun _ => PUnit.unit) id) (by
    rintro _ _ ⟨j, rfl, rfl⟩
    exact ⟨rfl, j, rfl⟩)
  left_inv := by rintro ⟨_ | _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _⟩ <;> rfl
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_const.sumMap continuous_id))
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_const.sumMap continuous_id))

/-- The homeomorphism sends the base point to the base point. -/
theorem homeomorph_pt : homeomorph X (iWedge X).pt = WedgeSum.basePoint fun j => (X j).pt :=
  rfl

/-- **The inclusions of the summands agree.** -/
theorem homeomorph_ι (j : J) (x : (X j).right) :
    homeomorph X ((iWedge.ι X j).right x) = WedgeSum.inclusion (fun j => (X j).pt) j x :=
  rfl

/-- **The quotient maps from the disjoint union agree.** -/
theorem homeomorph_sigmaToWedge (z : Σ j, (X j).right) :
    homeomorph X (sigmaToWedge X z) = WedgeSum.ofSigma (fun j => (X j).pt) z :=
  rfl

end Published2.Links.WedgeSum
