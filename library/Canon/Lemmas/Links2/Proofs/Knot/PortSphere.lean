/-
Links of the 3-sphere that come from links of space: official version and ported proofs.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Links2.Proofs.Knot.PortLink
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic

/-!
# Links of space as links of the 3-sphere

The ported proofs on surgery and coverings regard a link of `ℝ³` as a subset of the unit sphere of
`ℝ⁴`.  The official `Knot.Link.toSphere` is a parametrized link of that sphere.

## Main results

* `Published2.Links.PortLink.toSphereThree_eq`: the two inverse stereographic projections are equal.
* `Published2.Links.PortLink.carrier_toSphere`: the subset is the image of the official link.
-/

open scoped Manifold

namespace Published2.Links.PortLink

/-- The inverse stereographic projection `ℝ³ → S³` of the ported proofs is the official one. -/
theorem toSphereThree_eq : Port.toSphereThree = Knot.stereoInv := by
  funext p
  refine Subtype.ext ?_
  rw [Knot.stereoInv_apply, Knot.norm_sq_eq_sum_three]
  rfl

/-- The subset of the 3-sphere given by a link of `ℝ³` is the set of points covered by the official
link of the 3-sphere, for every link. -/
theorem carrier_toSphere (L : Port.Link) : (linkEquiv L).2.toSphere.carrier = L.sphereImage := by
  rw [Knot.Link.toSphere, Knot.Link.carrier_map, carrier_linkEquiv, ← toSphereThree_eq]
  rfl

end Published2.Links.PortLink
