import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TwoThree
import Canon.Lemmas.Links2.DualSpine.Butterfly

/-!
# The butterfly in barycentric coordinates

`TetrahedralGluing.butterflySet` describes the butterfly of a tetrahedron by its barycentric
coordinates: the largest of them is attained twice. `Published2.DualSpine.butterfly` is a union of
triangles of the barycentric subdivision.

## Main results

* `Published2.Links.DualSpine.butterflySet_eq`: for the standard simplex the two agree.
-/

namespace Published2.Links.DualSpine

/-- **The butterflies agree**: in barycentric coordinates the butterfly of a tetrahedron is
`TetrahedralGluing.butterflySet`. -/
theorem butterflySet_eq :
    TetrahedralGluing.butterflySet =
      Published2.DualSpine.butterfly fun i => (Pi.single i 1 : Fin 4 → ℝ) :=
  Set.ext fun x => (Published2.DualSpine.mem_butterfly_single_iff x).symm

end Published2.Links.DualSpine
