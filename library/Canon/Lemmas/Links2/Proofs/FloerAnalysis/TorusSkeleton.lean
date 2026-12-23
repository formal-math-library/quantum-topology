/-
The skeleta of a torus and generalized fat wedges.
-/
import Canon.Lemmas.FloerAnalysis.NICE.TorusSkeleton
import Canon.Published2.PointedSpace.FatWedge

/-!
# Skeleta of a torus

`FloerAnalysis.torusSkeleton n d` is the set of points of the `n`-dimensional torus with at most `d`
coordinates other than `1`.  It is the generalized fat wedge `Published2.PointedSpace.fatWedge` of
`n` circles with the base point `1`, for all `n` and `d`.

## Main results

* `Published2.Links.FloerAnalysis.torusSkeleton_eq_fatWedge`: the two sets are equal.
-/

namespace Published2.Links.FloerAnalysis

/-- **Skeleta of a torus.**  The `d`-skeleton of the torus is the generalized fat wedge of circles
with at most `d` coordinates off the base point. -/
theorem torusSkeleton_eq_fatWedge (n d : ℕ) :
    FloerAnalysis.torusSkeleton n d = PointedSpace.fatWedge (fun _ : Fin n => (1 : Circle)) d :=
  rfl

end Published2.Links.FloerAnalysis
