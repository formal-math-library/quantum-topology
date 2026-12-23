/-
Links of a surface without marked points, as framed links of the thickened surface.
-/
import Canon.Published2.MarkedSkein.Unmarked

/-!
# Links of a surface without marked points

## Main results

* `Published2.Links.MarkedSkein.linkClassEquiv_eq`: the bijection of the proofs between the isotopy
  classes of links of a surface without marked points and the isotopy classes of framed links of the
  thickened surface is the official one.
-/

open Skein
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSkein

/-- **Links without end points**: for every smooth Hausdorff surface `F`, the bijection
`Skein.MarkedLinkClass.linkClassEquiv` of the proofs and the official bijection send the class of
every link of `(F, ∅)` to the class of the same framed link of `F × ℝ`. -/
theorem linkClassEquiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] :
    MarkedLinkClass.linkClassEquiv (I := I) (F := F) =
      Published2.MarkedSkein.unmarkedLinkEquiv :=
  Equiv.ext fun x => x.inductionOn fun _ => rfl

end Published2.Links.MarkedSkein
