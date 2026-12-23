import Canon.Lemmas.GordonLitherland.SlopeRoots
import Canon.Lemmas.Links3.Proofs.Knot.AngleSum

/-!
# The solid angle of a link

The solid angle of a link in `ℝ³` is the sum of those of its components.  The proofs take it modulo
`4π`, and the official solid angle is a fraction of the full solid angle `4π`.

## Main result

* `Published3.Links.LinkSolidAngle.linkSolidAngle_eq`: the solid angle of a link is the sum of the
  official solid angles of its components.
-/

open Knot.GordonLitherland
open scoped Manifold

namespace Published3.Links.LinkSolidAngle

/-- Divided by `4π`, the solid angle of a link is the sum of the official solid angles of its
components, at every point of space. -/
theorem linkSolidAngle_eq {n : ℕ} (L : Knot.Link (𝓡 3) E3 n) (z : E3) :
    AddCircle.equivAddCircle (4 * Real.pi) 1 (by positivity) one_ne_zero (linkSolidAngle L z) =
      ∑ i, Published3.solidAngle (L i) z := by
  rw [linkSolidAngle, AngleSum.angleSum_eq _ (fun i => (L.contDiff i).of_le ENat.LEInfty.out)
    L.periodic]
  simp only [one_zsmul]

end Published3.Links.LinkSolidAngle
