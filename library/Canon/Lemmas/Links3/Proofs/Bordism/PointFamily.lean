import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms
import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Published3.Bordism.PointObject

/-!
# The point as a family of bordisms

The point of the proofs is the constant family of open unit cubes over a topological simplex.  The
official point is the open unit cube, an object of the `Γ`-object of bordisms.  Its degenerate
simplices restrict to the constant families.

## Main result

* `restrict_pointObject`: the official point restricts to the point of the proofs.
-/

open CategoryTheory Opposite HigherBord Canon.Bordism Published3.Links.ContinuousBordisms
open scoped Simplicial

namespace Published3.Links.PointFamily

/-- **The point.** The open unit cube, as a constant family over any simplex, restricts to the
family of unit cubes that is the point in the proofs. -/
theorem restrict_pointObject (n : ℕ) (a : SimplexCategory) :
    restrict (((((PBordGamma n n).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex n))).map
      (SimplexCategory.const a ⦋0⦌ 0).op (Published3.pointObject n))) =
        BordismFamily.point n a.len := by
  refine BordismFamily.ext rfl (funext fun β => Set.ext fun q => ?_)
  show (q.1.1, q.1.2, _) ∈ Total.toInf '' (Prod.snd ⁻¹' boxFamily _) ↔ q ∈ cubeFamily n a.len
  rw [Total.toInf_image_zero]
  rfl

end Published3.Links.PointFamily
