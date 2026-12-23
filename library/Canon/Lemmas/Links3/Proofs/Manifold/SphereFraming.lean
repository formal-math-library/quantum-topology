/-
The stable framing of the sphere and the framing of the circle in the proofs are the official ones.
-/
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Published3.Manifold.SphereFraming

/-!
# Framings of spheres

The stable framing `(v, s) ↦ v + s z` of the sphere and the framing of the circle that the proofs
use are equal to the official ones.

## Main results

* `Published3.Links.SphereFraming.sphere_eq`: the stable framing of the sphere.
* `Published3.Links.SphereFraming.circle_eq`: the framing of the circle.
-/

open scoped Manifold

namespace Published3.Links.SphereFraming

/-- The stable framing of the sphere used in the proofs is the standard one. -/
theorem sphere_eq (n : ℕ) :
    HigherTangle.StableFraming.sphere n = Published3.sphereStableFraming n := by
  refine Subtype.ext (funext fun z => ContinuousLinearEquiv.ext (funext fun v => ?_))
  exact HigherTangle.StableFraming.sphere_apply z v.1 v.2

/-- The framing of the circle used in the proofs, by the determinant of the position and the tangent
vector, is the Lie framing. -/
theorem circle_eq : HigherTangle.StableFraming.circle = Published3.circleLieFraming := by
  refine Subtype.ext (funext fun z => ContinuousLinearEquiv.ext (funext fun v => ?_))
  refine (HigherTangle.circleDetMap_apply z v.1).trans (Eq.symm ?_)
  change inner ℝ (circleTangent z) (mvfderiv (𝓡 1) Subtype.val z v.1) = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [circleTangent, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

end Published3.Links.SphereFraming
