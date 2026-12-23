/-
The classes of the decorated torus with two periods, and their values on the first homology.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.PathChain

/-!
# The decorated torus with two periods

A class of the first cohomology of the torus `ℝ² / ℤ²` relative to its base point is given by
its two periods, the values `a` and `b` on the two circles: it is the sum of the class of the
first angle with the value `a` and of the class of the second angle with the value `b`.  By the
Hurewicz theorem every first homology class of the torus is the class of a loop, and the value
of the class with the periods `a` and `b` on it is `m • a + n • b`, where `m` and `n` are the
winding numbers of the two angles along the loop; the two winding numbers of a non-zero homology
class are not both zero.

## Main definitions

* `CGP.torusAngleTwo r`: the second angle of a point of the torus.
* `CGP.torusPeriodClass r a b`: the class with the periods `a` and `b`, with any coefficients.
* `CGP.torusWinding r x`: the two winding numbers of a first homology class of the torus.
* `CGP.torusComplLoopTwo r`: the loop that runs once around the second circle.
* `CGP.torusCircleOne r`, `CGP.torusCircleTwo r`: the homology classes of the two circles.
* `CGP.torusOfPeriods r a b`: the decorated torus whose class has the periods `a` and `b`.
-/

open AlgebraicTopology CategoryTheory

noncomputable section

namespace FurtherProofs.RationalSurgery.CGP

section Loop

variable {X : Type} [TopologicalSpace X]

/-- The singular simplex of a path of the Hurewicz homomorphism is the singular simplex of the
path on which cochains are evaluated. -/
theorem pathSimplex_eq_ofPath {a b : X} (γ : Path a b) :
    Hurewicz.pathSimplex γ = SingularSimplex.ofPath γ := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.toMap_ofPath, Hurewicz.pathSimplex_eq]
  change SingularSimplex.toMap (SingularSimplex.ofMap _) s = _
  rw [SingularSimplex.toMap_ofMap]
  exact Path.extend_apply γ (SingularSimplex.coord_one_mem s)

end Loop

end FurtherProofs.RationalSurgery.CGP
