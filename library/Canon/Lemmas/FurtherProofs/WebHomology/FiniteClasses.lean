/-
The instanton homology of a web has finitely many generators.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FiniteClasses
import Canon.Lemmas.FurtherProofs.WebHomology.FiniteLifts

/-!
# Finitely many generators of the homology of a web

A bundle over the bifold of a web beside a Hopf link has finitely many lifts over the marked ball,
so good data have finitely many classes of critical connections.

## Main result

* `FurtherProofs.WebHomology.finite_criticalClass`
-/

open InstantonWeb

namespace FurtherProofs.WebHomology

/-- **The instanton homology of a web** has finitely many generators. -/
theorem finite_criticalClass {K : Web} (a : SharpData K) : Finite a.data.CriticalClass := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by simp)
  exact Orbifold.Official.finite_criticalClass a.data.convex_domain
    fun P => exists_finite_lifts a.ball.2 P

end FurtherProofs.WebHomology
