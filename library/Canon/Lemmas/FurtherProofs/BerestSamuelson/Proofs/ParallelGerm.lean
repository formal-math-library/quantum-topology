/-
Parallels of a knot along the germ of an annulus.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.SpaceClass

/-!
# Parallels of a knot along the germ of an annulus

A smooth map of the plane that runs along a knot in space on the first axis and leaves it on one
side gives parallels of the knot near it, framed by the direction in which they leave.

## Main definitions

* `Canon.PlatModel.IsParallelGerm`: the germ of an annulus along a knot.
* `Canon.PlatModel.germParallel`: its parallels.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-- The germ of an annulus along the knot `K`: a smooth map of period one in the first variable that
parametrises `K` for `u = 0` and is an immersion there. -/
structure IsParallelGerm (K : Canon.Knot) (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ P
  periodic : ∀ t u, P (t + 1, u) = P (t, u)
  injective : ∀ s t, P (s, 0) = P (t, 0) → ∃ k : ℤ, t = s + k
  range_eq : range (fun t => P (t, 0)) = K.1.image
  independent : ∀ t, LinearIndependent ℝ ![fderiv ℝ P (t, 0) (1, 0), fderiv ℝ P (t, 0) (0, 1)]

/-- The parallel at the distance `u` along the germ of an annulus, framed across the annulus. -/
def germParallel (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint (P (t, u)) (fderiv ℝ P (t, u) (0, 1))

end Canon.PlatModel

end
