/-
The velocities of the lines of a torus end.
-/
import Canon.Published3.Manifold3.TorusEnds
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The lines of a torus end

## Main result

* `Published3.TorusEndedManifold.mfderiv_line`: the velocity of a line of an end is the image of the
  direction of the height on the thickened torus.
-/

open scoped Manifold ContDiff

namespace Published3.TorusEndedManifold

universe u v

variable {ι : Type v} (M : TorusEndedManifold.{u} ι)

/-- The direction of the height on the thickened torus. -/
def up (p : (Circle × Circle) × ℝ) : TangentSpace (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) p :=
  ((0, 1) : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)

/-- The velocity of a line of an end. -/
theorem mfderiv_line (i : ι) (p : (Circle × Circle) × ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => M.torusEnd i (p.1, t)) p.2 (1 : ℝ) =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (M.torusEnd i) p (up p) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (p.1, t)) p.2
      ((0 : TangentSpace 𝓘(ℝ, ℝ) p.2 →L[ℝ] TangentSpace ((𝓡 1).prod (𝓡 1)) p.1).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
  have h2 : HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (M.torusEnd i) (p.1, p.2)
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (M.torusEnd i) p) :=
    ((M.isLocalDiffeomorph_torusEnd i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (h2.comp p.2 h1).mfderiv (1 : ℝ)

end Published3.TorusEndedManifold
