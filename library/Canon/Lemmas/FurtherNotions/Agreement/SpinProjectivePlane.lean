/-
The tangent bundle of the complex projective plane has no spin structure.
-/
import Canon.Lemmas.FurtherNotions.Agreement.SpinStructure
import Canon.Lemmas.FurtherNotions.SpinReduction.ProjectivePlane

/-!
# The complex projective plane has no spin structure

For each orientation of the complex projective plane there is no homomorphism from the fundamental
group of the bundle of positive frames to `{1, -1}` with value `-1` on rotations.  Such homomorphisms
correspond to the spin structures on the tangent bundle, in the sense of Davis and Kirk, that give
the orientation.

## Main results

* `FurtherNotions.VectorBundleSpinStructure.not_induces_projectivePlane`: no spin structure on the
  tangent bundle of the complex projective plane gives an orientation of it.
-/

open scoped Manifold
open Kirby

universe u

namespace FurtherNotions.VectorBundleSpinStructure

/-- **The complex projective plane is not spin**: a spin structure on its tangent bundle gives no
orientation. -/
theorem not_induces_projectivePlane
    (σ : VectorBundleSpinStructure.{u} (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : ProjectivePlane → Type _))
    (o : Manifold.Orientation (𝓡 4) ProjectivePlane) : ¬ σ.Induces o.toFun := fun hσ => by
  obtain ⟨p, -⟩ := σ.principal.surjective_proj (ProjectivePlaneSpin.pt 1)
  have := ProjectivePlaneSpin.connectedSpace
  obtain ⟨Φ, -⟩ := exists_equiv_spinStructureB.{0, 0, 0, u} (σ.frame hσ p)
  exact (ProjectivePlaneSpin.isEmpty_spinStructureB o _).false (Φ.symm (Quot.mk _ ⟨σ, hσ⟩))

end FurtherNotions.VectorBundleSpinStructure
