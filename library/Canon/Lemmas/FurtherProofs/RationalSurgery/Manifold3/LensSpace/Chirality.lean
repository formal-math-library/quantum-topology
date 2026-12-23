/-
Mirror images of oriented lens spaces, and a chiral lens space.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.LensSpace.Oriented

/-!
# Mirror images of oriented lens spaces

Conjugation of the second coordinate reverses the sphere, so `L(p, q)` with the opposite
orientation is `L(p, -q)`.  The lens space `L(3, 1)` differs from its mirror image: the lift of an
orientation-preserving identification with `L(3, 2)` would have degree one, against the congruence
of the degree of an equivariant map.
-/

open Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

universe u

namespace FurtherProofs.RationalSurgery.Manifold3

open _root_.Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- `ℝ⁴` has dimension `3 + 1`. -/
private theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map of the sphere of `ℝ⁴` which is a lens space projection in complex coordinates is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_of_comp_coordSphere {p : ℕ} {q : ℤ}
    {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsLensSpaceProjection I p q (π ∘ coordSphere)) :
    IsLocalDiffeomorph (𝓡 3) I ∞ π := fun y => by
  have e : (π ∘ coordSphere) ∘ coordSphere.symm = π := funext fun z =>
    congrArg π (coordSphere.toEquiv.apply_symm_apply z)
  have h' := (coordSphere.symm.isLocalDiffeomorph y).comp I M (h.1 (coordSphere.symm y))
  rwa [e] at h'

end FurtherProofs.RationalSurgery.Manifold3
