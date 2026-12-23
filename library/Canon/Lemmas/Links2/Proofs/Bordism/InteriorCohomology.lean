/-
The cohomology classes of a bordism that vanish on the boundary, in the proofs and officially.
-/
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Lemmas.Links2.Proofs.Bordism.BoundaryInclusion
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorClasses
import Canon.Published2.Bordism.InteriorCohomology

/-!
# The classes of a surface that vanish on the boundary

The first real cohomology of a space is made of additive maps on first homology in the proofs, and
of cocycles officially; `AlgebraicTopology.otherRealCohomologyEquiv` is the natural isomorphism.
For a bordism between closed curves it carries the official interior cohomology of degree one to the
subspace `Canon.Bordism.interiorCohomology`.

## Main statement

* `Published2.Links.Bordism.map_interiorCohomology`
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Bordism

/-- The classes that a continuous map takes to zero are the same in both first real cohomologies. -/
theorem map_ker_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f)).map
        (otherRealCohomologyEquiv B).toLinearMap =
      LinearMap.ker (Canon.RealFirstCohomology.map f) := by
  ext u
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (otherRealCohomologyEquiv A).map_eq_zero_iff, otherRealCohomologyEquiv_map,
    LinearEquiv.apply_symm_apply]

/-- **The classes that vanish on the boundary agree.** For every bordism between closed curves the
natural isomorphism of the two first real cohomologies carries the official interior cohomology of
degree one onto the subspace of the proofs. -/
theorem map_interiorCohomology {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y) :
    (Published2.Bordism.interiorCohomology (official W) 1).map
        (otherRealCohomologyEquiv W.carrier).toLinearMap =
      W.interiorCohomology :=
  (map_ker_map (Published2.Bordism.boundaryInclusion (official W))).trans
    (congrArg (fun f => LinearMap.ker (Canon.RealFirstCohomology.map f))
      (ContinuousMap.ext (boundaryInclusion_official W)))

end Published2.Links.Bordism
