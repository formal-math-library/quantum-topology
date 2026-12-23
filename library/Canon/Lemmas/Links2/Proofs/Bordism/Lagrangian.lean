/-
Subspaces of the cohomology of the ends carried through a bordism, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Bridge.Proofs.BHMV.CupForm
import Canon.Export.TQFT.BoundaryRelation
import Canon.Other.Proofs.TQFT.Weighted.WeightedBordism
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelation

/-!
# The relation of a bordism on the cohomology of its ends

The first real cohomology of a space is made of additive maps on first homology in the proofs, and
of cocycles officially; `AlgebraicTopology.otherRealCohomologyEquiv` is the natural isomorphism.
Along it, and along the bijection `Published2.Links.Bordism.officialEquiv` of the two types of
bordisms, subspaces are carried through a bordism in the same way, and the relations of a bordism
agree.

## Main results

* `Published2.Links.Bordism.map_pushLagrangian`, `Published2.Links.Bordism.map_pullLagrangian`:
  subspaces carried forwards and backwards, in every dimension.
* `Published2.Links.Bordism.map_boundaryRelation`: the relation of a bordism of surfaces.
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}

/-- The restriction of cohomology to the incoming boundary is induced by the official inclusion of
that end. -/
theorem restrictIn_eq_map_inEnd (W : Canon.Bordism X Y) :
    W.restrictIn = Canon.RealFirstCohomology.map (official W).inEnd := by
  refine congrArg Canon.RealFirstCohomology.map (ContinuousMap.ext fun x => ?_)
  show W.inCollar (x, 0) = W.inCollar (x, Manifold.halfLineMk 0)
  rw [BordismB.halfLineMk_zero]

/-- The restriction of cohomology to the outgoing boundary is induced by the official inclusion of
that end. -/
theorem restrictOut_eq_map_outEnd (W : Canon.Bordism X Y) :
    W.restrictOut = Canon.RealFirstCohomology.map (official W).outEnd := by
  refine congrArg Canon.RealFirstCohomology.map (ContinuousMap.ext fun y => ?_)
  show W.outCollar (y, 0) = W.outCollar (y, Manifold.halfLineMk 0)
  rw [BordismB.halfLineMk_zero]

/-- **Carrying a subspace forwards.**  For a bordism of any dimension and any subspace of the first
real cohomology of its incoming end, the subspace `Canon.Bordism.pushLagrangian` of the cohomology
of the outgoing end is the official one. -/
theorem map_pushLagrangian (W : Canon.Bordism X Y)
    (L : Submodule ℝ (singularCohomologyB ℝ X.carrier ℝ 1)) :
    ((official W).pushLagrangian L).map (otherRealCohomologyEquiv Y.carrier).toLinearMap =
      W.pushLagrangian (L.map (otherRealCohomologyEquiv X.carrier).toLinearMap) := by
  rw [Canon.Bordism.pushLagrangian, restrictIn_eq_map_inEnd, restrictOut_eq_map_outEnd]
  exact map_comap_otherRealCohomology _ _ L

/-- **Carrying a subspace backwards.**  For a bordism of any dimension and any subspace of the first
real cohomology of its outgoing end, the subspace `Canon.Bordism.pullLagrangian` of the cohomology
of the incoming end is the official one. -/
theorem map_pullLagrangian (W : Canon.Bordism X Y)
    (L : Submodule ℝ (singularCohomologyB ℝ Y.carrier ℝ 1)) :
    ((official W).pullLagrangian L).map (otherRealCohomologyEquiv X.carrier).toLinearMap =
      W.pullLagrangian (L.map (otherRealCohomologyEquiv Y.carrier).toLinearMap) := by
  rw [Canon.Bordism.pullLagrangian, restrictIn_eq_map_inEnd, restrictOut_eq_map_outEnd]
  exact map_comap_otherRealCohomology _ _ L

/-- **The relation of a bordism.**  For a bordism of surfaces, the relation of
`Canon.Bordism.boundaryRelation` between the first real cohomologies of the two ends is the official
one. -/
theorem map_boundaryRelation {X Y : Canon.ClosedOrientedManifold 2} (W : Canon.Bordism X Y) :
    (Export.boundaryRelation (official W)).map
        ((otherRealCohomologyEquiv X.carrier).prodCongr
          (otherRealCohomologyEquiv Y.carrier)).toLinearMap =
      W.boundaryRelation := by
  have hin : Canon.RealFirstCohomology.map (official W).inEnd =
      Canon.RealFirstCohomology.map (Canon.FiniteGauge.inInclusion W) :=
    (restrictIn_eq_map_inEnd W).symm
  have hout : Canon.RealFirstCohomology.map (official W).outEnd =
      Canon.RealFirstCohomology.map (Canon.FiniteGauge.outInclusion W) :=
    (restrictOut_eq_map_outEnd W).symm
  ext p
  rw [Canon.Bordism.mem_boundaryRelation, ← hin, ← hout]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨otherRealCohomologyEquiv (official W).carrier c,
      (otherRealCohomologyEquiv_map _ c).symm, (otherRealCohomologyEquiv_map _ c).symm⟩
  · rintro ⟨u, hu, hu'⟩
    obtain ⟨c, rfl⟩ := (otherRealCohomologyEquiv (official W).carrier).surjective u
    exact ⟨_, ⟨c, rfl⟩, Prod.ext ((otherRealCohomologyEquiv_map _ c).trans hu)
      ((otherRealCohomologyEquiv_map _ c).trans hu')⟩

end Published2.Links.Bordism

end
