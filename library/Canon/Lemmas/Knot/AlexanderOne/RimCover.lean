/-
The infinite cyclic covering of the exterior of thin tori.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Knot.AlexanderOne.Rim
import Canon.Lemmas.TopManifold.LocalConnectivity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The covering of the exterior of thin tori

If an open set `U` of `ℝ⁴` is path connected with infinite cyclic fundamental group, so is its
exterior of thin tori, which therefore has a simply connected covering with deck group `ℤ`.

## Main results

* `Knot.AlexanderOne.Rim.pathConnectedSpace_exterior`,
  `Knot.AlexanderOne.Rim.nonempty_mulEquiv_int_exterior`: the group of the exterior.
* `Knot.AlexanderOne.Rim.exists_cover`: the covering.
-/

open Set Topology
open scoped Manifold ContinuousMap

noncomputable section

namespace Knot.AlexanderOne.Rim

variable {ι : Type*} [Finite ι] {U : Set (EuclideanSpace ℝ (Fin 4))}
  {ρ : ι → OpenPartialHomeomorph TopManifold.Compression.Coords (EuclideanSpace ℝ (Fin 4))}
  (hρ : ∀ i, IsRim (ρ i) U)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

include hρ hd in
/-- The exterior is path connected when `U` is. -/
theorem pathConnectedSpace_exterior [PathConnectedSpace U] :
    PathConnectedSpace (exterior U ρ) := by
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_exterior hρ hd
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨z⟩ := (inferInstance : Nonempty U)
  refine ⟨⟨e.invFun z⟩, fun a b => ?_⟩
  have h : ∀ u, Joined (e.invFun (e.toFun u)) u := fun u => ⟨H.evalAt u⟩
  exact ((h a).symm.trans ((PathConnectedSpace.joined (e.toFun a) (e.toFun b)).map
    e.invFun.continuous)).trans (h b)

include hρ hd in
/-- The exterior has infinite cyclic fundamental group when `U` has. -/
theorem nonempty_mulEquiv_int_exterior
    (hπ : ∀ x : U, Nonempty (FundamentalGroup U x ≃* Multiplicative ℤ)) (x : exterior U ρ) :
    Nonempty (FundamentalGroup (exterior U ρ) x ≃* Multiplicative ℤ) := by
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_exterior hρ hd
  let E : FundamentalGroupoid (exterior U ρ) ≌ FundamentalGroupoid U :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  obtain ⟨f⟩ := hπ (E.functor.obj (FundamentalGroupoid.mk x)).as
  exact ⟨(E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)).trans f⟩

include hρ hd in
/-- **The covering.**  The exterior has a simply connected covering with deck group `ℤ`. -/
theorem exists_cover (hU : IsOpen U) [PathConnectedSpace U]
    (hπ : ∀ x : U, Nonempty (FundamentalGroup U x ≃* Multiplicative ℤ)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction (Multiplicative ℤ) E)
      (p : E → exterior U ρ), IsQuotientCoveringMap p (Multiplicative ℤ) ∧
        SimplyConnectedSpace E := by
  let _ := Manifold.SubdomainChart.chartedSpace (exists_subdomainChart hρ hd hU)
  have := pathConnectedSpace_exterior hρ hd
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4) (exterior U ρ)
  obtain ⟨x⟩ := (inferInstance : Nonempty (exterior U ρ))
  obtain ⟨f⟩ := nonempty_mulEquiv_int_exterior hρ hd hπ x
  obtain ⟨E, tE, aE, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      (β := (f.trans (MulEquiv.inv' _)).toMonoidHom)
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 4) (exterior U ρ))
  refine ⟨E, tE, aE, p, hp, hp.simplyConnectedSpace_of_bijective e ?_⟩
  rw [he]
  exact (f.trans (MulEquiv.inv' _)).bijective

end Knot.AlexanderOne.Rim
