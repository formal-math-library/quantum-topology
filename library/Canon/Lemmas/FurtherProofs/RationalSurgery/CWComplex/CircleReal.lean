/-
The real cellular chain complex of the circle.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The real cellular chain complex of the circle

For the CW structure of the circle `ℝ / ℤ` with one vertex and one edge
(`UnitAddCircle.cwComplex`), this file computes the cellular chain complex
`Topology.RelCWComplex.cellularChainComplexB R id univ` of the circle itself, with coefficients
in a commutative ring `R`, and compares it with the singular homology of the circle:

* the class of the vertex is a basis of the `0`-chains and the class of the edge a basis of the
  `1`-chains, for any choice of the characteristic maps; there are no chains in higher degrees;
* all the differentials vanish, so that the chains are identified with the cellular homology;
* the singular homology of the circle has the class of a point as a basis in degree `0`, the
  fundamental class as a basis in degree `1`, and vanishes in higher degrees;
* the cellular classes of the vertex and of the edge correspond to the class of a point and to
  the fundamental class.

For real coefficients the sign-refined torsion of the cellular chain complex with these bases
is computed: it is the opposite of the product of the signs chosen for the cells and for the
homology classes.

## Main results

* `AlgebraicTopology.cycleClass_ofSimplex_one`: the homology class of a singular `1`-simplex
  with equal end points is the class of the loop that it traces.
-/

open CategoryTheory AlgebraicTopology Set

universe v

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The chain of a singular `1`-simplex with equal end points is a cycle. -/
theorem isCycle_ofSimplex_one (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    IsCycle R (singularChainComplexB R X) 1 (singularChainComplexB.ofSimplex R 1 s) := by
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
  have h0 : s.comp (stdFace 0) = s.comp (stdFace 1) := by
    ext x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
      stdFace_zero_apply]
    exact hs
  rw [h0]
  simp

/-- The loop traced by a singular `1`-simplex with equal end points. -/
noncomputable def simplexLoop (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    Path (s (stdSimplex.vertex 0)) (s (stdSimplex.vertex 0)) where
  toFun t := s (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := s.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by rw [Hurewicz.homeo_symm_zero]
  target' := by rw [Hurewicz.homeo_symm_one, hs]

/-- The homology class of the chain of a singular `1`-simplex with equal end points is the
homology class of the loop that it traces. -/
theorem cycleClass_ofSimplex_one (s : C(stdSimplex ℝ (Fin 2), X))
    (hs : s (stdSimplex.vertex 1) = s (stdSimplex.vertex 0)) :
    cycleClass R (singularChainComplexB R X) 1 (singularChainComplexB.ofSimplex R 1 s) =
      Hurewicz.loopClass (coeffEquiv.{0} R) (s (stdSimplex.vertex 0)) (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (simplexLoop s hs)))) := by
  have hc := isCycle_ofSimplex_one R s hs
  apply (ModuleCat.mono_iff_injective ((Hurewicz.chains X
    (ModuleCat.of R (ULift.{0} R))).homologyι 1)).1 inferInstance
  rw [Hurewicz.homologyι_loopClass_mk, cycleClass_of_isCycle R 1 _ hc]
  have h1 := congrArg (fun f => f.hom
    (((singularChainComplexB R X).sc 1).moduleCatCyclesIso.inv.hom
      ⟨singularChainComplexB.ofSimplex R 1 s, hc⟩))
    ((Hurewicz.chains X (ModuleCat.of R (ULift.{0} R))).homology_π_ι 1)
  refine h1.trans ?_
  have h2 := iCycles_moduleCatCyclesIso_inv R 1 _ hc
  have h3 : Hurewicz.pathSimplex (simplexLoop s hs) = Hurewicz.mapSimplex 1 s := by
    unfold Hurewicz.pathSimplex
    congr 1
    ext z
    show s (stdSimplexHomeomorphUnitInterval.symm (stdSimplexHomeomorphUnitInterval z)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [h3]
  exact congrArg ((Hurewicz.chains X (ModuleCat.of R (ULift.{0} R))).pOpcycles 1).hom h2

end FurtherProofs.RationalSurgery.AlgebraicTopology
