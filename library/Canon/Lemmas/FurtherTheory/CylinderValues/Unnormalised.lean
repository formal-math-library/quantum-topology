/-
The unnormalised LMO invariant of a cylinder over the disc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCylinders
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.EmptyTangle
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# The unnormalised invariant over the disc

The diagram of the empty tangle has no slab.  So the cylinder over the disc that it presents has the
empty diagram as a value of the unnormalised LMO invariant, for every series in place of an
associator.

## Main results

* `FurtherTheory.CylinderValues.exists_isUnnormalizedLMOValue_disc`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie StrandChord Jacobi LMOExamples
open AlgebraicTopology

/-- The surface without handles has no first homology. -/
theorem subsingleton_firstHomology_disc : Subsingleton (firstHomology (standardSurface 0)) := by
  obtain ⟨F, -⟩ := id identity_zero_equivalent_cube
  have : Subsingleton (firstHomology (Cobordism.identity 0).carrier) :=
    (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 F
      ).toLinearEquiv.toEquiv.subsingleton_congr.2 subsingleton_firstHomology_cube
  exact (Cobordism.firstHomologyMap_identity_ends 0).1.1.subsingleton

/-- **A cylinder over the disc** has the empty diagram as unnormalised value, for every series. -/
theorem exists_isUnnormalizedLMOValue_disc (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    ∃ (x : Cylinder 0) (M : Cobordism 0 0), Quot.mk _ M = x.1 ∧
      IsUnnormalizedLMOValue Φ 1 1 M (1 : JacobiSeries ℚ (ArcIndex 0 0)) := by
  obtain ⟨M, hM⟩ := BottomTopTangle.exists_presents emptyTangle
  have : ContractibleSpace emptyTangle.carrier :=
    convex_standardCube.contractibleSpace (nonempty_interior_standardCube.mono interior_subset)
  have hsub : Subsingleton (firstHomology M.carrier) := by
    obtain ⟨j, hj, hr, -⟩ := id hM
    exact (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
      (hj.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans (by simp [BottomTopTangle.exterior] :
        emptyTangle.exterior = Set.univ))).trans (Homeomorph.Set.univ _)))
      ).toLinearEquiv.toEquiv.subsingleton_congr.2
        (subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _)
  have hsurf := subsingleton_firstHomology_disc
  have hb : ∀ u : firstHomology (standardSurface 0) → firstHomology M.carrier,
      Function.Bijective u := fun u =>
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have hk : IsSurgeryValue Φ (g := 0) (f := 0) (k := 0) noStrands 0
      (1 : JacobiSeries ℚ (ArcIndex 0 0)) := by
    refine ⟨by simp, emptySeries _, ?_, ?_, ?_⟩
    · unfold QTangleDecomposition.integralNu QTangleDecomposition.withNu
      rw [compositeValue_eq_one noStrands Φ fun j => j.elim0, Finset.univ_eq_empty,
        Finset.toList_empty, List.map_nil, List.prod_nil, mul_one]
      exact isSymmetrizedLift_emptySeries _
    · rw [ofOpenSeries_emptySeries]
      exact isGaussianAlong_one_of_isEmpty _
    · rw [ofOpenSeries_emptySeries, gaussianIntegralAlong_one_of_isEmpty, signatureFactor]
      simp [Matrix.posInertia, Matrix.negInertia]
  exact ⟨Cylinder.mk M ⟨hb _, hb _, LinearMap.ext fun _ => Subsingleton.elim _ _⟩, M, rfl,
    emptyTangle, hM, isHomologyCube_emptyTangle, 0, emptyFramedTangle, 0, noStrands,
    ⟨isHomologyCube_emptyTangle, isSurgeryPresentation_emptyTangle⟩,
    ⟨1, one_pos, fun _ _ i => i.elim0⟩, presents_noStrands, rfl, rfl, hk⟩

end FurtherTheory.CylinderValues

end
