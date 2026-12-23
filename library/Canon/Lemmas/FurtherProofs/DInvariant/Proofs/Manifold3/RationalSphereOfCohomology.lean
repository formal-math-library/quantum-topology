import Canon.Lemmas.CassonGordon.SliceCover.CompactRetract
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CassonGordon.SliceCover.CoverPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.KroneckerBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SingularHomology.IntToRat
import Canon.Manifold3.RationalHomologySphere
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Have

/-!
# A criterion for rational homology spheres

A closed connected three-manifold without rational cohomology in degree one is a rational
homology sphere: its first integral homology is finitely generated and each class is torsion.

## Main results

*
  `FurtherProofs.DInvariant.Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one`
  -/

open scoped Manifold ContDiff

open CategoryTheory AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- A closed connected three-manifold without first rational cohomology is a rational homology
sphere. -/
theorem isRationalHomologySphere_of_subsingleton_singularCohomologyB_one {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [Subsingleton (singularCohomologyB ℚ M ℚ 1)] :
    IsRationalHomologySphere (𝓡 3) M := by
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  have := CassonGordon.finite_homology_of_deformation (n := 3) (Set.univ : Set M) isCompact_univ
    ⟨fun p : unitInterval × M => p.2, continuous_snd⟩ (fun _ => rfl) (fun _ => trivial) 1
  have := subsingleton_singularHomology_rat (X := M) 1
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨n, hn, hnz⟩ := exists_int_smul_eq_zero_of_singularHomologyIntToRat_eq_zero (k := 1)
    (z := CassonGordon.intCoeffEquiv 1 M x) (Subsingleton.elim _ _)
  refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, (CassonGordon.intCoeffEquiv 1 M).injective ?_⟩
  rw [map_zero]
  refine (congrArg (CassonGordon.intCoeffEquiv 1 M) ?_).trans
    ((map_zsmul (CassonGordon.intCoeffEquiv 1 M) n x).trans hnz)
  exact int_smul_eq_zsmul
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).isModule n x

end FurtherProofs.DInvariant.Manifold3

end
