/-
A cobordism capped to an integral homology sphere is Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.HomologySphere
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Cobordisms in homology spheres are Lagrangian

A cobordism between discs is Lagrangian when it has no first homology.  Its first homology is that
of the closed manifold which caps it, as the seam is a sphere.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.isLagrangian_of_isCappedBy`: the converse of
  `FiniteTypeFoundations.Cobordism.IsCappedBy.isIntegralHomologySphere`.
-/

open AlgebraicTopology Set Topology TopManifold SingularHomology FiniteTypeFoundations
open scoped Manifold

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- The model sphere has no first homology. -/
theorem subsingleton_integralH1_modelSurface_zero : Subsingleton (integralH1 (modelSurface 0 0)) := by
  obtain ⟨H, -, hs⟩ := exists_homeomorph_cube_to_ball
  let s : modelSurface 0 0 ≃ₜ Metric.sphere (0 : Space) 1 := H.subtype hs
  have : SimplyConnectedSpace (Metric.sphere (0 : Space) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (modelSurface 0 0) := s.toHomotopyEquiv.simplyConnectedSpace
  exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv

/-- **A cobordism capped to an integral homology sphere is Lagrangian.** -/
theorem isLagrangian_of_isCappedBy {M : Cobordism 0 0}
    {N : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) : M.IsLagrangian := by
  obtain ⟨i, j, hi, hj, hu, hb, hs, -⟩ := h
  obtain ⟨J, hJ⟩ := M.exists_isSeamGluing_of_capping hi hj hu hb hs
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  obtain ⟨Q₁, hQ₁, hαQ, hd₁⟩ := hJ.left.exists_deformsInto
  obtain ⟨Q₂, hQ₂, hβQ, hd₂⟩ := hJ.right.exists_deformsInto
  have hF := subsingleton_integralH1_modelSurface_zero
  have hB : Subsingleton (integralH1 standardCube) := subsingleton_firstHomology_cube
  have hbij := (homology_of_pieces (ModuleCat.of ℤ (ULift.{0} ℤ)) hJ.isClosedEmbedding_left
    hJ.isClosedEmbedding_right hJ.range_union hJ.left.isEmbedding hJ.glue
    (fun u v e => (hJ.meet u v e).imp fun _ hx => ⟨hx.1.symm, hx.2.symm⟩)
    hQ₁ hQ₂ hαQ hβQ hd₁ hd₂).2.1 ⟨fun _ _ _ => hF.elim _ _, fun y => ⟨0, hB.elim _ _⟩⟩
  obtain ⟨-, -, -, -, -, hN⟩ := hN
  have hM : Subsingleton (firstHomology M.carrier) := hbij.injective.subsingleton
  exact ⟨Subsingleton.elim _ _, le_of_eq (Subsingleton.elim _ _)⟩

end FurtherTheorems.FiniteTypeHomologySphere

end
