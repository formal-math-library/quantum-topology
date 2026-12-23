/-
The piecewise linear homeomorphism of two triangulations of a bordism with the same boundary,
homotopic to the identity relative to the boundary.
-/
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.PLMapRel
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.BordismMap

/-!
# Two triangulations of a bordism, compared relative to the boundary

Topological triangulations of a 3-dimensional bordism which agree on the boundary are piecewise
linearly homeomorphic by a map which is homotopic to the identity relative to the boundary.

## Main results

* `FieldTheoryResults.HQFTComparison.exists_plHomeomorph_rel`: the homeomorphism.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT
open FieldTheoryResults.Orbifold (BoundaryMatch)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {T S : TriangulationB W.carrier}

/-- **The comparison in a bordism, relative to the boundary.** -/
theorem exists_plHomeomorph_rel [Nonempty W.carrier]
    (D : BoundaryMatch T S ((𝓡∂ (2 + 1)).boundary W.carrier)) :
    ∃ (g : Canon.PLHomeomorph T.complex S.complex)
      (cc : C(T.complex.stdRealization, S.complex.stdRealization)),
      (∀ y, (cc y : Fin S.numVertices → ℝ) = g.toFun y.1) ∧
        (∀ y, T.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W.carrier →
          S.toHomeomorph (cc y) = T.toHomeomorph y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, W.carrier)).HomotopicRel
          ((S.toHomeomorph : C(S.complex.stdRealization, W.carrier)).comp cc)
          (T.toHomeomorph ⁻¹' (𝓡∂ (2 + 1)).boundary W.carrier) := by
  let : ChartedSpace (EuclideanHalfSpace 3) W.carrier := W.chartedSpace
  have : IsManifold (𝓡∂ 3) 1 W.carrier :=
    have : IsManifold (𝓡∂ 3) ∞ W.carrier := W.isManifold
    IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have : SecondCountableTopology W.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  obtain ⟨μ⟩ := Manifold3.nonempty_rOrientation_compl_boundary (N := W.carrier) ⟨W.orientation⟩
  obtain ⟨q, cq, hq, hcq, hfix, hH⟩ := exists_plMap_rel
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
    Canon.manifoldBoundary_eq_boundary.symm μ
    ((𝓡∂ (2 + 1)).isClosed_boundary (n := 1) (by simp)) D
  set K := (⟨T.numVertices, T.complex, T.toHomeomorph⟩ :
    Canon.Triangulation W.carrier).geometricComplex
  have hK : K.space = T.complex.stdRealization := Canon.Triangulation.space_geometricComplex _
  obtain ⟨r, hr, hinv⟩ := Canon.Ends.exists_symm_space (L := K)
    (Canon.Triangulation.finite_faces_geometricComplex _) (f := q) (by rw [hK]; exact hq)
  rw [hK] at hr hinv
  exact ⟨⟨q, r, hq.bijOn.mapsTo, hr.bijOn.mapsTo, hinv.1, hinv.2, hq.isPiecewiseAffineOn,
    hr.isPiecewiseAffineOn⟩, cq, hcq, hfix, hH⟩

end FieldTheoryResults.HQFTComparison

end
