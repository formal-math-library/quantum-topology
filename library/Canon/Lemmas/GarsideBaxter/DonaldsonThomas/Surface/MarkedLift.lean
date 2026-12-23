/-
Lifts of triangulations of compact surfaces with marked points.
-/
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.CollarDouble.Consumers
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# The lift of a triangulation of a marked surface

A compact surface of one type minus finitely many marked points, inside or on the boundary, is
connected, so every ideal triangulation of it has a lift to a Farey set.

## Main results

* `GarsideBaxter.DonaldsonThomas.connectedSpace_compl`: finitely many points do not disconnect.
* `GarsideBaxter.DonaldsonThomas.exists_markedLift`: the lift.
-/

open Filter Topology FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {g b : ℕ}

/-- **Finitely many points do not disconnect a compact surface.** -/
theorem connectedSpace_compl (hM : Surface.IsOfType M g b 0) {P : Set M} (hP : P.Finite) :
    ConnectedSpace ↥Pᶜ := by
  have := hM.compactSpace
  have := hM.t2Space
  have := hM.connectedSpace
  have hman := hM.isTopologicalManifold
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hman
  have hcl : IsClosed (TopManifold.boundary 2 M) := TopManifold.isClosed_boundary
  have hW := TopManifold.isPreconnected_compl_boundary hman
  have hWd := Manifold.isPreconnected_diff_finite (I := 𝓡∂ 2) (M := M)
    (E := EuclideanSpace ℝ (Fin 2)) (Module.one_lt_rank_of_one_lt_finrank (by simp))
    hcl.isOpen_compl hW
    (fun x hx => by
      rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary] at hx
      exact hx) hP
  have hdense : Dense ((TopManifold.boundary 2 M)ᶜ \ P) := by
    refine Dense.inter_of_isOpen_left ?_ (Surface.dense_compl_of_finite hP)
      hcl.isOpen_compl
    exact TopManifold.dense_compl_boundary_of_forall_exists_chart
      (fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩)
  have hne : Pᶜ.Nonempty :=
    have : Nonempty M := inferInstance
    (Surface.dense_compl_of_finite hP).nonempty
  exact isConnected_iff_connectedSpace.1 ⟨hne, hWd.subset_closure (fun x hx => hx.2)
    (fun x _ => hdense x)⟩

/-- **A triangulation of a marked surface has a lift to a Farey set.** -/
theorem exists_markedLift (hM : Surface.IsOfType M g b 0) {P : Finset M} {n : ℕ} {ι : Type*}
    (μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → ↥((P : Set M)ᶜ)) (cusp : C → Filter E)
      (T : FareySet.IdealTriangulation G p cusp ι) (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G T.label μ.side π ∧ HasFaceLifts p cusp T.label μ π := by
  have := connectedSpace_compl hM P.finite_toSet
  exact FareySet.IdealTriangulation.exists_lift_of_surface μ

end GarsideBaxter.DonaldsonThomas
