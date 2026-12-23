import Canon.Lemmas.Links2.Proofs.MarkedSurface.IdealTriangle
import Canon.Lemmas.Skein.ThreeEdges
import Canon.Manifold.Models.ClosedBall

/-!
# The half-plane without two boundary points

The half-plane without two points of its boundary line is a disc without three points of its
boundary circle, the third being the point at infinity. So the surface with three boundary edges of
the proofs is an official ideal triangle.

## Main results

* `Published2.Links.MarkedSurface.halfPlaneTriangle`: the ideal triangle in the closed unit disc.
* `Published2.Links.MarkedSurface.exists_partialDiffeomorph_threeEdges`: it is diffeomorphic to the
  surface of the proofs.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Published2.Links.MarkedSurface

open Skein Skein.PuncturedHalfPlane

/-- The half-plane as the closed unit disc without a point, by an inversion. -/
abbrev halfPlaneChart : OpenPartialHomeomorph (ClosedBall 2) (EuclideanHalfSpace 2) :=
  ClosedBall.chart (LinearIsometryEquiv.refl ℝ _)

/-- Two points of the boundary line and the point at infinity, in the closed unit disc. -/
def halfPlaneVertex : Fin 3 → ClosedBall 2 :=
  ![halfPlaneChart.symm (bd 0), halfPlaneChart.symm (bd 3), ClosedBall.mk (ClosedBall.pole 2)
    ClosedBall.norm_pole.le]

/-- The three points are different. -/
theorem injective_halfPlaneVertex : Function.Injective halfPlaneVertex := by
  have h0 (y : EuclideanHalfSpace 2) :
      halfPlaneChart.symm y ≠ ClosedBall.mk (ClosedBall.pole 2) ClosedBall.norm_pole.le :=
    fun h => halfPlaneChart.map_target (x := y) trivial (congrArg ClosedBall.val h)
  have h1 : halfPlaneChart.symm (bd 0) ≠ halfPlaneChart.symm (bd 3) := fun h => by
    have h2 := halfPlaneChart.symm.injOn (x₁ := bd 0) trivial (x₂ := bd 3) trivial h
    have h3 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h2
    simp [bd, pt_val_one] at h3
  intro i j h
  fin_cases i <;> fin_cases j
  exacts [rfl, (h1 h).elim, (h0 _ h).elim, (h1 h.symm).elim, rfl, (h0 _ h).elim,
    (h0 _ h.symm).elim, (h0 _ h.symm).elim, rfl]

/-- The three points lie on the unit circle. -/
theorem norm_halfPlaneVertex (k : Fin 3) : ‖(halfPlaneVertex k).val‖ = 1 := by
  have h : ∀ b : ℝ, ‖(halfPlaneChart.symm (bd b)).val‖ = 1 := fun b => by
    refine (ClosedBall.chart_apply_zero_eq_zero_iff _ (halfPlaneChart.map_target trivial)).1 ?_
    rw [halfPlaneChart.right_inv trivial, bd, pt_val_zero]
  fin_cases k
  exacts [h 0, h 3, ClosedBall.norm_pole]

/-- The ideal triangle in the closed unit disc whose vertices are two points of the boundary line of
the half-plane and the point at infinity. -/
def halfPlaneTriangle : Surface.IdealTriangle (𝓡∂ 2) (ClosedBall 2) where
  isClosedDisc := exists_contMDiff_of_homeomorph (ClosedBall.orientation 2)
    Surface.closedBallComplexHomeomorphEuclidean.symm
  orientation := ClosedBall.orientation 2
  vertex := halfPlaneVertex
  vertex_injective := injective_halfPlaneVertex
  vertex_mem_boundary := fun k => by
    rw [ClosedBall.boundary_eq]
    exact norm_halfPlaneVertex k
  carrier := (range halfPlaneVertex)ᶜ
  carrier_eq := rfl
  sides := {s | ∃ x ∈ (𝓡∂ 2).boundary (ClosedBall 2) \ range halfPlaneVertex,
    s = connectedComponentIn ((𝓡∂ 2).boundary (ClosedBall 2) \ range halfPlaneVertex) x}
  mem_sides_iff _ := Iff.rfl

/-- **The half-plane without two boundary points is an official ideal triangle.** The surface with
three boundary edges of the proofs is diffeomorphic to the ideal triangle `halfPlaneTriangle` in the
closed unit disc, by a map from the half-plane to the disc. -/
theorem exists_partialDiffeomorph_threeEdges :
    ∃ e : PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) (ClosedBall 2) ∞,
      e.source = ThreeEdges.surface ∧ e.target = halfPlaneTriangle.carrier := by
  have hc := ClosedBall.chart_mem_maximalAtlas (n := 2) (LinearIsometryEquiv.refl ℝ _)
  let c := halfPlaneChart.symm.restrOpen ThreeEdges.surface ThreeEdges.surface.isOpen
  refine ⟨{ toPartialEquiv := c.toPartialEquiv
            open_source := c.open_source
            open_target := c.open_target
            contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun _ _ => trivial
            contMDiffOn_invFun := (contMDiffOn_of_mem_maximalAtlas hc).mono fun _ h => h.1 },
    univ_inter _, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hs⟩ ⟨k, rfl⟩
    have h := (ThreeEdges.mem_surface_iff _).1 hs
    fin_cases k
    exacts [h.1 (halfPlaneChart.right_inv trivial), h.2 (halfPlaneChart.right_inv trivial), hw rfl]
  · intro h
    have hw : w ∈ halfPlaneChart.source := fun h' => h ⟨2, ClosedBall.ext h'.symm⟩
    exact ⟨hw, (ThreeEdges.mem_surface_iff _).2
      ⟨fun h1 => h ⟨0, (congrArg halfPlaneChart.symm h1.symm).trans (halfPlaneChart.left_inv hw)⟩,
        fun h1 => h ⟨1, (congrArg halfPlaneChart.symm h1.symm).trans (halfPlaneChart.left_inv hw)⟩⟩⟩

end Published2.Links.MarkedSurface
