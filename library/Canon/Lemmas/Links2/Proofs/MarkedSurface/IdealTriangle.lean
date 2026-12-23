/-
Marked discs with three marked points on the boundary, and the official ideal triangles.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.DiscBoundaryArcs
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Canon.Surface.IdealTriangleOfDisc

/-!
# Ideal triangles

A marked surface is an ideal triangle in the sense of the proofs
(`Canon.MarkedSurface.IsIdealTriangle`) when it is homeomorphic to the closed disc and has three
marked points, all on its boundary.  The official ideal triangles (`Surface.IdealTriangle`) live
in a surface that is diffeomorphic to the closed disc.  As homeomorphic compact oriented surfaces
are diffeomorphic, the two notions agree: the marked points are the vertices, the punctured
surface is the ideal triangle, and its boundary edges are the sides.

## Main results

* `Published2.Links.MarkedSurface.isIdealTriangle_iff`.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.Links.MarkedSurface

/-- A compact oriented smooth surface homeomorphic to the closed disc is diffeomorphic to it. -/
theorem exists_contMDiff_of_homeomorph {D : Type} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    (o : Manifold.Orientation (𝓡∂ 2) D) (h : D ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    ∃ (Φ : D → EuclideanSpace ℝ (Fin 2)) (Ψ : EuclideanSpace ℝ (Fin 2) → D),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Φ ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Ψ (Metric.closedBall 0 1) ∧
      range Φ = Metric.closedBall 0 1 ∧ ∀ x, Ψ (Φ x) = x := by
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o
    (Manifold.ClosedBall.orientation 2) (Surface.isOfType_closedBall_complex.of_homeomorph h.symm)
    (S' := Manifold.ClosedBall 2) Surface.isOfType_closedBall_euclidean
  refine ⟨fun x => (e x).val, fun y => e.symm (Manifold.ClosedBall.mk
    (Surface.DiscBoundary.retraction y) (mem_closedBall_zero_iff.1
      (Surface.DiscBoundary.retraction y).2)), Manifold.ClosedBall.contMDiff_val.comp e.contMDiff,
    ?_, ?_, fun x => ?_⟩
  · exact e.symm.contMDiff.comp_contMDiffOn
      ((Manifold.ClosedBall.contMDiff_mk (f := Surface.DiscBoundary.discModel)
        Surface.DiscBoundary.discModel.contMDiff
        fun p => mem_closedBall_zero_iff.1 p.2).comp_contMDiffOn
        (Surface.DiscBoundary.discModel.contMDiffOn_symm.mono
          Surface.DiscBoundary.range_discModel.superset))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Manifold.ClosedBall.val (e.apply_symm_apply _)⟩
  · refine (e.symm_apply_eq).2 (Manifold.ClosedBall.ext ?_)
    exact Surface.DiscBoundary.retraction_of_norm_le (e x).norm_val_le

/-- **Ideal triangles.**  A marked surface `S` is an ideal triangle in the sense of the proofs
exactly when an official ideal triangle in the surface `S` has the orientation of `S` and the
marked points of `S` as its vertices.  Its points are then those of the punctured surface of `S`,
and its sides are the boundary edges of `S`. -/
theorem isIdealTriangle_iff (S : Canon.MarkedSurface) :
    S.IsIdealTriangle ↔ ∃ T : Surface.IdealTriangle (𝓡∂ 2) S.carrier,
      Manifold.Orientation.otherEquiv T.orientation = S.orientation ∧
      range T.vertex = (S.marked : Set S.carrier) ∧ T.carrier = S.punctured ∧
      T.sides = {b | S.IsBoundaryEdge b} := by
  constructor
  · rintro ⟨⟨h⟩, hb, hc⟩
    let v : Fin 3 → S.carrier := fun k => (S.marked.equivFinOfCardEq hc).symm k
    have hv : range v = (S.marked : Set S.carrier) := by
      ext x
      exact ⟨fun ⟨k, hk⟩ => hk ▸ ((S.marked.equivFinOfCardEq hc).symm k).2,
        fun hx => ⟨S.marked.equivFinOfCardEq hc ⟨x, hx⟩, by simp [v]⟩⟩
    refine ⟨{ isClosedDisc := exists_contMDiff_of_homeomorph
                (Manifold.Orientation.otherEquiv.symm S.orientation) h
              orientation := Manifold.Orientation.otherEquiv.symm S.orientation
              vertex := v
              vertex_injective := Subtype.val_injective.comp (Equiv.injective _)
              vertex_mem_boundary := fun k => hb (hv ▸ mem_range_self k)
              carrier := S.punctured
              carrier_eq := by rw [hv]; rfl
              sides := {b | S.IsBoundaryEdge b}
              mem_sides_iff := fun s => by rw [hv]; rfl }, Equiv.apply_symm_apply _ _, hv, rfl, rfl⟩
  · rintro ⟨T, -, hv, -, -⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hr, hl⟩ := T.isClosedDisc
    refine ⟨⟨(Surface.DiscBoundary.diffeomorph hΦ hΨ hr hl).toHomeomorph.trans
      Surface.closedBallComplexHomeomorphEuclidean.symm⟩, ?_, ?_⟩
    · rw [Canon.MarkedSurface.BoundaryMarked, ← hv]
      rintro _ ⟨k, rfl⟩
      exact T.vertex_mem_boundary k
    · rw [← Set.ncard_coe_finset, ← hv, ← image_univ, ncard_image_of_injective _ T.vertex_injective,
        ncard_univ, Nat.card_fin]

end Published2.Links.MarkedSurface
