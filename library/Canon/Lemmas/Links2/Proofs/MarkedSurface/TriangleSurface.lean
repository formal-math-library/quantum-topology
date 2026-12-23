/-
The disc with three marked points of the proofs and the official triangles.
-/
import Canon.Lemmas.Links2.MarkedSurface.CirclePoints
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Published2.MarkedSurface.Polygon
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The triangle as a marked surface

The triangle of the proofs is the closed unit disc with the boundary points west, east and north as
marked points.  It is an official `3`-gon, and the official `3`-gons are the spaces with marked
points that are homeomorphic to it.

## Main results

* `Published2.Links.MarkedTriangle.isPolygon_iff`
-/

open Metric Set

namespace Published2.Links.MarkedTriangle

open Published2.MarkedSurface (IsPolygon)

/-- The disc of the proofs is the closed unit disc of the complex plane. -/
theorem exists_discHomeomorph : ∃ d : Canon.SmoothDisc ≃ₜ closedBall (0 : ℂ) 1,
    ∀ z, ‖(d z : ℂ)‖ = ‖z.val‖ := by
  have h := Complex.orthonormalBasisOneI.repr.symm.norm_map
  exact ⟨Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype (p := fun v => ‖v‖ ≤ 1)
    (q := fun z => z ∈ closedBall (0 : ℂ) 1)
    fun v => by rw [mem_closedBall_zero_iff, ← h v]; rfl, fun z => h z.val⟩

/-- The triangle of the proofs is an official `3`-gon. -/
theorem isPolygon_triangleSurface : IsPolygon Canon.triangleSurface.marked 3 := by
  obtain ⟨d, hd⟩ := exists_discHomeomorph
  refine ⟨?_, d, fun p hp => (hd p).trans ((Canon.SmoothDisc.norm_eq_one_iff p).2 ?_)⟩
  · classical
    show Canon.SmoothDisc.trianglePoints.card = 3
    have h : ∀ {z w : Canon.SmoothDisc} (i : Fin 2), z.val i ≠ w.val i → z ≠ w :=
      fun i h e => h (by rw [e])
    exact Finset.card_eq_three.2 ⟨.point (-1) 0, .point 1 0, .point 0 1, h 0 (by norm_num),
      h 0 (by norm_num), h 0 (by norm_num), by rw [Canon.SmoothDisc.trianglePoints]⟩
  · rcases Canon.SmoothDisc.mem_trianglePoints.1 hp with h | h | h <;> simp [h]

/-- **The triangle.**  A space with a finite set of marked points is an official `3`-gon exactly
when a homeomorphism carries it to the triangle of the proofs, marked points to marked points. -/
theorem isPolygon_iff {S : Type*} [TopologicalSpace S] {M : Finset S} :
    IsPolygon M 3 ↔
      ∃ e : S ≃ₜ Canon.triangleSurface.carrier, e '' M = Canon.triangleSurface.marked := by
  classical
  obtain ⟨hn, f, hf⟩ := isPolygon_triangleSurface
  constructor
  · rintro ⟨h, e, he⟩
    obtain ⟨φ, hφ⟩ := CirclePoints.exists_homeomorph_closedBall (V := M.image e)
      (W := Canon.triangleSurface.marked.image f)
      (by rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ f.injective, h, hn])
      (by simpa using he) (by simpa using hf)
    refine ⟨(e.trans φ).trans f.symm, ?_⟩
    rw [Finset.coe_image, Finset.coe_image] at hφ
    change (fun x => f.symm (φ (e x))) '' M = _
    rw [← image_image (fun y => f.symm (φ y)) e, ← image_image f.symm φ, hφ, image_image]
    simp
  · rintro ⟨e, he⟩
    refine ⟨?_, e.trans f, fun p hp => hf _ (Finset.mem_coe.1 (he.subset (mem_image_of_mem e hp)))⟩
    rw [← hn, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← he,
      Set.ncard_image_of_injective _ e.injective]

end Published2.Links.MarkedTriangle
