/-
The birth of a circle where a plane diagram leaves room.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.BirthAt
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.GrownPlane

/-!
# Room for a circle

A region of a plane diagram that contains a disc of radius `2` has room for the unit circle in the
middle of this disc, and for its birth.

## Main results

* `FurtherNotions.ShowsRegions.diagram_notMem`: the diagram does not meet its regions.
* `FurtherNotions.Grown.exists_birth`: the frame with the circle, and its birth.
-/

open BarNatan Diagram Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

variable {b : Bool} {P Q : OrientedTangleDiagram []} {r : Fin P.regions} {Z : Frame P.toCode}
  {C : Fin P.regions → Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}

theorem ShowsRegions.diagram_notMem (hC : ShowsRegions P Z C) (i θ) : Z.diagram i θ ∉ C r := by
  obtain ⟨q, -, hq⟩ := hC.2.1 r
  exact fun h => connectedComponentIn_subset _ _ (hq.subset h) (mem_iUnion.2 ⟨i, θ, rfl⟩)

theorem ShowsRegions.link_notMem (hC : ShowsRegions P Z C) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Z.link.carrier) : vertProj x ∉ C r := by
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  exact Z.isProjectionOf.1 i θ ▸ hC.diagram_notMem i θ

/-- In a region with a disc of radius `2` the circle around its centre can be born. -/
theorem Grown.exists_birth (G : Grown b P Q r) (hC : ShowsRegions P Z C)
    (hr : Metric.closedBall p 2 ⊆ C r) :
    ∃ (K : Frame (OrientedTangleDiagram.circles 1 fun _ => b).toCode)
      (h : K.diagram.Apart Z.diagram) (C' : Fin Q.regions → Set (EuclideanSpace ℝ (Fin 2)))
      (B : LinkCobordism Z.link (K.beside G.codeUnion Z h).link),
      ShowsRegions Q (K.beside G.codeUnion Z h) C' ∧
        (∀ a, C' (G.region a) = C a \ Metric.closedBall p 1) ∧
        ∀ x t, (x, t) ∈ B.carrier ↔
          x ∈ Z.link.carrier ∨ IsLevel (capProfile t) (x - toR3 p) := by
  obtain ⟨K, S, hn, hK, hS⟩ := exists_circle_birth_at b p
  have hZ : ∀ i θ, Z.diagram i θ ∉ Metric.closedBall p 2 :=
    fun i θ h => hC.diagram_notMem i θ (hr h)
  have h : K.diagram.Apart Z.diagram := fun i j s t e => hZ j t <| by
    rw [← e, hK, mem_closedBall_iff_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (y := 1) ?_).trans (by norm_num)
    cases b <;> simp [Fin.sum_univ_two]
  obtain ⟨C', hC', h1⟩ := G.showsRegions_beside_at h hC hr hn hK
  obtain ⟨B, hB⟩ := exists_birth_beside_at G h hS hZ
  exact ⟨K, h, C', B, hC', h1, fun x t => hB (x, t)⟩

end FurtherNotions
