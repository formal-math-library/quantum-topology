import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.BodyCoordinates
import Canon.Lemmas.LatticeConjectures.Skein.Model.BodyFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexSurface

/-!
# A chart of the inner body at the middles of edges

A map that undoes the coordinates of the bodies on the edge cells agrees near the middle of each
band with the model of the middle, so it is known there without the drawing.

## Main results

* `LatticeConjectures.Skein.ThickGraph.eq_bandModel_of_leftInverse`: the agreement.
-/

open CombinatorialMapB Set

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) {L : PlaquetteCurves Γ P}

/-- A map that undoes the band coordinates of the edge cells in the inner body is the model of the
middle on the middle of each band. -/
theorem eq_bandModel_of_leftInverse (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    {j : ℝ × ℝ × ℝ → L.cellulatedSpace}
    (hj : ∀ (f : L.Flag) (t : stdSimplex ℝ (Fin 4)), levelSum t ≤ innerLevel → t.1 0 ≤ t.1 1 →
      j (G.bandMap (Γ.edge f.1.1.1) (bandPoint (5 / 8)
        (L.edgeCellPoint G.tail (G.mouthOffset L) f (t.1 0 / (t.1 0 + t.1 1)) (planeCoords t)))) =
        L.toCellulatedSpace f t)
    (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ middleBox) :
    j (G.bandMap e q) = L.bandModel hmid G.tail e q := by
  obtain ⟨⟨f, t⟩, ha, rfl⟩ :=
    PlaquetteCurves.exists_middlePoint_eq hmid G.edge_tail (G.mouthOffset L) e hq
  rw [PlaquetteCurves.bandModel_middlePoint hmid G.edge_tail ha (G.mouthOffset L)]
  obtain ⟨rfl, h01, hs⟩ := ha
  refine hj f t ?_ h01
  have hs' : levelSum t ≤ innerLevel / 2 := hs
  linarith [levelSum_nonneg t]

end LatticeConjectures.Skein.ThickGraph
