import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.Reachable
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Surfaces with one arc in each face

* `Published3.PolyhedralGluing.solidTorus` and `Published3.PolyhedralGluing.meridianDisc`: a solid
  torus and its meridian disc.
* `Published3.PolyhedralGluing.projectivePlane`: the projective plane in the lens space `L(2, 1)`.
-/

namespace Published3.PolyhedralGluing

/-- The **solid torus**: a cylinder whose top and bottom are glued. Its lateral surface is cut open
along a vertical edge. The darts `0` and `1` are the sides of the top and of the bottom; the darts
`2`, `3`, `4` and `5` are the sides of the lateral face, of which `3` and `5` are on the vertical
edge. -/
def solidTorus : PolyhedralGluing (Fin 6) where
  next := ⟨![0, 1, 3, 4, 5, 2], ![0, 1, 5, 2, 3, 4], by decide, by decide⟩
  flip := ⟨![2, 4, 0, 5, 1, 3], ![2, 4, 0, 5, 1, 3], by decide, by decide⟩
  glue := ⟨![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], by decide, by decide⟩
  flip_flip := by decide
  flip_ne := by decide
  glue_glue := by decide
  next_glue_next := by decide
  not_sameCycle_glue := by decide

/-- The **meridian disc** of the solid torus: a horizontal disc in the cylinder. -/
def meridianDisc : solidTorus.Surface where
  count := ![0, 0, 0, 1, 0, 1]
  arc p := p.reverse solidTorus.flip (by decide)
  count_flip := by decide
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc := by decide
  passes_arc := solidTorus.passes_arc_of_pair (by decide) (by decide)
  count_glue := by decide
  arc_glue := by decide

/-- The **projective plane** in the lens space `L(2, 1)`: a disc in the ball whose boundary crosses
both edges of the equator. -/
def projectivePlane : (lens 2 1).Surface where
  count _ := 1
  arc p := ⟨(lens 2 1).next p.1, p.2⟩
  count_flip _ := rfl
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc p := ⟨1, rfl⟩
  passes_arc := (lens 2 1).passes_arc_of_pair (fun p => ⟨1, rfl⟩) (by decide)
  count_glue _ := rfl
  arc_glue := by decide

end Published3.PolyhedralGluing
