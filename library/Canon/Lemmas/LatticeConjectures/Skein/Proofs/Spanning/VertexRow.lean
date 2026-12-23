/-
The row of the ends at a vertex and the box of the part of a graph at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexBox
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# The row of a vertex and its content box

The three legs of a vertex, from left to right, form a row of signed colours: a leg is positive
when its edge is directed away from the vertex. The part of a graph at a vertex is read in the
content box, the box of the vertex run through at double height, which reaches a little further
out along the legs.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.vertexRow`: the row of the legs of a vertex.
* `LatticeConjectures.Skein.BoxProfile.contentBox`: the content box.

## Main results

* `LatticeConjectures.Skein.ThickGraph.obj_vertexRow`: its object is that of the state coupon.
* `LatticeConjectures.Skein.ThickGraph.rowY_vertexRow`: the places are `1/4`, `5/8` and `7/8`.
* `LatticeConjectures.Skein.BoxProfile.isPositiveMap_contentBox`: the content box is positive.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

namespace ThickGraph

/-- The legs of a vertex, from left to right. -/
def legDarts (v : V) : List D :=
  [Γ.rot (Γ.rot (G.base v)), Γ.rot (G.base v), G.base v]

variable {C : Type w}

/-- The signed colour of a leg: positive when its edge is directed away from the vertex. -/
def legEnd (up : E → Bool) (col : E → C) (d : D) : C × Bool :=
  (col (Γ.edge d), !(G.isHead d == up (Γ.edge d)))

/-- The row of the legs of a vertex. -/
def vertexRow (up : E → Bool) (col : E → C) (v : V) : FreeMonoidalCategory (C × Bool) :=
  listRow ((G.legDarts v).map (G.legEnd up col))

/-- The entries of the row of a vertex. -/
theorem ends_vertexRow (up : E → Bool) (col : E → C) (v : V) :
    ends (G.vertexRow up col v) = (G.legDarts v).map (G.legEnd up col) :=
  ends_listRow _

/-- The row of a vertex has three entries. -/
theorem length_ends_vertexRow (up : E → Bool) (col : E → C) (v : V) :
    (ends (G.vertexRow up col v)).length = 3 := by
  simp [ends_vertexRow, legDarts]

/-- The places of the row of a vertex are `1/4`, `5/8` and `7/8`. -/
theorem rowY_vertexRow (up : E → Bool) (col : E → C) (v : V)
    (j : Fin (ends (G.vertexRow up col v)).length) :
    rowY (G.vertexRow up col v) j = [(1 / 4 : ℝ), 5 / 8, 7 / 8].getD j.1 0 := by
  obtain ⟨j, hj⟩ := j
  rw [length_ends_vertexRow] at hj
  simp only [rowY, vertexRow, legDarts, List.map_cons, List.map_nil, listRow, places]
  rcases j with _ | _ | _ | j <;>
    first
    | omega
    | (simp [Block.comp, Block.app, Block.lin, Block.lHalf, Block.rHalf, Block.rect, Block.one]
       try norm_num)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of the row of a vertex is that of its state coupon. -/
theorem obj_vertexRow (up : E → Bool) (col : E → C) (v : V) :
    obj (G.vertexRow up col v) = G.coupColour up col v := by
  rw [vertexRow, obj_listRow, coupColour, legDarts, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun d _ => ?_)
  cases h : (G.isHead d == up (Γ.edge d)) <;> simp [legEnd, signedObj, h]

end ThickGraph

namespace BoxProfile

variable (P : BoxProfile)

/-- The content box of a vertex: its box run through at double height. -/
def contentBox (v : V) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  P.vertexBox G v ∘ heightMap fun w => 2 * w

/-- The content box lies in the core. -/
theorem contentBox_mem_core (v : V) (p : ℝ × ℝ × ℝ) : P.contentBox G v p ∈ G.core :=
  P.vertexBox_mem_core G v _

/-- The content box on the lower half of the cube is the box of the vertex. -/
theorem contentBox_squeeze (v : V) (p : ℝ × ℝ × ℝ) :
    P.contentBox G v (squeeze false p) = P.vertexBox G v p := by
  simp [contentBox, heightMap, squeeze, level]
  congr 1
  simp [Prod.ext_iff]; ring

/-- The content box is a positive map. -/
theorem isPositiveMap_contentBox (v : V) : IsPositiveMap (P.contentBox G v) univ where
  contDiffOn := (contDiffOn_univ.1 (P.isPositiveMap_vertexBox G v).contDiffOn).comp
    (contDiff_heightMap (contDiff_const.mul contDiff_id)) |>.contDiffOn
  injOn p _ q _ h := by
    have h2 := (P.isPositiveMap_vertexBox G v).injOn (mem_univ _) (mem_univ _) h
    simpa [heightMap, Prod.ext_iff] using h2
  det_pos p _ := by
    have hc : DifferentiableAt ℝ (fun w : ℝ => 2 * w) p.2.2 := by fun_prop
    have hv := (contDiffOn_univ.1 (P.isPositiveMap_vertexBox G v).contDiffOn).differentiable
      (by simp)
    rw [contentBox, fderiv_comp p (hv _) (hasFDerivAt_heightMap hc).differentiableAt]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    refine mul_pos ((P.isPositiveMap_vertexBox G v).det_pos _ (mem_univ _)) ?_
    have hd : deriv (fun w : ℝ => 2 * w) p.2.2 = 2 := by
      rw [deriv_const_mul _ differentiableAt_id]; simp
    simp only [fderiv_heightMap hc, hd]
    simp [det3, heightLin]

end BoxProfile

end LatticeConjectures.Skein
