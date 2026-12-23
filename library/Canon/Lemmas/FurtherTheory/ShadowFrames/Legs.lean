/-
The legs of germs at the two ends of an edge and at the two ends of a corner.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.CornerWalk
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# Opposite legs

A leg turned to the other end of its edge is the opposite leg, and orientations of the regions
make the two legs at the ends of a corner opposite: at a vertex of valence two the germs carry
opposite legs, and at a true vertex the legs joined in the planar tetrahedral graph are opposite.

## Main results

* `FurtherTheory.ShadowFrames.germLeg_swap`: the other end of an edge.
* `FurtherTheory.ShadowFrames.germLeg_pairNumbering`,
  `FurtherTheory.ShadowFrames.germLeg_quadNumbering`: the legs at the vertices of a frame.
-/

open TensorCat Set

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} (ε : T.RegionOrientation) {col : Finset E → ι}

variable (col) in
/-- A leg turned to the other end of its edge is opposite. -/
theorem germLeg_swap {w x y : E} (h : T.IsOrderedFace ![w, x, y]) :
    germLeg ε col x w y = negLeg (germLeg ε col w x y) := by
  have e := toFun_swap ε w x y
  rcases ε.toFun_eq_one_or _ h with h' | h' <;>
    simp [germLeg, negLeg, e, h', Finset.insert_comm x w]

/-- A leg of the same colour and the opposite sign is opposite. -/
theorem germLeg_eq_negLeg {w a b y y' : E} (h₀ : T.IsOrderedFace ![w, a, y])
    (hs : ε.toFun ![w, b, y'] = -ε.toFun ![w, a, y]) (hc : col {w, a, y} = col {w, b, y'}) :
    germLeg ε col w b y' = negLeg (germLeg ε col w a y) := by
  rcases ε.toFun_eq_one_or _ h₀ with h' | h' <;> simp [germLeg, negLeg, hs, h', hc]

variable (F : T.GermFrame)

/-- The two germs at a vertex of valence two carry opposite legs in opposite orders. -/
theorem germLeg_pairNumbering (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w : E}
    (hw : (T.branches w).ncard = 2) (j : Fin 3) :
    germLeg ε col w (F.pairNumbering w 1) (F.side w (F.pairNumbering w 1) j.rev) =
      negLeg (germLeg ε col w (F.pairNumbering w 0) (F.side w (F.pairNumbering w 0) j)) :=
  germLeg_eq_negLeg ε (isOrderedFace_side F ((F.pair_spec w hw).1.subset ⟨0, rfl⟩) j)
    (toFun_pairNumbering ε F hw j) (hcol w _ _ ((F.pair_spec w hw).2 j))

/-- The legs joined in the planar tetrahedral graph at a true vertex are opposite. -/
theorem germLeg_quadNumbering (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w : E}
    (hw : (T.branches w).ncard = 4) {p q : Fin 4} {i j : Fin 3} (hp : planarTarget p i = q)
    (hq : planarTarget q j = p) :
    germLeg ε col w (F.quadNumbering w q) (F.side w (F.quadNumbering w q) j) =
      negLeg (germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)) :=
  germLeg_eq_negLeg ε (isOrderedFace_side F ((F.quad_spec w hw).1.subset ⟨p, rfl⟩) i)
    (toFun_quadNumbering ε F hw hp hq) (hcol w _ _ ((F.quad_spec w hw).2 p q i j hp hq))

end FurtherTheory.ShadowFrames

end
