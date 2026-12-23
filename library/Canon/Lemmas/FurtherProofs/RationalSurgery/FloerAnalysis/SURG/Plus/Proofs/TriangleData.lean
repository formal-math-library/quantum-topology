/-
The coefficients of the surgery triangle of `+` from a model quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# The triangle of `+` of a model quadruple

In a model of the surgery triangle let the two tops be cycles with product zero in every
multiplicity at the basepoint, and for generic paths and families let the weighted identities
hold at the value `X` in every truncated polynomial ring.  Then the triangles with the tops are
chain maps of `+`, the rectangles with both tops give a null homotopy of their composite (one limit
along an ultrafilter of those of the truncations, whose families over the rectangles may differ),
and in multiplicity zero all of them are triangular for the levels of the weighted points.

## Main definitions

* `FloerAnalysis.Surgery.Plus.PlusFacts`: the weighted inputs at given paths and families.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Plus

open _root_.FloerAnalysis

variable {M : MultiDiagram 4}

/-- The inputs of the weighted identities at each value `X` in `F₂[X]/(X ^ (N + 1))`, for some
family over the rectangles, which may depend on `N`, with rigid rectangles non-negative off all
circles. -/
def PlusFacts (M : MultiDiagram 4) (J : Fin 4 → Fin 4 → M.PathOn)
    (L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn) : Prop :=
  ∀ m : Fin M.k,
    (∀ i j l, i < j → j < l → ∀ N, Weighted.TriangleEnds (Weighted.truncValue N) (M.curve i)
      (M.curve j) (M.curve l) (fun _ => M.w m) (J i j) (J j l) (J i l) (L i j l)) ∧
    ∀ N, ∃ Jr, Weighted.RectangleEnds (Weighted.truncValue N) (M.curve 0) (M.curve 1) (M.curve 2)
        (M.curve 3) (fun _ => M.w m) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
        (L 0 1 3) Jr ∧
      ∀ x y z v (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v),
        ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Plus
