import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Pattern

/-!
# The index set of the coordinates of a cut surface: two versions that agree

Proofs in the library number the coordinates of a closed surface cut along a curve by
`GarsideBaxter.HigherTeichmuller.CellIndex r m`.  This is the official index set
`FockGoncharov.ChartIndex` of the chart of its triangulation, with the integers `0 < a < m` on an
edge numbered from `0`.
-/

open GarsideBaxter.HigherTeichmuller

namespace Published3.Links.ChartIndex

/-- The integers `a` with `0 < a < m`, numbered from `0`. -/
def edgePointEquiv (m : ℕ) : Fin (m - 1) ≃ Finset.Ioo 0 m where
  toFun j := ⟨j + 1, by have := j.isLt; rw [Finset.mem_Ioo]; omega⟩
  invFun a := ⟨a - 1, by have := Finset.mem_Ioo.1 a.2; omega⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext (Nat.sub_add_cancel (Finset.mem_Ioo.1 a.2).1)

/-- The index set of the proof for the surface cut along a curve is the official one for the faces
and edges of its triangulation. -/
def cellIndexEquiv (r m : ℕ) :
    CellIndex r m ≃ FockGoncharov.ChartIndex (CellFace r) (CellEdge r) m :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (edgePointEquiv m))

/-- The coordinate that the proof reads on the first side of an edge `e` at the weight `a` has the
official index `(e, a)`. -/
theorem sideLog_edgeSide_false {r m : ℕ} (e : CellEdge r) (a : Finset.Ioo 0 m)
    (x : CellCoord r m) :
    sideLog (edgeSide (e, false)) a x = x ((cellIndexEquiv r m).symm (.inr (e, a))) := by
  rw [sideLog, dif_pos (Finset.mem_Ioo.1 a.2), sideEdge_edgeSide]
  rfl

end Published3.Links.ChartIndex
