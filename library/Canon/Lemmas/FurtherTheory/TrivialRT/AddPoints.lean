import Canon.DefectTQFT.Bord.DefectMap
import Canon.DefectTQFT.TrivialRT.PointedData

/-!
# The completed data without points in the data with points

## Main definitions

* `DefectTQFT.addPoints k`: the morphism of defect data that adds the labels of points.
-/

universe u

noncomputable section

namespace DefectTQFT

/-- The morphism of defect data that adds the labels of points. -/
def addPoints (k : Type u) [Field k] :
    FurtherTheory.DefectMap (eulerRTData k) (trivialRTData k) where
  label := pointedLabel
  mk_mapLabel i y ε _ hS := (congrArg pointedClass hS).trans (pointedClass_adjacency _ i y ε)

end DefectTQFT
