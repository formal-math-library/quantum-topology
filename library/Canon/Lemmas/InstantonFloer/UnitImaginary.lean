import Canon.InstantonFloer.UnitQuaternion

/-!
# Coordinates of the imaginary units

* `InstantonFloer.Closed.imUnit_re`: the real part of an imaginary unit.
* `InstantonFloer.Closed.imUnit_imI`: its first imaginary part.
* `InstantonFloer.Closed.imUnit_imJ`: its second imaginary part.
* `InstantonFloer.Closed.imUnit_imK`: its third imaginary part.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Module Filter Topology

noncomputable section

namespace InstantonFloer.Closed

theorem imUnit_re (a : Fin 3) : (SingularInstanton.imUnit a).re = 0 := by
  fin_cases a <;> rfl

theorem imUnit_imI (a : Fin 3) : (SingularInstanton.imUnit a).imI = if a = 0 then 1 else 0 := by
  fin_cases a <;> rfl

theorem imUnit_imJ (a : Fin 3) : (SingularInstanton.imUnit a).imJ = if a = 1 then 1 else 0 := by
  fin_cases a <;> rfl

theorem imUnit_imK (a : Fin 3) : (SingularInstanton.imUnit a).imK = if a = 2 then 1 else 0 := by
  fin_cases a <;> rfl

end InstantonFloer.Closed
