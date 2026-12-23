import Canon.Lemmas.KnotResurgence.SimpleLoops
import Canon.Published2.CuspLoop.NormalCurve

/-!
# Simple curves of cusp loops are normal curves

## Main results

* `Published2.Links.CuspLoop.normalCurveEquiv`
-/

namespace Published2.Links.CuspLoop

open TuraevViro GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **Normal curves agree.** The simple curves of a cusp loop, with the points at which they cross
the sides of the triangles, are its normal curves with the same points. -/
def normalCurveEquiv (L : T.CuspLoop) : L.SimpleCurve ≃ Published2.CuspLoop.NormalCurve L where
  toFun C := ⟨C.base, C.path, C.injOn, C.entry, C.exit, fun i s =>
    (Path.extend_apply C.path (CuspLoop.time i s).2).trans (C.apply_time i s)⟩
  invFun C := ⟨C.start, C.path, C.entry, C.exit, C.injOn_path, fun i s =>
    (Path.extend_apply C.path (CuspLoop.time i s).2).symm.trans (C.path_eq i s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Published2.Links.CuspLoop
