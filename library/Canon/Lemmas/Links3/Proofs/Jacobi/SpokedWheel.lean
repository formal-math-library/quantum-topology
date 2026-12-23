import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Chain

/-!
# Wheels with spokes

In the loop expansion of the Kontsevich integral the wheel with `d` spokes,
`SkeinStructure.LoopExpansion.spokedWheel k d`, is counted as zero if it has no spokes.  For `d > 0`
it is the official wheel `Jacobi.wheel k d`; the official wheel without spokes is the empty diagram,
which is not zero.

## Main results

* `Published3.Links.Jacobi.spokedWheel_eq_wheel_iff`: the two agree exactly when there are spokes.
-/

namespace Published3.Links.Jacobi

open SkeinStructure.LoopExpansion

/-- **Wheels with spokes.**  For `d > 0` the wheel with `d` spokes of the loop expansion is the
official one. -/
theorem spokedWheel_eq_wheel (k : Type*) [CommRing k] {d : ℕ} (hd : d ≠ 0) :
    spokedWheel k d = _root_.Jacobi.wheel k d :=
  if_neg hd

/-- The wheel with `d` spokes of the loop expansion is the official one exactly for `d > 0`. -/
theorem spokedWheel_eq_wheel_iff (k : Type*) [CommRing k] [Nontrivial k] {d : ℕ} :
    spokedWheel k d = _root_.Jacobi.wheel k d ↔ d ≠ 0 := by
  refine ⟨?_, spokedWheel_eq_wheel k⟩
  rintro h rfl
  rw [spokedWheel, if_pos rfl] at h
  exact _root_.Jacobi.TangleSpace.of_ne_zero_of_card_eq_zero k _ (_root_.Jacobi.wheelDiagram 0)
    (Fintype.card_fin 0) h.symm

end Published3.Links.Jacobi
