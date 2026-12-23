import Canon.Lemmas.FurtherTheory.PointDefects.PointFree
import Canon.Lemmas.FurtherTheory.TrivialRT.AddPoints

/-!
# The data of the trivial theory only add points to those without points
-/

universe u

open FurtherTheory

namespace DefectTQFT

variable {k : Type u} [Field k]

instance : IsEmpty ((eulerRTData k).Label 0) := inferInstanceAs (IsEmpty PEmpty)

instance : (addPoints k).AddsPoints where
  injective i := by
    match i with
    | 0 => exact fun x => x.elim
    | 1 => exact fun _ _ h => h
    | 2 => exact fun _ _ h => h
    | 3 => exact fun _ _ h => h
  surjective i x := by
    match i with
    | 0 => exact ⟨x, rfl⟩
    | 1 => exact ⟨x, rfl⟩
    | 2 => exact ⟨x, rfl⟩

end DefectTQFT
