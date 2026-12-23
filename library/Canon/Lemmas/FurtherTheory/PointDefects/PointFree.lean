import Canon.Lemmas.FurtherTheory.DefectMap.Reflect
import Canon.Lemmas.FurtherTheory.PointDefects.Fill

/-!
# Bordisms without points

A map of defect data may add labels of points and change nothing else.  Then the objects of the
larger data, and the bordisms in which no point occurs, come from the smaller ones.

* `FurtherTheory.DefectMap.AddsPoints h`: the map `h` only adds labels of points.
* `FurtherTheory.DefectMap.exists_obj_eq_of_addsPoints`: the objects.
* `FurtherTheory.DefectMap.exists_bordism_eq_of_addsPoints`: the bordisms.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

/-- A bordism has no point when no vertex has a label of points. -/
theorem pointCount_eq_zero {n : ℕ} {E : DefectData.{u} (n + 1)} {M N : DefectObj E}
    {W : DefectBordism M N} : pointCount W = 0 ↔ ∀ v x, W.complex.label {v} ≠ some ⟨0, x⟩ := by
  have hfin : {v | ∃ x, W.complex.label {v} = some ⟨0, x⟩}.Finite :=
    W.complex.finite_vertices.subset fun v ⟨x, hx⟩ => mem_faces.2 (by rw [hx]; rfl)
  rw [pointCount, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun v => not_exists

namespace DefectMap

variable {n : ℕ} {D D' : DefectData.{u} (n + 1)} (h : DefectMap D D')

/-- The map of defect data adds labels of points and changes nothing else. -/
class AddsPoints : Prop where
  injective : ∀ i, Function.Injective (h.label i)
  surjective : ∀ i : Fin (n + 1), Function.Surjective (h.label i.succ)

variable [h.AddsPoints]

/-- Every object comes from the data without the added points. -/
theorem exists_obj_eq_of_addsPoints (X' : DefectObj D') : ∃ X : DefectObj D, h.obj X = X' := by
  obtain ⟨K, hK⟩ := exists_mapLabel_eq (f := h.label) (Q := X'.complex) fun s ⟨i, x⟩ hs => by
    induction i using Fin.cases with
    | zero =>
      have := X'.complex.card_le hs
      have := card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
      simp only [Fin.val_zero] at *
      omega
    | succ i => exact AddsPoints.surjective i x
  obtain ⟨X, -, hX⟩ := h.exists_obj_eq AddsPoints.injective hK.symm
  exact ⟨X, hX⟩

/-- A bordism without points comes from the data without the added points. -/
theorem exists_bordism_eq_of_addsPoints {X Y : DefectObj D}
    {W' : DefectBordism (h.obj X) (h.obj Y)} (hW : pointCount W' = 0) :
    ∃ W : DefectBordism X Y, h.bordism W = W' := by
  obtain ⟨K, hK⟩ := exists_mapLabel_eq (f := h.label) (Q := W'.complex) fun s ⟨i, x⟩ hs => by
    induction i using Fin.cases with
    | zero =>
      have := W'.complex.card_le hs
      have := card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
      simp only [Fin.val_zero] at *
      obtain ⟨v, rfl⟩ := card_eq_one.1 (show s.card = 1 by omega)
      exact absurd hs (pointCount_eq_zero.1 hW v x)
    | succ i => exact AddsPoints.surjective i x
  obtain ⟨W, -, hW⟩ := h.exists_bordism_eq AddsPoints.injective hK.symm
  exact ⟨W, hW⟩

end DefectMap

instance {n : ℕ} {D : DefectData.{u} (n + 1)} [IsEmpty (D.Label 0)] {P : Type u}
    {σ : P → PointSphere D} : (addPoints σ).AddsPoints where
  injective i := by
    induction i using Fin.cases with
    | zero => exact fun x => isEmptyElim (α := D.Label 0) x
    | succ i => exact fun _ _ h => h
  surjective i x := ⟨x, rfl⟩

end FurtherTheory
