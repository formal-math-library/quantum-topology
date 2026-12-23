/-
Four cosets of `SL(2, ℂ)` with a given cross-ratio.
-/
import Canon.Lemmas.Links2.Ptolemy.Minor

/-!
# Four cosets of `SL(2, ℂ)` with a given cross-ratio

The cosets of the matrices with first columns `(1, 0)`, `(0, 1)`, `(-1, 1)` and `(-1, y)` have the
Ptolemy coordinate `y` on the edge `03`, `1 - y` on the edge `23` and `1` on the other edges.
-/

open Complex Matrix

namespace Published2.Ptolemy

/-- The cosets of the matrices with first columns `(1, 0)`, `(0, 1)`, `(-1, 1)` and `(-1, y)`. -/
def shapeCosets (y : ℂ) (i : Fin 4) :
    SpecialLinearGroup (Fin 2) ℂ ⧸ Ptolemy.unipotentSubgroup 2 :=
  ((![⟨!![1, 0; 0, 1], by simp [det_fin_two]⟩, ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩,
    ⟨!![-1, 0; 1, -1], by simp [det_fin_two]⟩, ⟨!![-1, 0; y, -1], by simp [det_fin_two]⟩] i :
      SpecialLinearGroup (Fin 2) ℂ) : _ ⧸ _)

/-- The number `u` on the edge `03`, the number `v` on the edge `23` and `0` on the other edges. -/
def shapeLogs (u v : ℂ) (t : Index 3 2) : ℂ :=
  t.1 3 * (t.1 0 * u + t.1 2 * v)

/-- Every integral point of the tetrahedron of size two that is not a vertex is the middle of an
edge. -/
theorem exists_edgePoint (t : Index 3 2) :
    ∃ i j, ∃ h : i < j, t = edgePoint (fun _ => 0) (by simp) i j h.ne := by
  obtain ⟨t, ht, hv⟩ := t
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have ht' := ht
  rw [show ∑ i, t i = t 0 + t 1 + t 2 + t 3 from Fin.sum_univ_four t] at ht'
  have key : ∃ i j : Fin 4, i < j ∧
      ∀ l, t l = (if l = i then 1 else 0) + if l = j then 1 else 0 := by
    rcases (by omega : (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 0) ∨
      (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 1 ∧ t 3 = 0) ∨ (t 0 = 1 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 1) ∨
      (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 0) ∨ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 3 = 1) ∨
      (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1 ∧ t 3 = 1)) with h | h | h | h | h | h
    · exact ⟨0, 1, by decide, fun l => by fin_cases l <;> simp [h]⟩
    · exact ⟨0, 2, by decide, fun l => by fin_cases l <;> simp [h]⟩
    · exact ⟨0, 3, by decide, fun l => by fin_cases l <;> simp [h]⟩
    · exact ⟨1, 2, by decide, fun l => by fin_cases l <;> simp [h]⟩
    · exact ⟨1, 3, by decide, fun l => by fin_cases l <;> simp [h]⟩
    · exact ⟨2, 3, by decide, fun l => by fin_cases l <;> simp [h]⟩
  obtain ⟨i, j, hij, h⟩ := key
  exact ⟨i, j, hij, Subtype.ext (funext fun l => by simp [edgePoint, h])⟩

/-- These numbers are logarithms of the Ptolemy coordinates if `exp u + exp v = 1`. -/
theorem isLift_shapeLogs {u v : ℂ} (h : exp u + exp v = 1) :
    IsLift (k := 3) (shapeCosets (exp u)) (shapeLogs u v) := by
  intro t
  obtain ⟨i, j, hij, rfl⟩ := exists_edgePoint t
  have h' := coordinate_mk (k := 3) ![⟨!![1, 0; 0, 1], by simp [det_fin_two]⟩,
    ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩, ⟨!![-1, 0; 1, -1], by simp [det_fin_two]⟩,
    ⟨!![-1, 0; exp u, -1], by simp [det_fin_two]⟩]
    (edgePoint (fun _ => 0) (by simp) i j hij.ne).1
    (edgePoint (fun _ => 0) (by simp) i j hij.ne).2.1
  refine Eq.trans ?_ h'.symm
  rw [minor_eq_listDet]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals
    simp [List.ofFn_succ, edgePoint, columns, listDet, det_fin_two, column, shapeLogs]
  linear_combination h

end Published2.Ptolemy
