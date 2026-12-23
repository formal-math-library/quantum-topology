/-
Pieces of the diagram of Piccirillo's knot: single crossings, and a distinguished state.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Decode
import Canon.Lemmas.Khovanov.ColourCycle.PiccirilloPoints
import Canon.Lemmas.Khovanov.ColourCycle.Root
import Canon.Lemmas.Khovanov.ColourCycle.Witness

/-!
# Pieces of the diagram of Piccirillo's knot

* `Knot.PiccirilloCycle.isPiece_crossing`: a crossing whose two tables follow the two smoothings
  is a piece.
* `Knot.PiccirilloCycle.forall_lt_append`: checks over consecutive ranges of generators.
-/

namespace Knot

namespace PiccirilloCycle

open Diagram KhovanovB ColourCycle Equiv

/-- The permutation of the points for a state on all numbers. -/
noncomputable def pointsPerm (s : ℕ → Bool) : Perm (Fin 110) :=
  statePerm piccirilloPoints s

/-- The check that a table follows one smoothing at a crossing. -/
def smoothingOK (c : ℕ) (b : Bool) (t : List (ℕ × ℕ)) : Bool :=
  [2 * c, 2 * c + 1].all fun x => decide
    (piccirilloKnotDiagram.edge
        (piccirilloKnotDiagram.smooth (fun _ => b) (piccirilloPointDart (point 110 x))) =
      piccirilloPointDart (point 110 (follow t x)))

/-- The check of the two tables of a crossing. -/
def crossingOK (c : ℕ) (t0 t1 : List (ℕ × ℕ)) : Bool :=
  decide (c < 55) && leafOK 110 c t0 t1 && smoothingOK c false t0 && smoothingOK c true t1

/-- **A crossing with the tables of its smoothings is a piece.** -/
theorem isPiece_crossing {c : ℕ} {t0 t1 : List (ℕ × ℕ)} (h : crossingOK c t0 t1 = true) :
    IsPiece pointsPerm [c] (leafLayer c t0 t1) (leafValue c) := by
  simp only [crossingOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hleaf⟩, h0⟩, h1⟩ := h
  refine isPiece_leaf hleaf fun s x hx => piccirilloPoints.ι_injective ?_
  have hx' : x = 2 * c ∨ x = 2 * c + 1 := by simpa [crossingPoints] using hx
  have hfst : (piccirilloPointDart (point 110 x)).1.val = c := by
    show (point 110 x).val / 2 = c
    simp only [point, Fin.ofNat]
    rcases hx' with rfl | rfl <;> omega
  have hs : piccirilloKnotDiagram.smooth (fun i => s i.val) (piccirilloPointDart (point 110 x)) =
      piccirilloKnotDiagram.smooth (fun _ => s c) (piccirilloPointDart (point 110 x)) := by
    unfold PD.smooth
    simp only [hfst]
  show piccirilloPoints.ι (piccirilloPoints.perm (fun i => s i.val) (point 110 x)) =
    piccirilloPointDart _
  rw [piccirilloPoints.ι_perm]
  show piccirilloKnotDiagram.edge
    (piccirilloKnotDiagram.smooth (fun i => s i.val) (piccirilloPointDart (point 110 x))) = _
  rw [hs]
  simp only [smoothingOK, List.all_eq_true, decide_eq_true_eq] at h0 h1
  have hmem : x ∈ [2 * c, 2 * c + 1] := by simpa using hx'
  cases s c
  · exact h0 x hmem
  · exact h1 x hmem

/-- Whether two quadruples of integers are equal. -/
def valueOK : SurdInt → SurdInt → Bool
  | ⟨a, b, c, d⟩, ⟨a', b', c', d'⟩ =>
    decide (a = a') && decide (b = b') && decide (c = c') && decide (d = d')

/-- Equal quadruples. -/
theorem eq_of_valueOK : ∀ {p q : SurdInt}, valueOK p q = true → p = q := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [valueOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- The value at a number in a table of values. -/
def tableValue (l : List SurdInt) (g : ℕ) : SurdInt := l.getD g SurdInt.zero

/-- **A table that agrees with the computed values of a union has its values.** -/
theorem toComplex_tableValue {La Lb : List ℕ} {A B T : Layer}
    {va vb : ℕ → (ℕ → Bool) → (Fin 110 → Bool) → ℂ} (ha : IsPiece pointsPerm La A va)
    (hb : IsPiece pointsPerm Lb B vb) (hs : structureOK 110 T A B La Lb = true)
    {s : ℕ → Bool} {κ : Fin 110 → Bool} {oa ob : ℕ} (hoa : La.countP s = oa)
    (hob : Lb.countP s = ob) {wa wb : ℕ → SurdInt}
    (hwa : ∀ g < A.checked, (wa g).toComplex = va g s κ)
    (hwb : ∀ g < B.checked, (wb g).toComplex = vb g s κ) {l : List SurdInt}
    (h : ((List.range T.checked).all fun g =>
      valueOK (glueAt T A B oa ob (onNumbers κ) wa wb g) (tableValue l g)) = true) :
    ∀ g < T.checked, (tableValue l g).toComplex = glue T va vb g s κ := by
  intro g hg
  have hchk := (structure_spec hs).2.2.2.2.2 g hg
  rw [← eq_of_valueOK (List.all_eq_true.1 h g (List.mem_range.2 hg))]
  refine toComplex_glueAt ha hb T hoa hob hwa hwb fun t ht => ?_
  simp only [checkedOK, Bool.and_eq_true, allOf_eq_true, Nat.blt_eq] at hchk
  exact ⟨(hchk.1 t ht).1.1.1.1, (hchk.1 t ht).1.1.1.2⟩

/-- A check below a bound and a check of the range above it. -/
theorem forall_lt_append {f : ℕ → Bool} {a b : ℕ} (h : ∀ g < a, f g = true)
    (h' : (List.range' a b).all f = true) : ∀ g < a + b, f g = true := by
  intro g hg
  by_cases hga : g < a
  · exact h g hga
  · exact List.all_eq_true.1 h' g (List.mem_range'_1.2 ⟨by omega, hg⟩)

/-- A check of the first range. -/
theorem forall_lt_of_range' {f : ℕ → Bool} {b : ℕ} (h : (List.range' 0 b).all f = true) :
    ∀ g < b, f g = true := fun g hg =>
  List.all_eq_true.1 h g (List.mem_range'_1.2 ⟨g.zero_le, by omega⟩)

end PiccirilloCycle

end Knot
