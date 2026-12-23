import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.NoSurfaces

/-!
# Pictures and duals of generators alone in a bulk region

A generator between two empty words lies alone in a bulk region.  It is drawn in the centre of the
square, with the bulk everywhere else.  In the ball of its evaluation it is an arch, in that of its
coevaluation a valley, and its dagger is the generator turned round.

## Main results

* `FurtherNotions.BulkLines.drawing_ofList_singleton`
* `FurtherNotions.BulkLines.sphereMark_singleton`
* `FurtherNotions.BulkLines.dagger_ofList`
* `FurtherNotions.BulkLines.evMark_singleton`, `FurtherNotions.BulkLines.coevMark_singleton`
-/

noncomputable section

universe u

open DefectTQFT

namespace FurtherNotions.BulkLines

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a : A.data.D3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

/-- The empty word is drawn as its bulk. -/
theorem drawing_id (x : ℝ) : (SurfaceWord.id a).drawing x = Mark.bulk (L := D.Label) a :=
  rfl

/-- A generator alone in a bulk is drawn in the centre of the square, with the bulk around it. -/
theorem drawing_ofList_singleton (glyph : Glyph A G)
    (l : G (SurfaceWord.id a) (SurfaceWord.id a)) (x y : ℝ) :
    (StepSequence.ofList [l]).drawing glyph x y =
      if x = 1 / 2 ∧ y = 1 / 2 then glyph l else .bulk a := by
  have h (p : ℝ) : stackMark A.source A.target a (converging (α := A.data.D2 × ℤˣ) p 0 0 []) x =
      Mark.bulk (L := D.Label) a := rfl
  have hs : slot (0 + 1 + 0) 0 = 1 / 2 := by norm_num [slot]
  have hy : 1 - y = 1 / 2 ↔ y = 1 / 2 := by constructor <;> intro h <;> linarith
  change (if (1 - y) * ((1 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ) then (SurfaceWord.id a).drawing x else
    (Step.ofBulk l).drawing glyph ((1 - y) * ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) x) = _
  simp only [Nat.cast_one, mul_one, Nat.cast_zero, sub_zero]
  split_ifs with h₁ h₂ h₂
  · linarith [h₂.2]
  · exact drawing_id x
  · exact if_pos ⟨hy.2 h₂.2, h₂.1.trans hs.symm⟩
  · refine (if_neg fun e => h₂ ⟨e.2.trans hs, hy.1 e.1⟩).trans ?_
    split_ifs <;> exact h _

/-- The sphere of two generators alone in a bulk has one in the centre of the bottom and the other
in the centre of the top, with the bulk everywhere else. -/
theorem sphereMark_singleton (glyph : Glyph A G)
    (l m : G (SurfaceWord.id a) (SurfaceWord.id a)) (q : Fin 3 → ℝ) :
    sphereMark glyph (StepSequence.ofList [l]) (StepSequence.ofList [m]) q =
      if q = ![1 / 2, 1 / 2, 1] then glyph m
      else if q = ![1 / 2, 1 / 2, 0] then glyph l else .bulk a := by
  have h (z : ℝ) : q = ![1 / 2, 1 / 2, z] ↔ (q 0 = 1 / 2 ∧ q 1 = 1 / 2) ∧ q 2 = z := by
    refine ⟨fun e => by simp [e], fun e => ?_⟩
    ext i
    fin_cases i
    exacts [e.1.1, e.1.2, e.2]
  simp only [sphereMark, drawing_ofList_singleton, drawing_id, h]
  split_ifs <;> first | rfl | (exfalso; simp_all)

/-- The dagger of a list of generators alone in a bulk: each is turned round, and they are met in
the opposite order. -/
theorem dagger_ofList {D : DefectData₃.{u}} {a : D.D3}
    (l : List (FoldedLabel (SurfaceWord.id a) (SurfaceWord.id a))) :
    FoldedSequence.dagger (StepSequence.ofList l) =
      StepSequence.ofList (l.map FoldedLabel.dagger).reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [StepSequence.ofList_concat, FoldedSequence.dagger, ih, List.map_append, List.reverse_append,
      StepSequence.ofList_append]
    rfl

/-- In the ball of its evaluation a generator alone in a bulk is an arch with both ends at the
bottom, along one leg of which it is turned round. -/
theorem evMark_singleton (l : FoldedLabel (SurfaceWord.id a) (SurfaceWord.id a)) (q : Fin 3 → ℝ) :
    evMark (StepSequence.ofList [l]) q =
      if q 0 = 1 / 2 ∧ |2 * q 1 - 1| + innerClamp q 2 = 1 / 2 then
        if 1 / 2 ≤ q 1 then FoldedLabel.glyph l else (FoldedLabel.glyph l).reverseLine
      else .bulk a := by
  simp only [evMark, archMark, drawing_ofList_singleton]
  split_ifs <;> rfl

/-- In the ball of its coevaluation it is a valley with both ends at the top. -/
theorem coevMark_singleton (l : FoldedLabel (SurfaceWord.id a) (SurfaceWord.id a))
    (q : Fin 3 → ℝ) :
    coevMark (StepSequence.ofList [l]) q =
      if q 0 = 1 / 2 ∧ innerClamp q 2 - |2 * q 1 - 1| = 1 / 2 then
        if q 1 ≤ 1 / 2 then FoldedLabel.glyph l else (FoldedLabel.glyph l).reverseLine
      else .bulk a := by
  simp only [coevMark, valleyMark, drawing_ofList_singleton]
  split_ifs <;> rfl

end FurtherNotions.BulkLines

end
