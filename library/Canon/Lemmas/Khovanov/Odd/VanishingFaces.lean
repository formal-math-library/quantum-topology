/-
The faces of the odd cube whose two composites vanish.
-/
import Canon.Lemmas.Khovanov.Odd.FaceTypes

/-!
# Faces of types X and Y

The faces whose two composites are zero are those of types X and Y.  Each of them has exactly one of
the two types, and the reversal of one of its two arrows gives it the other one.

* `OddKhovanov.isTypeX_iff`, `OddKhovanov.isTypeY_iff`: the types X and Y.
* `OddKhovanov.isTypeX_reverse_iff`: the reversal of an arrow.
-/

namespace OddKhovanov

open Diagram Function

variable {D : PD} (a : Arrows D) (f : Face D)

/-- A face has **type X** if and only if both composites are zero and it does not have type Y. -/
theorem isTypeX_iff : IsTypeX a f ↔ (f.path ℤ a = 0 ∧ f.path' ℤ a = 0) ∧ ¬ IsTypeY a f := by
  rcases face_kind ℤ a true f with ⟨h, h', -⟩ | ⟨h, h', ⟨hX, hY, -⟩ | ⟨hY, hX, -⟩⟩
  · exact iff_of_false (fun hX => h hX.1) fun e =>
      one_ne_zero (h' 1 ((one_smul _ _).trans e.1.1))
  · exact iff_of_true hX ⟨⟨h, h'⟩, hY⟩
  · exact iff_of_false hX fun e => e.2 hY

/-- A face has **type Y** if and only if both composites are zero and it does not have type X. -/
theorem isTypeY_iff : IsTypeY a f ↔ (f.path ℤ a = 0 ∧ f.path' ℤ a = 0) ∧ ¬ IsTypeX a f := by
  rcases face_kind ℤ a true f with ⟨h, h', -⟩ | ⟨h, h', ⟨hX, hY, -⟩ | ⟨hY, hX, -⟩⟩
  · exact iff_of_false (fun hY => h hY.1) fun e =>
      one_ne_zero (h' 1 ((one_smul _ _).trans e.1.1))
  · exact iff_of_false hY fun e => e.2 hX
  · exact iff_of_true hY ⟨⟨h, h'⟩, hX⟩

/-- **The reversal of one arrow exchanges the types X and Y.** -/
theorem isTypeX_reverse_iff : IsTypeX (update a f.snd (!a f.snd)) f ↔ IsTypeY a f := by
  have h₁ : Arrows.turnedTail (update a f.snd (!a f.snd)) f.fst = a.turnedTail f.fst :=
    congrArg (fun b : Bool => D.rot (f.fst, if b then 2 else 0)) (update_of_ne f.fst_ne_snd _ _)
  have h₂ : Arrows.turnedTail (update a f.snd (!a f.snd)) f.snd = a.turnedHead f.snd := by
    refine (congrArg (fun b : Bool => D.rot (f.snd, if b then 2 else 0))
      (update_self _ _ _)).trans ?_
    unfold Arrows.turnedHead Arrows.head
    cases a f.snd <;> rfl
  rw [IsTypeX, IsTypeY, h₁, h₂]

end OddKhovanov
