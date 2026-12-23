/-
The lists of unknowns and equations of problems with pieces put in at their punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Filled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ProblemLists

/-!
# Lists of filled problems

The added unknowns and equations of a problem with pieces are those of the problem, followed by
those of the pieces.  When one piece is exchanged, one block of the lists is exchanged.

## Main results

* `KnotContact.DiscProblem.filled_eq_ofLists`: the lists.
* `KnotContact.DiscProblem.exists_filled_update`: one piece exchanged.
-/

open List
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A list of lists with one of them exchanged. -/
theorem exists_flatten_update {α β : Type*} {m : ℕ} (f : Fin m → β → List α) (Z : Fin m → β)
    (i : Fin m) : ∃ l l', ∀ x,
      (ofFn fun j => f j (Function.update Z i x j)).flatten = l ++ f i x ++ l' := by
  refine ⟨((ofFn fun j => f j (Z j)).take i).flatten,
    ((ofFn fun j => f j (Z j)).drop (i + 1)).flatten, fun x => ?_⟩
  have h := ofFn_update (fun j => f j (Z j)) i (f i x)
  rw [← funext fun j => Function.apply_update f Z i x j] at h
  rw [h, set_eq_take_append_cons_drop, if_pos (by simp)]
  simp

namespace EndProblem

/-- The images of the added unknowns, put in at the real point `x` at the scale `ε`. -/
def movedImages (E : EndProblem) (x ε : ℝ) : List (ℂ → Vec) :=
  ofFn fun k z => (ε ^ 2)⁻¹ • E.image k (insertedCoord x ε z)

/-- The added equations, put in at the real point `x` at the scale `ε`. -/
def movedForms (E : EndProblem) (x ε : ℝ) : List ((ℂ → Vec) → ℝ) :=
  ofFn fun k ξ => E.form k fun ζ => ξ (insertedPoint x ε ζ)

end EndProblem

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}

/-- The unknowns and equations of a filled problem are those of its parts. -/
theorem filled_eq_ofLists (Z : Fin P.arity → EndProblem) (ε : ℝ) :
    P.filled top Q Z ε = .ofLists (P.filled top Q Z ε).frame (P.filled top Q Z ε).potential
      (ofFn P.image ++ (ofFn fun i => (Z i).movedImages (P.puncture i) ε).flatten)
      (ofFn Q ++ (ofFn fun i => (Z i).movedForms (P.puncture i) ε).flatten) := by
  simp only [EndProblem.movedImages, EndProblem.movedForms]
  rw [← ofFn_finSigmaFinEquiv fun i k z => (ε ^ 2)⁻¹ •
      (Z i).image k (insertedCoord (P.puncture i) ε z),
    ← ofFn_finSigmaFinEquiv fun i k (ξ : ℂ → Vec) =>
      (Z i).form k fun ζ => ξ (insertedPoint (P.puncture i) ε ζ),
    ← ofFn_fin_append, ← ofFn_fin_append, EndProblem.ofLists_ofFn]
  rfl

/-- **One piece exchanged** by another one with the same operator.  One block of the lists is
exchanged. -/
theorem exists_filled_update (Z : Fin P.arity → EndProblem) (i : Fin P.arity) (ε : ℝ) :
    ∃ l l' L L', ∀ E : EndProblem, E.frame = (Z i).frame → E.potential = (Z i).potential →
      P.filled top Q (Function.update Z i E) ε =
        .ofLists (P.filled top Q Z ε).frame (P.filled top Q Z ε).potential
          (l ++ E.movedImages (P.puncture i) ε ++ l')
          (L ++ E.movedForms (P.puncture i) ε ++ L') := by
  obtain ⟨l, l', hl⟩ := exists_flatten_update
    (fun j (E : EndProblem) => E.movedImages (P.puncture j) ε) Z i
  obtain ⟨L, L', hL⟩ := exists_flatten_update
    (fun j (E : EndProblem) => E.movedForms (P.puncture j) ε) Z i
  refine ⟨ofFn P.image ++ l, l', ofFn Q ++ L, L', fun E hF hB => (filled_eq_ofLists _ ε).trans ?_⟩
  have h (j) : (Function.update Z i E j).frame = (Z j).frame ∧
      (Function.update Z i E j).potential = (Z j).potential := by
    obtain rfl | h := eq_or_ne j i
    · simp [hF, hB]
    · simp [h]
  have h₁ : (P.filled top Q (Function.update Z i E) ε).frame = (P.filled top Q Z ε).frame := by
    simp only [filled, fun j => (h j).1, fun j => (h j).2]
  have h₂ : (P.filled top Q (Function.update Z i E) ε).potential =
      (P.filled top Q Z ε).potential := by
    simp only [filled, fun j => (h j).1, fun j => (h j).2]
  rw [h₁, h₂, hl, hL]
  simp only [append_assoc]

end DiscProblem

end KnotContact

end
