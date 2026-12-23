import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config

/-!
# Families and lists of marks

The Kontsevich integral of a string picture with marks is defined for a family of marks; the
hierarchy speaks of lists of marks. This file is the bridge: the marked value of a list is the
marked value of any family that lists it, and changing one mark of a list, or putting a new mark
just after or just before a mark, are a change of one member of the family and an insertion into
the family.

## Main results

* `List.ofFn_update`, `List.ofFn_insertNth`: the lists of the values of a family changed at one
  place, and of a family with a new member.
* `Kontsevich.Milnor.StringPicture.markedValue_ofFn`: the marked value of the list of a family.
* `Kontsevich.Milnor.StringPicture.markedFn_update_get`,
  `markedFn_insertNth_succ_update_get`, `markedFn_insertNth_castSucc_update_get`: the list
  forms of a change of one mark and of the two insertions next to it.
-/

namespace List

variable {α : Type*}

/-- The list of the values of a family changed at one place is the list of the values of the
family with the entry of that place replaced. -/
theorem ofFn_update {n : ℕ} (f : Fin n → α) (a : Fin n) (y : α) :
    ofFn (Function.update f a y) = (ofFn f).set a y := by
  refine ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, getElem_set, List.getElem_ofFn, Function.update_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff]
  exact eq_comm

/-- The list of the values of a family with a new member at the place `p` is the list of the
values of the family with the new value inserted at the place `p`. -/
theorem ofFn_insertNth {n : ℕ} (p : Fin (n + 1)) (z : α) (f : Fin n → α) :
    ofFn (Fin.insertNth p z f) = (ofFn f).insertIdx p z := by
  have hp : (p : ℕ) ≤ n := Nat.lt_succ_iff.mp p.2
  refine ext_getElem (by simp [length_insertIdx, hp]) fun i h₁ h₂ => ?_
  have hi : i < n + 1 := by simpa using h₁
  rw [List.getElem_ofFn]
  rcases lt_trichotomy i (p : ℕ) with h | h | h
  · rw [getElem_insertIdx_of_lt h, List.getElem_ofFn]
    have e : (⟨i, hi⟩ : Fin (n + 1)) = p.succAbove ⟨i, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
      rfl
    rw [e, Fin.insertNth_apply_succAbove]
  · subst h
    rw [getElem_insertIdx_self]
    exact Fin.insertNth_apply_same (α := fun _ => α) p z f
  · rw [getElem_insertIdx_of_gt h, List.getElem_ofFn]
    have e : (⟨i, hi⟩ : Fin (n + 1)) = p.succAbove ⟨i - 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        rw [Fin.le_def]
        change (p : ℕ) ≤ i - 1
        omega)]
      apply Fin.ext
      change i = i - 1 + 1
      omega
    rw [e, Fin.insertNth_apply_succAbove]

/-- Inserting into a list of two parts at a place of the second part. -/
theorem insertIdx_length_add (l₁ l₂ : List α) (i : ℕ) (z : α) :
    (l₁ ++ l₂).insertIdx (l₁.length + i) z = l₁ ++ l₂.insertIdx i z := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    rw [cons_append, length_cons, Nat.add_right_comm, insertIdx_succ_cons, ih, cons_append]

end List

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)

/-- The marked value of a family of marks does not depend on the way its members are
numbered by an initial segment of the natural numbers. -/
theorem markedFn_cast {n' : ℕ} (h : n = n') (μ : Fin n' → Fin N.c × ℝ) :
    N.markedFn ℓ d (fun a => μ (Fin.cast h a)) = N.markedFn ℓ d μ := by
  subst h
  rfl

/-- The marked value of the list of a family of marks is the marked value of the family. -/
theorem markedValue_ofFn (μ : Fin n → Fin N.c × ℝ) :
    N.markedValue ℓ d (List.ofFn μ) = N.markedFn ℓ d μ := by
  unfold markedValue
  have h : (List.ofFn μ).get = fun a => μ (Fin.cast (List.length_ofFn) a) :=
    funext fun a => List.get_ofFn μ a
  rw [h]
  exact N.markedFn_cast ℓ _ μ

/-- The marked value of a family of marks is the marked value of the list of its members. -/
theorem markedFn_eq_markedValue {μ : Fin n → Fin N.c × ℝ} {l : List (Fin N.c × ℝ)}
    (h : List.ofFn μ = l) : N.markedFn ℓ d μ = N.markedValue ℓ d l := by
  rw [← h, markedValue_ofFn]

/-- Changing one mark of a list: the marked value of the family of the list with one member
changed is the marked value of the list with this mark replaced. -/
theorem markedFn_update_get (μ₁ μ₂ : List (Fin N.c × ℝ)) (x y : Fin N.c × ℝ) :
    N.markedFn ℓ d (Function.update (μ₁ ++ x :: μ₂).get ⟨μ₁.length, by simp⟩ y) =
      N.markedValue ℓ d (μ₁ ++ y :: μ₂) := by
  refine N.markedFn_eq_markedValue ℓ ?_
  rw [List.ofFn_update, List.ofFn_get]
  simp

/-- A new mark just after a mark of a list: the marked value of the family of the list with
one member changed and a new member just after it is the marked value of the list with the mark
replaced and the new mark put just after it. -/
theorem markedFn_insertNth_succ_update_get (μ₁ μ₂ : List (Fin N.c × ℝ))
    (x y z : Fin N.c × ℝ) :
    N.markedFn ℓ d (Fin.insertNth (Fin.succ ⟨μ₁.length, by simp⟩) z
        (Function.update (μ₁ ++ x :: μ₂).get ⟨μ₁.length, by simp⟩ y)) =
      N.markedValue ℓ d (μ₁ ++ y :: z :: μ₂) := by
  refine N.markedFn_eq_markedValue ℓ ?_
  rw [List.ofFn_insertNth, List.ofFn_update, List.ofFn_get]
  have e : (μ₁ ++ x :: μ₂).set μ₁.length y = μ₁ ++ y :: μ₂ := by simp
  change ((μ₁ ++ x :: μ₂).set μ₁.length y).insertIdx (μ₁.length + 1) z = _
  rw [e, List.insertIdx_length_add, List.insertIdx_succ_cons, List.insertIdx_zero]

/-- A new mark just before a mark of a list: the marked value of the family of the list with
one member changed and a new member just before it is the marked value of the list with the
mark replaced and the new mark put just before it. -/
theorem markedFn_insertNth_castSucc_update_get (μ₁ μ₂ : List (Fin N.c × ℝ))
    (x y z : Fin N.c × ℝ) :
    N.markedFn ℓ d (Fin.insertNth (Fin.castSucc ⟨μ₁.length, by simp⟩) z
        (Function.update (μ₁ ++ x :: μ₂).get ⟨μ₁.length, by simp⟩ y)) =
      N.markedValue ℓ d (μ₁ ++ z :: y :: μ₂) := by
  refine N.markedFn_eq_markedValue ℓ ?_
  rw [List.ofFn_insertNth, List.ofFn_update, List.ofFn_get]
  have e : (μ₁ ++ x :: μ₂).set μ₁.length y = μ₁ ++ y :: μ₂ := by simp
  change ((μ₁ ++ x :: μ₂).set μ₁.length y).insertIdx (μ₁.length + 0) z = _
  rw [e, List.insertIdx_length_add, List.insertIdx_zero]

end StringPicture

end Milnor

end Kontsevich

end
