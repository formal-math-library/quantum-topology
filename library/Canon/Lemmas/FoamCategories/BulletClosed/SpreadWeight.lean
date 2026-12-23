/-
The weight at which a sequence of labels stands with room between its labels.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.TravelWord

/-!
# Spread weights

A label `a` takes `2 a` slots: itself and zeros.  The weight of these slots is the same after
a merge, the merged label having moved to the left.

* `FoamCat.spreadSlots`, `FoamCat.spreadWeight`: the slots and the weight.
* `FoamCat.FitLabels`: the sequences of non-zero labels up to `n` that fill the `m` slots.
* `FoamCat.FitLabels.merge_travel`: a merge at spread weights is a travelling strand.
-/

open PresentedBicategory KacMoody

namespace FoamCat

/-- Each label followed by zeros, twice as many slots as the label in all. -/
def spreadSlots (L : List ℕ) : List ℕ :=
  L.flatMap fun a => a :: List.replicate (2 * a - 1) 0

/-- The weight of the slots. -/
def spreadWeight (m : ℕ) (L : List ℕ) : Fin m → ℤ := fun i => ((spreadSlots L).getD i 0 : ℕ)

/-- The labels are non-zero, at most `n`, and fill the `m` slots. -/
def FitLabels (n m : ℕ) (L : List ℕ) : Prop :=
  (∀ a ∈ L, 0 < a ∧ a ≤ n) ∧ 2 * L.sum = m

/-- The slots of a concatenation. -/
theorem spreadSlots_append (L L' : List ℕ) :
    spreadSlots (L ++ L') = spreadSlots L ++ spreadSlots L' :=
  List.flatMap_append

/-- The slots of one more label. -/
theorem spreadSlots_cons (a : ℕ) (L : List ℕ) :
    spreadSlots (a :: L) = a :: (List.replicate (2 * a - 1) 0 ++ spreadSlots L) := by
  simp [spreadSlots]

/-- Non-zero labels take twice their sum in slots. -/
theorem length_spreadSlots : ∀ {L : List ℕ}, (∀ a ∈ L, 0 < a) →
    (spreadSlots L).length = 2 * L.sum
  | [], _ => rfl
  | a :: L, h => by
    have := h a (List.mem_cons_self ..)
    rw [spreadSlots_cons, List.length_cons, List.length_append,
      length_spreadSlots fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp
    omega

/-- Erasing the zeros of the slots gives the non-zero labels back. -/
theorem eraseZeros_spreadSlots (L : List ℕ) : eraseZeros (spreadSlots L) = eraseZeros L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [spreadSlots_cons]
    by_cases ha : a = 0
    · subst ha; simpa [eraseZeros, List.filter_cons] using ih
    · simpa [eraseZeros, List.filter_cons, ha] using ih

variable {n m : ℕ}

/-- A weight with bounded entries is told by its labels. -/
theorem eq_of_labels_eq {lam mu : Fin m → ℤ} (h : IsBounded n lam) (h' : IsBounded n mu)
    (e : labels lam = labels mu) : lam = mu := by
  funext i
  have e' := getD_labels lam i i.isLt
  rw [e, getD_labels mu i i.isLt] at e'
  simp only [Fin.eta] at e'
  have := (h i).1
  have := (h' i).1
  omega

namespace FitLabels

variable {L A B : List ℕ} {a b : ℕ}

/-- Labels that fit are not erased. -/
theorem eraseZeros_eq (h : FitLabels n m L) : eraseZeros L = L :=
  List.filter_eq_self.2 fun a ha => by simpa using (h.1 a ha).1.ne'

/-- The weight of labels that fit has their slots as labels. -/
theorem labels_eq (h : FitLabels n m L) : labels (spreadWeight m L) = spreadSlots L := by
  have hl : (spreadSlots L).length = m := by
    rw [length_spreadSlots fun a ha => (h.1 a ha).1, h.2]
  apply List.ext_getElem
  · simp [labels, hl]
  · intro j h₁ h₂
    simp [labels, spreadWeight, List.getD_eq_getElem?_getD, h₂]

/-- The weight of labels that fit is bounded. -/
theorem isBounded (h : FitLabels n m L) : IsBounded n (spreadWeight m L) := fun i => by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.2 ?_⟩
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : (i : ℕ) < (spreadSlots L).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 (List.getElem_mem hi)
    rcases List.mem_cons.1 hx with e | e
    · exact e.le.trans (h.1 a ha).2
    · simp [List.eq_of_mem_replicate e]
  · rw [List.getElem?_eq_none (by omega)]
    exact n.zero_le

/-- The object of the weight of labels that fit is their sequence. -/
theorem weightLabels_eq (h : FitLabels n m L) :
    weightLabels n (spreadWeight m L) = some L := by
  rw [weightLabels, if_pos h.isBounded, h.labels_eq, eraseZeros_spreadSlots, h.eraseZeros_eq]

/-- The labels after a merge fit. -/
theorem merge (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    FitLabels n m (A ++ [a + b] ++ B) := by
  refine ⟨fun x hx => ?_, by have := h.2; simp at this ⊢; omega⟩
  have ha := h.1 a (by simp)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
    List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact h.1 x (by simp [hx])
  · omega
  · exact h.1 x (by simp [hx])

/-- The slots at a merge. -/
theorem spreadSlots_pair (A : List ℕ) (a b : ℕ) (B : List ℕ) :
    spreadSlots (A ++ [a, b] ++ B) = spreadSlots A ++ a :: (List.replicate (2 * a - 1) 0 ++
      b :: (List.replicate (2 * b - 1) 0 ++ spreadSlots B)) := by
  simp [spreadSlots]

/-- **A merge at spread weights is a travelling strand.** -/
theorem merge_travel (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    (∀ l ∈ travelWord m (spreadSlots A).length b (2 * a - 1), l.1 = 1) ∧
      WordBounded n (travelWord m (spreadSlots A).length b (2 * a - 1))
        (spreadWeight m (A ++ [a, b] ++ B)) ∧
      wordAct (act (glRoot m)) (travelWord m (spreadSlots A).length b (2 * a - 1))
        (spreadWeight m (A ++ [a, b] ++ B)) = spreadWeight m (A ++ [a + b] ++ B) ∧
      rungWord n (travelWord m (spreadSlots A).length b (2 * a - 1))
        (spreadWeight m (A ++ [a, b] ++ B)) = travelLadder (spreadSlots A) a b (2 * a - 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := travelWord_spec (j := 2 * a - 1) (P := spreadSlots A) (A := a) (b := b)
    (R := List.replicate (2 * b - 1) 0 ++ spreadSlots B) h.isBounded
    (by rw [h.labels_eq, spreadSlots_pair]) hab
  refine ⟨h₁, h₂, eq_of_labels_eq h₂.target (h.merge hab).isBounded ?_, h₄⟩
  have ha := (h.1 a (by simp)).1
  have hb := (h.1 b (by simp)).1
  rw [h₃, (h.merge hab).labels_eq, spreadSlots_append, spreadSlots_append, spreadSlots_cons,
    ← List.append_assoc (List.replicate (2 * a - 1 + 1) 0), ← List.replicate_add,
    show 2 * a - 1 + 1 + (2 * b - 1) = 2 * (a + b) - 1 by omega]
  simp [spreadSlots]

end FitLabels

end FoamCat
