/-
The labels of the strands of a box among other strands.
-/
import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.KLR.DotsLeft
import Canon.Lemmas.KLR.NilHeckeDrag

/-!
# The labels of a box among other strands

The strands of a box stand next to each other among other black strands. Dragging a strand over the
box moves the labels.

## Main definitions

* `FurtherNotions.Webster.label`: the label in a place of a row.
* `FurtherNotions.Webster.insertSeq`: the labels of a box among others.

## Main results

* `FurtherNotions.Webster.idem_mul_nilCyc`, `FurtherNotions.Webster.idem_mul_nilCycUp`: a strand passes the
  box.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FoamCat.Webster

variable {I : Type*} {ν g μ : Multiset I}

section Labels

/-- The label in the place `p` of a row, if there is a strand. -/
def label (i : Seq μ) (p : ℕ) : Option I := (List.ofFn i.1)[p]?

/-- The label of a strand. -/
theorem label_of_lt (i : Seq μ) {p : ℕ} (h : p < Multiset.card μ) :
    label i p = some (i ⟨p, h⟩) := by
  rw [label, List.getElem?_eq_getElem (by simpa using h), List.getElem_ofFn]

/-- There are no other strands. -/
theorem label_of_le (i : Seq μ) {p : ℕ} (h : Multiset.card μ ≤ p) : label i p = none :=
  List.getElem?_eq_none (by simpa using h)

/-- Rows with the same labels are equal. -/
theorem ext_label {i j : Seq μ} (h : ∀ p, label i p = label j p) : i = j :=
  Seq.ext fun a => Option.some_injective _ (by rw [← label_of_lt, ← label_of_lt, h])

/-- The labels after two neighbours are exchanged. -/
theorem label_swap (a : Fin (Multiset.card μ - 1)) (i : Seq μ) (p : ℕ) :
    label (i.swap a) p = label i (Equiv.swap (a : ℕ) (a + 1) p) := by
  have ha := a.isLt
  rcases Nat.lt_or_ge p (Multiset.card μ) with hp | hp
  · have h1 : Equiv.swap (a : ℕ) (a + 1) p = Equiv.swap (lo a) (hi a) ⟨p, hp⟩ :=
      Fin.val_injective.swap_apply (lo a) (hi a) ⟨p, hp⟩
    rw [label_of_lt _ hp, h1, label_of_lt _ (Fin.isLt _), Seq.swap_apply]
  · rw [label_of_le _ hp, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), label_of_le _ hp]

/-- The labels of `s` placed after the first `q` labels of `i`. -/
def insertSeq (i : Seq ν) (q : ℕ) (s : Seq g) : Seq (ν + g) :=
  seqOfList ((List.ofFn i.1).take q ++ List.ofFn s.1 ++ (List.ofFn i.1).drop q) (by
    rw [← Multiset.coe_add, ← Multiset.coe_add, add_right_comm, Multiset.coe_add,
      List.take_append_drop]
    exact congrArg₂ (· + ·) ((Fin.univ_val_map i.1).symm.trans i.2)
      ((Fin.univ_val_map s.1).symm.trans s.2))

/-- Its labels. -/
theorem label_insertSeq (i : Seq ν) {q : ℕ} (hq : q ≤ Multiset.card ν) (s : Seq g) (p : ℕ) :
    label (insertSeq i q s) p =
      if p < q then label i p else if p < q + Multiset.card g then label s (p - q)
      else label i (p - Multiset.card g) := by
  have hL : ∀ (L : List I) (h : (L : Multiset I) = ν + g), label (seqOfList L h) p = L[p]? := by
    intro L h
    have h1 : L.length = Multiset.card (ν + g) := by rw [← h, Multiset.coe_card]
    rcases Nat.lt_or_ge p (Multiset.card (ν + g)) with hp | hp
    · rw [label_of_lt _ hp, List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [label_of_le _ hp, List.getElem?_eq_none (by omega)]
  have h1 : ((List.ofFn i.1).take q).length = q := by simpa using hq
  rw [insertSeq, hL, label, label, label]
  split_ifs with h2 h3
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt h2]
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), h1]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1
    simp
    omega

/-- After all of them. -/
theorem insertSeq_card (i : Seq ν) (s : Seq g) :
    insertSeq i (Multiset.card ν) s = i.append s := by
  refine ext_label fun p => ?_
  rw [label_insertSeq i le_rfl]
  split_ifs with h1 h2
  · rw [label_of_lt _ h1, label_of_lt _ (by rw [Multiset.card_add]; omega)]
    exact congrArg some (Seq.append_posLeft i s ⟨p, h1⟩).symm
  · rw [label_of_lt s (by omega : p - Multiset.card ν < _), label_of_lt _ (by
      rw [Multiset.card_add]; omega)]
    refine congrArg some ((Seq.append_posRight i s ⟨p - Multiset.card ν, by omega⟩).symm.trans ?_)
    exact congrArg _ (Fin.ext (by simp only [posRight_val]; omega))
  · rw [label_of_le _ (by omega), label_of_le _ (by rw [Multiset.card_add]; omega)]

end Labels

section Drag

variable {k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- A strand that moves from the place `q` to `q + r` takes its label with it. -/
theorem idem_mul_nilCyc_tau {q r : ℕ} (hr : q + r < Multiset.card μ) {i j : Seq μ}
    (h : ∀ p, label j p =
      label i (if p < q then p else if p < q + r then p + 1 else if p = q + r then q else p)) :
    idem Q j * nilCyc (fun a => tau Q μ (q + a)) r =
      nilCyc (fun a => tau Q μ (q + a)) r * idem Q i := by
  induction r generalizing j with
  | zero =>
    rw [nilCyc_zero, mul_one, one_mul, ext_label fun p => (h p).trans (congrArg (label i) ?_)]
    split_ifs <;> omega
  | succ r ih =>
    rw [nilCyc_succ, ← mul_assoc, tau_of_lt Q (by omega : q + r < Multiset.card μ - 1),
      idem_mul_crossSum_comm, mul_assoc, mul_assoc, ih (by omega) fun p => ?_]
    rw [label_swap, h]
    refine congrArg (label i) ?_
    dsimp only
    rcases eq_or_ne p (q + r) with rfl | h1
    · rw [Equiv.swap_apply_left]
      split_ifs <;> omega
    rcases eq_or_ne p (q + r + 1) with rfl | h2
    · rw [Equiv.swap_apply_right]
      split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      split_ifs <;> omega

variable (i : Seq ν) {q : ℕ} (hq : q < Multiset.card ν) (s : Seq g)
include hq

/-- **A strand that moves over a box to the right.** -/
theorem idem_mul_nilCyc :
    idem Q (insertSeq i q s) * nilCyc (fun a => tau Q (ν + g) (q + a)) (Multiset.card g) =
      nilCyc (fun a => tau Q (ν + g) (q + a)) (Multiset.card g) *
        idem Q (insertSeq i (q + 1) s) := by
  refine idem_mul_nilCyc_tau Q (by rw [Multiset.card_add]; omega) fun p => ?_
  rw [label_insertSeq i hq.le, label_insertSeq i hq]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **A strand that moves over a box to the left.** -/
theorem idem_mul_nilCycUp :
    idem Q (insertSeq i (q + 1) s) * nilCycUp (fun a => tau Q (ν + g) (q + a)) (Multiset.card g) =
      nilCycUp (fun a => tau Q (ν + g) (q + a)) (Multiset.card g) *
        idem Q (insertSeq i q s) := by
  have h1 := congrArg (psi Q (ν + g)) (idem_mul_nilCyc Q i hq s)
  have h2 : psi Q (ν + g) (nilCyc (fun a => tau Q (ν + g) (q + a)) (Multiset.card g)) =
      nilCycUp (fun a => tau Q (ν + g) (q + a)) (Multiset.card g) := by
    induction Multiset.card g with
    | zero => exact psi_one Q
    | succ r ih => rw [nilCyc_succ, psi_mul, psi_tau, ih, nilCycUp_succ]
  rw [psi_mul, psi_mul, psi_idem, psi_idem, h2] at h1
  exact h1.symm

end Drag

section Moved

variable {k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- A strand that moves to the right keeps its label. -/
theorem exists_nilCyc_mul_idem {q r : ℕ} (hr : q + r < Multiset.card μ) (i : Seq μ) :
    ∃ j, label j (q + r) = label i q ∧ nilCyc (fun a => tau Q μ (q + a)) r * idem Q i =
      idem Q j * nilCyc (fun a => tau Q μ (q + a)) r := by
  induction r with
  | zero => exact ⟨i, rfl, by rw [nilCyc_zero, mul_one, one_mul]⟩
  | succ r ih =>
    obtain ⟨j, h1, h2⟩ := ih (by omega)
    refine ⟨j.swap ⟨q + r, by omega⟩, ?_, ?_⟩
    · rw [label_swap, ← h1]
      exact congrArg (label j) (Equiv.swap_apply_right _ _)
    · rw [nilCyc_succ, mul_assoc, h2, ← mul_assoc, ← mul_assoc,
        tau_of_lt Q (by omega : q + r < Multiset.card μ - 1), crossSum_mul_idem_comm]

/-- A strand that moves to the left keeps its label. -/
theorem exists_nilCycUp_mul_idem {q r : ℕ} (hr : q + r < Multiset.card μ) (i : Seq μ) :
    ∃ j, label j q = label i (q + r) ∧ nilCycUp (fun a => tau Q μ (q + a)) r * idem Q i =
      idem Q j * nilCycUp (fun a => tau Q μ (q + a)) r := by
  induction r generalizing i with
  | zero => exact ⟨i, rfl, (one_mul _).trans (mul_one _).symm⟩
  | succ r ih =>
    obtain ⟨j, h1, h2⟩ := ih (by omega) (i.swap ⟨q + r, by omega⟩)
    refine ⟨j, ?_, ?_⟩
    · rw [h1, label_swap]
      exact congrArg (label i) (Equiv.swap_apply_left _ _)
    · rw [nilCycUp_succ, mul_assoc, tau_of_lt Q (by omega : q + r < Multiset.card μ - 1),
        crossSum_mul_idem_comm, ← mul_assoc, h2, mul_assoc]

end Moved

end FurtherNotions.Webster
