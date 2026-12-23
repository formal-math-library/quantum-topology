/-
The action of left-directed webs on sequences of labels.
-/
import Canon.FoamCategories.Foam.Web

/-!
# Left-directed webs act locally

* `FoamCat.wordAct_map_shift`: a web moved to the right acts on the middle of a sequence.
* `FoamCat.zero_notMem_eraseZeros`, `FoamCat.eraseZeros_eq_self`: erased sequences.
-/

open PresentedBicategory

namespace FoamCat

variable {n : ℕ}

attribute [simp] eraseZeros_append eraseZeros_cons_zero

/-- Nothing is erased from the empty sequence. -/
@[simp]
theorem eraseZeros_nil : eraseZeros [] = [] := rfl

/-- A sequence without the label `0` is unchanged. -/
theorem eraseZeros_eq_self {l : List ℕ} (h : 0 ∉ l) : eraseZeros l = l :=
  List.filter_eq_self.2 fun a ha => decide_eq_true fun (e : a = 0) => h (e ▸ ha)

/-- An erased sequence has no label `0`. -/
theorem zero_notMem_eraseZeros (l : List ℕ) : 0 ∉ eraseZeros l := by
  simp [eraseZeros]

/-- Erasing twice is erasing once. -/
@[simp]
theorem eraseZeros_eraseZeros (l : List ℕ) : eraseZeros (eraseZeros l) = eraseZeros l :=
  eraseZeros_eq_self (zero_notMem_eraseZeros l)

/-- The zero object absorbs every vertex. -/
@[simp]
theorem webAct_none (s : WebStep) : webAct n s none = none := rfl

/-- The zero object absorbs every web. -/
@[simp]
theorem wordAct_webAct_none (w : List WebStep) : wordAct (webAct n) w none = none := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

/-- A merge and a split only see the labels from their position on. -/
theorem WebStep.apply_shift (s : WebStep) (l : List ℕ) (t : List ℕ) :
    (s.shift l.length).apply n (l ++ t) = (s.apply n t).map (l ++ ·) := by
  induction l with
  | nil => cases s <;> simp [WebStep.shift]
  | cons x l ih =>
    cases s with
    | merge p =>
      simp only [WebStep.shift, WebStep.apply] at ih
      simp only [WebStep.shift, WebStep.apply, List.length_cons, List.cons_append,
        Nat.add_right_comm _ 1 p, WebStep.mergeLabels, ih, Option.map_map]
      rfl
    | split p a =>
      simp only [WebStep.shift, WebStep.apply] at ih
      simp only [WebStep.shift, WebStep.apply, List.length_cons, List.cons_append,
        Nat.add_right_comm _ 1 p, WebStep.splitLabels, ih, Option.map_map]
      rfl

/-- A vertex that fits a sequence does not see the labels written after it. -/
theorem WebStep.apply_append {s : WebStep} {t t' : List ℕ} (h : s.apply n t = some t')
    (r : List ℕ) : s.apply n (t ++ r) = some (t' ++ r) := by
  cases s with
  | merge p =>
    induction p generalizing t t' with
    | zero =>
      match t, h with
      | a :: b :: t, h =>
        simp only [WebStep.apply, WebStep.mergeLabels, List.cons_append] at h ⊢
        split_ifs at h ⊢ with hab
        cases h
        rfl
      | [_], h => simp [WebStep.apply, WebStep.mergeLabels] at h
      | [], h => simp [WebStep.apply, WebStep.mergeLabels] at h
    | succ p ih =>
      match t, h with
      | a :: t, h =>
        simp only [WebStep.apply, WebStep.mergeLabels, List.cons_append, Option.map_eq_some_iff]
          at h ⊢
        obtain ⟨t₁, ht, rfl⟩ := h
        exact ⟨t₁ ++ r, ih ht, rfl⟩
      | [], h => simp [WebStep.apply, WebStep.mergeLabels] at h
  | split p a =>
    induction p generalizing t t' with
    | zero =>
      match t, h with
      | c :: t, h =>
        simp only [WebStep.apply, WebStep.splitLabels, List.cons_append] at h ⊢
        split_ifs at h ⊢ with hac
        cases h
        rfl
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h
    | succ p ih =>
      match t, h with
      | c :: t, h =>
        simp only [WebStep.apply, WebStep.splitLabels, List.cons_append, Option.map_eq_some_iff]
          at h ⊢
        obtain ⟨t₁, ht, rfl⟩ := h
        exact ⟨t₁ ++ r, ih ht, rfl⟩
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h

/-- A web moved to the right acts on the middle part of a sequence. -/
theorem wordAct_map_shift {w : List WebStep} {t t' : List ℕ}
    (h : wordAct (webAct n) w (some t) = some t') (l r : List ℕ) :
    wordAct (webAct n) (w.map (WebStep.shift l.length)) (some (l ++ t ++ r)) =
      some (l ++ t' ++ r) := by
  induction w generalizing t' with
  | nil => cases h; rfl
  | cons s w ih =>
    simp only [wordAct_cons] at h
    cases hw : wordAct (webAct n) w (some t) with
    | none => simp [hw] at h
    | some t₁ =>
      rw [hw] at h
      simp only [List.map_cons, wordAct_cons, ih hw]
      have h₁ : s.apply n t₁ = some t' := h
      simp [webAct, List.append_assoc, WebStep.apply_shift,
        WebStep.apply_append h₁ r]

end FoamCat
