/-
The differences of cumulants of the two signs of a letter.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.First
import Canon.Lemmas.LMOV.Configuration.Validity

/-!
# Cumulants at a crossing

The differences of the cumulants of the two signs of any letter of the word: reading the word
from that letter reduces them to the crossing at the first letter.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.khat_flip_of_notMem`, `khat_flip_ordinary`, `khat_flip_arc`,
  `khat_flip_mixed`, `khat_flip_self`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable

variable {C C' : Config} {u v : List (ℕ × Bool)} {i : ℕ} {R : Type*} [CommRing R] {P : Setting R}
  {N : ℕ} {A : Finset ℕ} {a b : ℕ}

/-- Configurations with equally many marked positions have the same error terms. -/
theorem isErrorTerm_iff_of_markedPositions {r : ℕ} {x : R}
    (h : C'.markedPositions = C.markedPositions) :
    C'.IsErrorTerm P N r x ↔ C.IsErrorTerm P N r x := by
  rw [IsErrorTerm, IsErrorTerm, errorSet, errorSet, h]

/-- Merging commutes with reading the word from the crossing. -/
theorem rotate_merge (m : Bool) :
    (C.merge u v a b m).rotate u v = (C.rotate u ((i, true) :: v)).merge [] (v ++ u) a b m := by
  simp [rotate, merge, sizesAfter_eq, Function.comp_def]

/-- Splitting commutes with reading the word from the crossing. -/
theorem rotate_split (c : ℕ) :
    (C.split u v (wordPerm u (i + 1)) c).rotate u v =
      (C.rotate u ((i, true) :: v)).split [] (v ++ u) (i + 1) c := by
  classical
  have e : wordPerm (v ++ u) =
      (wordPerm u)⁻¹ * wordPerm (u ++ v) * ((wordPerm u)⁻¹)⁻¹ := by
    rw [wordPerm_append, wordPerm_append, inv_inv, inv_mul_cancel_left]
  simp only [rotate, split, sizesAfter_eq, List.nil_append, Config.mk.injEq, Function.comp_apply,
    true_and, and_true]
  funext p
  simp only [Function.comp_apply]
  rw [e, Equiv.Perm.sameCycle_conj, inv_inv]

/-- The word read from the crossing still fits. -/
theorem strands_rotate_le (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (i, true) :: v) :
    (C.rotate u ((i, true) :: v)).strands P.n (C.rotate u ((i, true) :: v)).classes ≤ N := by
  rwa [rotate_classes hC hw, rotate_strands hC hw]

/-- The difference of the two signs is the difference at the first letter. -/
theorem khat_sub_eq_first (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (i, true) :: v) :
    C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A =
      (C.rotate u ((i, true) :: v)).khat P N A -
        ((C.rotate u ((i, true) :: v)).withWord ((i, false) :: (v ++ u))).khat P N A := by
  rw [khat_rotate P hC hw hN, ← khat_rotate P (C := C.withWord (u ++ (i, false) :: v))
    (v := (i, false) :: v) (hC.withWord_flip (hw ▸ SignFlip.flip u v i true)) rfl hN]
  rfl

/-- **A crossing without both its classes** keeps the cumulant. -/
theorem khat_flip_of_notMem (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (i, true) :: v)
    (h : ¬(sizesAfter u C.lab i ∈ A ∧ sizesAfter u C.lab (i + 1) ∈ A)) :
    C.khat P N A = (C.withWord (u ++ (i, false) :: v)).khat P N A := by
  refine sub_eq_zero.1 ?_
  rw [khat_sub_eq_first hC hN hw, sub_eq_zero]
  exact Cumulant.cumulant_congr fun B hB _ =>
    value_flip_of_notMem (C := C.rotate u ((i, true) :: v)) rfl fun hh => h ⟨hB hh.1, hB hh.2⟩

/-- **Two ordinary classes.** -/
theorem khat_flip_ordinary (hC : C.IsValid)
    (hN : C.strands P.n C.classes ≤ N) (hw : C.word = u ++ (i, true) :: v)
    (ha : sizesAfter u C.lab i = a) (hb : sizesAfter u C.lab (i + 1) = b)
    (haA : a ∈ A) (hbA : b ∈ A) (hma : C.marked a = false) (hmb : C.marked b = false) :
    C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A =
      skeinZ P.s * (C.merge u v a b false).khat P N (if a = b then A else A.erase b) := by
  have hw₁ : (C.rotate u ((i, true) :: v)).word = (i, true) :: (v ++ u) := rfl
  obtain ⟨hM, -, hs, -⟩ := hC.merge hw ha hb (μ := false) (Or.inr rfl) ⟨hma, hmb⟩
  rw [khat_sub_eq_first hC hN hw, khat_first_ordinary (hC.rotate hw) hw₁
    (strands_rotate_le hC hN hw) ha hb haA hbA hma hmb (rotate_merge (i := i) _ ▸ hM.rotate rfl),
    ← rotate_merge, khat_rotate P hM rfl ((hs P.n).trans_le hN)]

variable {ys ym : Hk P.s (P.n + P.n)} {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n}

/-- **A marked class and an ordinary one.** -/
theorem khat_flip_arc (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (hw : C.word = u ++ (i, true) :: v)
    (ha : sizesAfter u C.lab i = a)
    (hb : sizesAfter u C.lab (i + 1) = b) (haA : a ∈ A) (hbA : b ∈ A)
    (hm : C.marked a ≠ C.marked b) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 1) E ∧ (ya = 0 → ya' = 0 → E = 0) ∧
      C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A = skeinE P.s P.n ^ 2 * E := by
  have hw₁ : (C.rotate u ((i, true) :: v)).word = (i, true) :: (v ++ u) := rfl
  obtain ⟨E, hE, h0, h⟩ := khat_first_arc (hC.rotate hw) hw₁ (strands_rotate_le hC hN hw) hL
    ((rotate_classes hC hw).symm ▸ hA) ha hb haA hbA hm
  exact ⟨E, (isErrorTerm_iff_of_markedPositions (rotate_markedPositions hC hw)).1 hE, h0,
    (khat_sub_eq_first hC hN hw).trans h⟩

/-- **Two marked classes.** -/
theorem khat_flip_mixed (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (hw : C.word = u ++ (i, true) :: v)
    (ha : sizesAfter u C.lab i = a)
    (hb : sizesAfter u C.lab (i + 1) = b) (haA : a ∈ A) (hbA : b ∈ A) (hma : C.marked a = true)
    (hmb : C.marked b = true) (hab : a ≠ b) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 2) E ∧ (ym = 0 → E = 0) ∧
      C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A =
        (P.n : R) * skeinE P.s P.n ^ 2 * (C.merge u v a b true).khat P N (A.erase b) +
          skeinE P.s P.n ^ 4 * E := by
  have hw₁ : (C.rotate u ((i, true) :: v)).word = (i, true) :: (v ++ u) := rfl
  obtain ⟨hM, -, hs, -⟩ := hC.merge hw ha hb (μ := true) (Or.inl hab) ⟨hma, hmb⟩
  obtain ⟨E, hE, h0, h⟩ := khat_first_mixed (hC.rotate hw) hw₁ (strands_rotate_le hC hN hw) hL
    ((rotate_classes hC hw).symm ▸ hA) ha hb haA hbA hma hmb hab
    (rotate_merge (i := i) _ ▸ hM.rotate rfl)
  refine ⟨E, (isErrorTerm_iff_of_markedPositions (rotate_markedPositions hC hw)).1 hE, h0, ?_⟩
  rw [khat_sub_eq_first hC hN hw, h, ← rotate_merge, khat_rotate P hM rfl ((hs P.n).trans_le hN)]

/-- **A marked class with itself.** -/
theorem khat_flip_self (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (hw : C.word = u ++ (i, true) :: v) {c : ℕ}
    (ha : sizesAfter u C.lab i = a)
    (hb : sizesAfter u C.lab (i + 1) = a) (haA : a ∈ A) (hma : C.marked a = true)
    (hc : c ∉ C.classes) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 1) E ∧ (ys = 0 → E = 0) ∧
      C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A =
        (C.split u v (wordPerm u (i + 1)) c).khat P N (insert c A) +
          ∑ T ∈ (A.erase a).powerset,
            (C.split u v (wordPerm u (i + 1)) c).khat P N (insert a T) *
              (C.split u v (wordPerm u (i + 1)) c).khat P N (insert c (A.erase a \ T)) +
          skeinE P.s P.n ^ 2 * E := by
  have hw₁ : (C.rotate u ((i, true) :: v)).word = (i, true) :: (v ++ u) := rfl
  obtain ⟨hS, hcl, hs, -⟩ := hC.split hw ha hb hma hc
  obtain ⟨E, hE, h0, h⟩ := khat_first_self (hC.rotate hw) hw₁ (strands_rotate_le hC hN hw) hL
    ((rotate_classes hC hw).symm ▸ hA) ha hb haA hma (c := c)
    ((rotate_classes hC hw).symm ▸ hc) (rotate_split (i := i) c ▸ hS.rotate rfl)
    (by rw [← rotate_split, rotate_classes hS rfl, hcl, rotate_classes hC hw])
  refine ⟨E, (isErrorTerm_iff_of_markedPositions (rotate_markedPositions hC hw)).1 hE, h0, ?_⟩
  simp only [khat_sub_eq_first hC hN hw, h, ← rotate_split,
    khat_rotate P hS rfl ((hs P.n).trans_le hN)]

end LMOV.Configuration.Config
