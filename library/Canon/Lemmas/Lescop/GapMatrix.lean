/-
The matrices of a closed braid on its gaps, and the sums over its paths of states.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Burau.Basic
import Canon.Lemmas.Lescop.SortedMinor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Gap matrices of a braid word

A braid word on `n + 1` strands has the `n + 2` gaps to the left of, between and to the right of
the strands.  A state of the closure chooses at every crossing one of its four corners, and
along the word the gaps whose region is already chosen form a set that changes at each letter.
The weighted sum over these paths from one set to another is a minor of one matrix, the gap
matrix of the word.

* `Lescop.pathSum`, `Lescop.gapMatrix`.
* `Lescop.pathSum_eq_sortedMinor`: the path sums are minors of the gap matrix.
-/

namespace Lescop

open Matrix Finset

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The gap between the two strands of a letter. -/
def midGap (i : Fin (n + 1 - 1)) : Fin (n + 2) := ⟨i.val + 1, by omega⟩

/-- The gap at the corner with index `k` of a crossing: left, right, or between the strands. -/
def cornerGap (i : Fin (n + 1 - 1)) (k : ZMod 4) : Fin (n + 2) :=
  if k = 3 then ⟨i.val, by omega⟩ else if k = 1 then ⟨i.val + 2, by omega⟩ else midGap i

/-- The weights of the corners below, right, above and left of a crossing of sign `b` whose
strands have the colours `l` and `r` on top. -/
def cornerWeight (b : Bool) (l r : Rˣ) (k : ZMod 4) : R :=
  bif b then
    if k = 0 then -((l⁻¹ : Rˣ) : R) else if k = 1 then 1 else if k = 2 then (r : R)
    else (r : R) * ((l⁻¹ : Rˣ) : R)
  else
    if k = 0 then -(r : R) else if k = 1 then ((l⁻¹ : Rˣ) : R) * (r : R)
    else if k = 2 then ((l⁻¹ : Rˣ) : R) else 1

/-- The weight of the corner above a crossing. -/
def aboveUnit (b : Bool) (l r : Rˣ) : Rˣ := bif b then r else l⁻¹

/-- The weight of the corner above a crossing is a unit. -/
theorem cornerWeight_two (b : Bool) (l r : Rˣ) :
    cornerWeight b l r 2 = (aboveUnit b l r : R) := by
  cases b <;> simp [cornerWeight, aboveUnit, show (2 : ZMod 4) ≠ 0 from by decide,
    show (2 : ZMod 4) ≠ 1 from by decide]

/-- The colours below a letter. -/
def coloursBelow (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) : Fin (n + 1) → Rˣ :=
  T ∘ Equiv.swap (Burau.lo a.1) (Burau.hi a.1)

/-- The colours below a word. -/
def coloursAfter : List (Fin (n + 1 - 1) × Bool) → (Fin (n + 1) → Rˣ) → Fin (n + 1) → Rˣ
  | [], T => T
  | a :: w, T => coloursAfter w (coloursBelow a T)

/-- The corner `k` of the letter `a` may be chosen from the set `σ` of covered gaps. -/
abbrev CanChoose (a : Fin (n + 1 - 1) × Bool) (σ : Finset (Fin (n + 2))) (k : ZMod 4) : Prop :=
  (k = 2 → midGap a.1 ∉ σ) ∧
    (k ≠ 2 → midGap a.1 ∈ σ ∧ cornerGap a.1 k ∉ σ.erase (midGap a.1))

/-- The covered gaps after the corner `k` of the letter `a` is chosen. -/
def nextGaps (a : Fin (n + 1 - 1) × Bool) (σ : Finset (Fin (n + 2))) (k : ZMod 4) :
    Finset (Fin (n + 2)) :=
  if k = 2 then σ.erase (midGap a.1) else insert (cornerGap a.1 k) (σ.erase (midGap a.1))

/-- The weighted sum over the paths of covered gaps from `σ` to `τ`. -/
def pathSum : List (Fin (n + 1 - 1) × Bool) → (Fin (n + 1) → Rˣ) → Finset (Fin (n + 2)) →
    Finset (Fin (n + 2)) → R
  | [], _, σ, τ => if σ = τ then 1 else 0
  | a :: w, T, σ, τ => ∑ k : ZMod 4, if CanChoose a σ k then
      cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) k *
        pathSum w (coloursBelow a T) (nextGaps a σ k) τ
    else 0

/-- The column of the gap of a letter in its gap matrix. -/
def gapColumn (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) : Fin (n + 2) → R :=
  fun g => ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
    (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 *
        (Pi.single (midGap a.1) 1 : Fin (n + 2) → R) g +
      cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 *
        (Pi.single (cornerGap a.1 3) 1 : Fin (n + 2) → R) g +
      cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 *
        (Pi.single (cornerGap a.1 1) 1 : Fin (n + 2) → R) g)

/-- The gap matrix of a letter. -/
def gapLetter (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).updateCol (midGap a.1) (gapColumn a T)

/-- The gap matrix of a word, the first letter acting first. -/
def gapMatrix : List (Fin (n + 1 - 1) × Bool) → (Fin (n + 1) → Rˣ) →
    Matrix (Fin (n + 2)) (Fin (n + 2)) R
  | [], _ => 1
  | a :: w, T => gapMatrix w (coloursBelow a T) * gapLetter a T

/-- The product of the weights above the crossings. -/
def aboveProd : List (Fin (n + 1 - 1) × Bool) → (Fin (n + 1) → Rˣ) → Rˣ
  | [], _ => 1
  | a :: w, T =>
    aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) * aboveProd w (coloursBelow a T)

/-- A sum over the four corners. -/
theorem sum_corners {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- Off the gap of the letter a product with its matrix keeps the columns. -/
theorem mul_gapLetter_of_ne (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) {c : Fin (n + 2)} (hc : c ≠ midGap a.1)
    (g : Fin (n + 2)) : (X * gapLetter a T) g c = X g c := by
  rw [gapLetter, mul_updateCol, Matrix.mul_one, updateCol_ne hc]

/-- The column of the gap of the letter in a product with its matrix. -/
theorem mul_gapLetter_mid (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) (g : Fin (n + 2)) :
    (X * gapLetter a T) g (midGap a.1) =
      ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
        (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 * X g (midGap a.1) +
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 * X g (cornerGap a.1 3) +
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 * X g (cornerGap a.1 1)) := by
  rw [gapLetter, mul_updateCol, updateCol_self, mulVec, dotProduct]
  simp only [gapColumn, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, if_true]
  ring

/-- The corners on either side are the neighbours of the gap of the letter. -/
theorem cornerGap_val (i : Fin (n + 1 - 1)) :
    (cornerGap i 0).val = i.val + 1 ∧ (cornerGap i 3).val = i.val ∧
      (cornerGap i 1).val = i.val + 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Replacing the gap of a letter by a neighbour that is absent keeps the order. -/
theorem strictMono_update {k : ℕ} {f : Fin k → Fin (n + 2)} (hf : StrictMono f) {i : Fin k}
    {c : Fin (n + 2)} (hc : c.val + 1 = (f i).val ∨ (f i).val + 1 = c.val)
    (hni : ∀ j, f j ≠ c) : StrictMono (Function.update f i c) := by
  intro x y hxy
  have hxy' := Fin.lt_def.1 (hf hxy)
  have hx : (f x).val ≠ c.val := fun h => hni x (Fin.ext h)
  have hy : (f y).val ≠ c.val := fun h => hni y (Fin.ext h)
  rcases eq_or_ne x i with rfl | hxi
  · rw [Function.update_self, Function.update_of_ne hxy.ne', Fin.lt_def]
    omega
  · rcases eq_or_ne y i with rfl | hyi
    · rw [Function.update_self, Function.update_of_ne hxi, Fin.lt_def]
      omega
    · rw [Function.update_of_ne hxi, Function.update_of_ne hyi]
      exact hf hxy

/-- **The path sums are the minors of the gap matrix.** -/
theorem pathSum_image (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) {k : ℕ}
    {f g : Fin k → Fin (n + 2)} (hf : StrictMono f) (hg : StrictMono g) :
    pathSum w T (univ.image f) (univ.image g) =
      (aboveProd w T : R) * ((gapMatrix w T).submatrix g f).det := by
  induction w generalizing T f with
  | nil =>
    rw [pathSum, aboveProd, gapMatrix, Units.val_one, one_mul]
    split_ifs with h
    · have hfg : f = g := by
        refine StrictMono.range_inj hf hg |>.1 ?_
        have := congrArg (fun s : Finset (Fin (n + 2)) => (s : Set (Fin (n + 2)))) h
        simpa using this
      rw [hfg, submatrix_one _ hg.injective, det_one]
    · obtain ⟨r, hr⟩ : ∃ r, g r ∉ univ.image f := by
        by_contra hcon
        refine h ((eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm)
        · obtain ⟨r, -, rfl⟩ := mem_image.1 hx
          exact not_not.1 fun hn => hcon ⟨r, hn⟩
        · rw [card_image_of_injective _ hf.injective, card_image_of_injective _ hg.injective]
      refine (det_eq_zero_of_row_eq_zero r fun c => ?_).symm
      rw [submatrix_apply, one_apply_ne]
      exact fun e => hr (e ▸ mem_image_of_mem f (mem_univ c))
  | cons a w ih =>
    obtain ⟨v0, v3, v1⟩ := cornerGap_val a.1
    rw [pathSum, aboveProd, Units.val_mul, gapMatrix, sum_corners]
    set X := gapMatrix w (coloursBelow a T)
    set A := aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) with hA
    set P := (aboveProd w (coloursBelow a T) : R) with hP
    by_cases hm : midGap a.1 ∈ univ.image f
    · obtain ⟨i, -, hi⟩ := mem_image.1 hm
      -- the minors with the column of the gap moved
      have key : ∀ q : ZMod 4, q ≠ 2 →
          ((cornerGap a.1 q).val + 1 = (f i).val ∨ (f i).val + 1 = (cornerGap a.1 q).val ∨
            cornerGap a.1 q = f i) →
          (if CanChoose a (univ.image f) q then
              cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) q *
                pathSum w (coloursBelow a T) (nextGaps a (univ.image f) q) (univ.image g)
            else 0) =
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) q *
            (P * ((X.submatrix g f).updateCol i fun r => X (g r) (cornerGap a.1 q)).det) := by
        intro q hq hcase
        have hsub : (X.submatrix g f).updateCol i (fun r => X (g r) (cornerGap a.1 q)) =
            X.submatrix g (Function.update f i (cornerGap a.1 q)) := by
          ext r c
          rcases eq_or_ne c i with rfl | hc <;> simp [*]
        by_cases hv : ∀ j, j ≠ i → f j ≠ cornerGap a.1 q
        · have hcan : CanChoose a (univ.image f) q := by
            refine ⟨fun h => absurd h hq, fun _ => ⟨hm, fun h => ?_⟩⟩
            obtain ⟨hne, j, -, hj⟩ := by simpa only [mem_erase, mem_image] using h
            exact hv j (fun e => hne (by rw [← hj, e, hi])) hj
          have hmono : StrictMono (Function.update f i (cornerGap a.1 q)) := by
            rcases hcase with h | h | h
            · exact strictMono_update hf (Or.inl h) fun j e => by
                rcases eq_or_ne j i with rfl | hj
                · rw [e] at h
                  omega
                · exact hv j hj e
            · exact strictMono_update hf (Or.inr h) fun j e => by
                rcases eq_or_ne j i with rfl | hj
                · rw [e] at h
                  omega
                · exact hv j hj e
            · rw [h, Function.update_eq_self]
              exact hf
          rw [if_pos hcan, hsub, hP, ← ih (coloursBelow a T) hmono]
          congr 1
          rw [nextGaps, if_neg hq]
          congr 1
          ext x
          simp only [mem_insert, mem_erase, mem_image, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨hx, j, rfl⟩)
            · exact ⟨i, Function.update_self ..⟩
            · exact ⟨j, Function.update_of_ne (fun e => hx (by rw [e, hi])) ..⟩
          · rintro ⟨j, rfl⟩
            rcases eq_or_ne j i with rfl | hj
            · exact Or.inl (Function.update_self ..)
            · rw [Function.update_of_ne hj]
              exact Or.inr ⟨fun e => hj (hf.injective (e.trans hi.symm)), j, rfl⟩
        · push Not at hv
          obtain ⟨j, hji, hj⟩ := hv
          rw [det_zero_of_column_eq hji.symm (fun r => by simp [hj, hji]), mul_zero, mul_zero,
            if_neg]
          rintro ⟨-, h⟩
          refine (h hq).2 (mem_erase.2 ⟨fun e => hji (hf.injective ?_), mem_image.2 ?_⟩)
          · rw [hj, e, hi]
          · exact ⟨j, mem_univ _, hj⟩
      rw [key 0 (by decide) (Or.inr (Or.inr (Fin.ext (by rw [hi]; exact v0)))),
        key 1 (by decide) (Or.inr (Or.inl (by rw [hi, v1]; rfl))),
        key 3 (by decide) (Or.inl (by rw [hi, v3]; rfl)), if_neg fun h => h.1 rfl hm, add_zero]
      have hcol : (X * gapLetter a T).submatrix g f = (X.submatrix g f).updateCol i
          (((A⁻¹ : Rˣ) : R) • ((cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 •
                fun r => X (g r) (cornerGap a.1 0)) +
            (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 •
                fun r => X (g r) (cornerGap a.1 3)) +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 •
                fun r => X (g r) (cornerGap a.1 1))) := by
        ext r c
        rcases eq_or_ne c i with rfl | hc
        · rw [submatrix_apply, hi, mul_gapLetter_mid, updateCol_self]
          rfl
        · rw [submatrix_apply, mul_gapLetter_of_ne _ _ _ (fun e => hc (hf.injective
            (e.trans hi.symm))), updateCol_ne hc, submatrix_apply]
      rw [hcol, det_updateCol_smul, det_updateCol_add, det_updateCol_add, det_updateCol_smul,
        det_updateCol_smul, det_updateCol_smul]
      have hAA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
      linear_combination (-(P *
        (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 *
            ((X.submatrix g f).updateCol i fun r => X (g r) (cornerGap a.1 0)).det +
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 *
            ((X.submatrix g f).updateCol i fun r => X (g r) (cornerGap a.1 3)).det +
          cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 *
            ((X.submatrix g f).updateCol i fun r => X (g r) (cornerGap a.1 1)).det))) * hAA
    · have hne : ∀ q : ZMod 4, q ≠ 2 → ¬ CanChoose a (univ.image f) q :=
        fun q hq h => hm (h.2 hq).1
      rw [if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide)), if_neg (hne 3 (by decide)),
        if_pos ⟨fun _ => hm, fun h => absurd rfl h⟩, cornerWeight_two, nextGaps, if_pos rfl,
        erase_eq_self.2 hm, ih (coloursBelow a T) hf, zero_add, zero_add, add_zero, ← mul_assoc]
      congr 2
      ext r c
      exact (mul_gapLetter_of_ne X a T (fun e => hm (e ▸ mem_image_of_mem f (mem_univ c))) _).symm

/-- **The path sums are the sorted minors of the gap matrix.** -/
theorem pathSum_eq_sortedMinor (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    {σ τ : Finset (Fin (n + 2))} (h : σ.card = τ.card) :
    pathSum w T σ τ = (aboveProd w T : R) * sortedMinor (gapMatrix w T) τ σ := by
  have := pathSum_image w T (σ.orderEmbOfFin rfl).strictMono (τ.orderEmbOfFin h.symm).strictMono
  rw [image_orderEmbOfFin_univ, image_orderEmbOfFin_univ] at this
  rw [this, sortedMinor_eq_det _ h.symm rfl]

end Lescop
