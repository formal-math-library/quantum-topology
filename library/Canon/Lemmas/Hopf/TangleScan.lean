/-
The tangle form of a sliced diagram as a sum over the arcs found by the scan of the diagram.
-/
import Canon.Hopf.TangleForm
import Canon.Lemmas.Diagram.SlicedScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The tangle form through the scan

The state sum `Hopf.tangleForm` of a sliced diagram is rewritten piece by piece.  States of the
strands at a horizontal line are kept as sequences `ℕ → Bool × Fin n`, so that inserting and
removing strands is plain arithmetic on places.

## Main definitions

* `Hopf.pieceOp`, `Hopf.rowOp`, `Hopf.wordOp`: the action of a piece, of a row and of a word on
  functions of the states of a horizontal line.

## Main results

* `Hopf.tangleForm_seg`: the tangle form is the action of the word on the constant `1`.
-/

open TensorProduct Diagram

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- The list of the `c` values of a sequence from the place `b` on. -/
def seg {α : Type*} (l : ℕ → α) (b c : ℕ) : List α := List.ofFn fun j : Fin c => l (b + j)

/-- The sequence obtained from `l` by replacing the `c` values from the place `b` on by the
values of `u`. -/
def splice {α : Type*} (b c : ℕ) {t : ℕ} (u : Fin t → α) (l : ℕ → α) : ℕ → α :=
  fun i => if _h1 : i < b then l i
    else if h : i < b + t then u ⟨i - b, by omega⟩ else l (i - t + c)

/-- The segment of length `c` of a sequence has `c` terms. -/
theorem length_seg {α : Type*} (l : ℕ → α) (b c : ℕ) : (seg l b c).length = c := by
  simp [seg]

/-- A segment of length `c + d` is the segment of its first `c` terms followed by the segment of
the next `d` terms. -/
theorem seg_add {α : Type*} (l : ℕ → α) (b c d : ℕ) :
    seg l b (c + d) = seg l b c ++ seg l (b + c) d := by
  unfold seg
  rw [← List.ofFn_fin_append]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp
  · simp [Nat.add_assoc]

/-- The first `c` terms of a segment of length `c + d`. -/
theorem take_seg_add {α : Type*} (l : ℕ → α) (b c d : ℕ) :
    (seg l b (c + d)).take c = seg l b c := by
  rw [seg_add, List.take_left' (length_seg l b c)]

/-- The last `d` terms of a segment of length `c + d`. -/
theorem drop_seg_add {α : Type*} (l : ℕ → α) (b c d : ℕ) :
    (seg l b (c + d)).drop c = seg l (b + c) d := by
  rw [seg_add, List.drop_left' (length_seg l b c)]

/-- Two sequences that agree on the places from `b` to `b + c` have the same segment there. -/
theorem seg_congr {α : Type*} {l l' : ℕ → α} {b c : ℕ} (h : ∀ i, b ≤ i → i < b + c → l i = l' i) :
    seg l b c = seg l' b c := by
  unfold seg
  congr 1
  funext j
  exact h _ (by omega) (by have := j.2; omega)

/-- After the values `u` have been spliced in at the place `0`, the first segment of the
sequence lists them. -/
theorem seg_splice_zero {α : Type*} (c : ℕ) {t : ℕ} (u : Fin t → α) (l : ℕ → α) :
    seg (splice 0 c u l) 0 t = List.ofFn u := by
  unfold seg splice
  congr 1
  funext j
  have hj := j.2
  simp [hj]

/-- Splicing at the place `b` does not change the terms before `b`. -/
theorem splice_of_lt {α : Type*} (b c : ℕ) {t : ℕ} (u : Fin t → α) (l : ℕ → α) {i : ℕ}
    (h : i < b) : splice b c u l i = l i := by
  simp [splice, h]

/-- The terms of a spliced sequence from the place `b` on are the values spliced in. -/
theorem splice_of_mid {α : Type*} (b c : ℕ) {t : ℕ} (u : Fin t → α) (l : ℕ → α) {i : ℕ}
    (h1 : b ≤ i) (h2 : i < b + t) : splice b c u l i = u ⟨i - b, by omega⟩ := by
  have : ¬ i < b := by omega
  simp [splice, this, h2]

/-- After the values spliced in, a spliced sequence continues with the terms of the old
sequence that follow the terms replaced. -/
theorem splice_of_ge {α : Type*} (b c : ℕ) {t : ℕ} (u : Fin t → α) (l : ℕ → α) {i : ℕ}
    (h : b + t ≤ i) : splice b c u l i = l (i - t + c) := by
  have h1 : ¬ i < b := by omega
  have h2 : ¬ i < b + t := by omega
  simp [splice, h1, h2]

/-- Splicing in two blocks of values one after the other at the same place is splicing in
their concatenation. -/
theorem splice_append {α : Type*} (b c d : ℕ) {t t' : ℕ} (u : Fin t → α) (u' : Fin t' → α)
    (l : ℕ → α) :
    splice b (c + d) (Fin.append u u') l = splice b c u (splice (b + c) d u' l) := by
  funext i
  by_cases h1 : i < b
  · rw [splice_of_lt _ _ _ _ h1, splice_of_lt _ _ _ _ h1, splice_of_lt _ _ _ _ (by omega)]
  · by_cases h2 : i < b + t
    · rw [splice_of_mid _ _ _ _ (by omega) (by omega), splice_of_mid _ _ _ _ (by omega) h2]
      have : (⟨i - b, by omega⟩ : Fin (t + t')) = Fin.castAdd t' ⟨i - b, by omega⟩ := rfl
      rw [this, Fin.append_left]
    · by_cases h3 : i < b + (t + t')
      · rw [splice_of_mid _ _ _ _ (by omega) h3, splice_of_ge _ _ _ _ (by omega),
          splice_of_mid _ _ _ _ (by omega) (by omega)]
        have : (⟨i - b, by omega⟩ : Fin (t + t')) = Fin.natAdd t ⟨i - b - t, by omega⟩ := by
          ext
          simp
          omega
        rw [this, Fin.append_right]
        congr 1
        ext
        simp
        omega
      · rw [splice_of_ge _ _ _ _ (by omega), splice_of_ge _ _ _ _ (by omega),
          splice_of_ge _ _ _ _ (by omega)]
        congr 1
        omega

/-- The action of an elementary piece on functions of the states of a horizontal line: the
piece sits with its lower ends at the places `b, b + 1, …`; the states of its upper ends are
summed over. -/
noncomputable def pieceOp (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (e : Elementary) (b : ℕ) (G : (ℕ → Bool × Fin n) → k) (l : ℕ → Bool × Fin n) : k :=
  ∑ u : Fin (e.ends true) → Bool × Fin n,
    pieceWeight ρ R κ e (seg l b (e.ends false)) (List.ofFn u) * G (splice b (e.ends false) u l)

/-- The action of a row of pieces, the first of which has its lower ends from the place `b`
on. -/
noncomputable def rowOp (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A) :
    List Elementary → ℕ → ((ℕ → Bool × Fin n) → k) → (ℕ → Bool × Fin n) → k
  | [], _, G => G
  | e :: s, b, G => rowOp ρ R κ s (b + e.ends false) (pieceOp ρ R κ e b G)

/-- The action of a word, row after row from the top. -/
noncomputable def wordOp (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (G : (ℕ → Bool × Fin n) → k) : (ℕ → Bool × Fin n) → k :=
  w.foldl (fun G s => rowOp ρ R κ s 0 G) G

/-- The number of ends of a row on one side: those of its first piece and those of the other
pieces. -/
theorem simpleEnds_cons (e : Elementary) (s : List Elementary) (b : Bool) :
    simpleEnds (e :: s) b = e.ends b + simpleEnds s b := rfl

/-- The action of a row on a function of the states of the boundary is the sum, over the states
of the upper ends of the row, of the weight of the row times the function at the boundary in
which these states are spliced in. -/
theorem sum_rowWeight_eq_rowOp (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (s : List Elementary) (b : ℕ) (G : (ℕ → Bool × Fin n) → k) (l : ℕ → Bool × Fin n) :
    ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
      rowWeight ρ R κ s (seg l b (simpleEnds s false)) (List.ofFn u) *
        G (splice b (simpleEnds s false) u l) = rowOp ρ R κ s b G l := by
  induction s generalizing b G l with
  | nil =>
    have : ∀ u : Fin (simpleEnds ([] : List Elementary) true) → Bool × Fin n,
        List.ofFn u = [] := fun u => rfl
    simp only [rowOp]
    rw [Fintype.sum_eq_single (fun i : Fin (simpleEnds ([] : List Elementary) true) =>
      i.elim0) (fun u hu => absurd (funext fun i => i.elim0) hu)]
    have h2 : splice b (simpleEnds ([] : List Elementary) false)
        (fun i : Fin (simpleEnds ([] : List Elementary) true) => (i.elim0 : Bool × Fin n)) l = l := by
      funext i
      unfold splice
      by_cases h : i < b
      · simp [h]
      · have : ¬ (i < b + simpleEnds ([] : List Elementary) true) := by
          simpa [simpleEnds] using h
        simp only [h, this, dif_neg, not_false_iff]
        congr 1
    rw [h2]
    simp [rowWeight, seg, simpleEnds]
  | cons e s ih =>
    simp only [rowOp]
    rw [← ih]
    simp only [pieceOp, Finset.mul_sum]
    rw [Finset.sum_comm]
    change ∑ u : Fin (e.ends true + simpleEnds s true) → Bool × Fin n,
      rowWeight ρ R κ (e :: s) (seg l b (e.ends false + simpleEnds s false)) (List.ofFn u) *
        G (splice b (e.ends false + simpleEnds s false) u l) = _
    symm
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.appendEquiv (e.ends true) (simpleEnds s true)) _ _ ?_
    rintro ⟨u, u'⟩
    have hap : Fin.appendEquiv (e.ends true) (simpleEnds s true) (u, u') = Fin.append u u' := rfl
    rw [hap]
    simp only [rowWeight]
    rw [List.ofFn_fin_append]
    have hl1 : (List.ofFn u).length = e.ends true := by simp
    rw [List.take_left' hl1, List.drop_left' hl1]
    rw [take_seg_add, drop_seg_add, splice_append]
    have hseg : seg (splice (b + e.ends false) (simpleEnds s false) u' l) b (e.ends false) =
        seg l b (e.ends false) := by
      apply seg_congr
      intro i _ hi
      exact splice_of_lt _ _ _ _ hi
    rw [hseg]
    ring

/-- The action of two words put one below the other is the action of the first followed by the
action of the second. -/
theorem wordOp_append (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w w' : List (List Elementary)) (G : (ℕ → Bool × Fin n) → k) :
    wordOp ρ R κ (w ++ w') G = wordOp ρ R κ w' (wordOp ρ R κ w G) := by
  simp [wordOp, List.foldl_append]

/-- The form obtained from a function `H` of the states of a horizontal line by the rows of a
word `w`, as in the definition of `Hopf.tangleForm`, is the action of `w` on `H`, when `H` is
read on sequences of states. -/
theorem foldl_rowWeight_seg (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (b t : ℕ) (hw : IsSliced w b t)
    (H : List (Bool × Fin n) → k) (l : ℕ → Bool × Fin n) :
    w.foldl
      (fun G s l => ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
        rowWeight ρ R κ s l (List.ofFn u) * G (List.ofFn u)) H (seg l 0 b) =
      wordOp ρ R κ w (fun l => H (seg l 0 t)) l := by
  induction w generalizing t H l with
  | nil =>
    have : b = t := hw
    subst this
    rfl
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := hw
    subst h1
    have key : (fun l : ℕ → Bool × Fin n => ∑ u : Fin (simpleEnds s true) → Bool × Fin n,
        rowWeight ρ R κ s (seg l 0 (simpleEnds s false)) (List.ofFn u) * H (List.ofFn u)) =
        rowOp ρ R κ s 0 (fun l => H (seg l 0 (simpleEnds s true))) := by
      funext l'
      rw [← sum_rowWeight_eq_rowOp]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [seg_splice_zero]
    simp only [List.foldl_cons]
    rw [ih _ h2]
    rw [show wordOp ρ R κ (s :: w) (fun l => H (seg l 0 (simpleEnds s true))) =
      wordOp ρ R κ w (rowOp ρ R κ s 0 (fun l => H (seg l 0 (simpleEnds s true)))) from rfl,
      ← key]

/-- The tangle form of a sliced word without upper ends, on the states of its lower ends read
off a sequence. -/
theorem tangleForm_seg (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (b : ℕ) (hw : IsSliced w b 0) (l : ℕ → Bool × Fin n) :
    tangleForm ρ R κ w (seg l 0 b) = wordOp ρ R κ w (fun _ => 1) l := by
  unfold tangleForm
  rw [foldl_rowWeight_seg ρ R κ w b 0 hw]
  rfl

end Hopf
