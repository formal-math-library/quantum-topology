/-
Functions on cells that take items out of the list.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis.Koszul

/-!
# Taking items out of a cell

A function `F x l` of an item and a list gives a function `pull d F` of lists: the sum over the
items `x`, with the sign of moving `x` to the front.  It has the signs of changes of representative
if `F` has them in both arguments.  `onDisc` and `onEdge` make functions of discs and of edges with
these signs from functions that read a word from its first slot and an edge from its first end.

## Main definitions

* `FurtherNotions.CircleCap.pull`: taking out one item.
* `FurtherNotions.CircleCap.onDisc`, `FurtherNotions.CircleCap.onEdge`: functions of a disc and of an edge.

## Main results

* `FurtherNotions.CircleCap.IsKoszulPair.pull`: taking out an item keeps the signs.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}

/-- Zero has the signs of changes of representative. -/
theorem isKoszul_zero : IsKoszul d n (fun _ : CellList α β => (0 : Q)) where
  exchange _ _ _ _ _ := by simp
  rotate _ _ _ _ _ := by simp
  reverse _ _ _ _ _ := by simp

/-- Multiples have the signs of changes of representative. -/
theorem isKoszul_smul {f : CellList α β → Q} (hf : IsKoszul d n f) (u : ℤˣ) :
    IsKoszul d n fun l => u • f l where
  exchange pre post x y h := by
    rw [hf.exchange pre post x y h, smul_comm]
  rotate pre post q t h := by
    rw [hf.rotate pre post q t h, smul_comm]
  reverse pre post a b h := by
    rw [hf.reverse pre post a b h, smul_comm]

/-- Sums have the signs of changes of representative. -/
theorem isKoszul_add {f g : CellList α β → Q} (hf : IsKoszul d n f) (hg : IsKoszul d n g) :
    IsKoszul d n fun l => f l + g l where
  exchange pre post x y h := by
    rw [hf.exchange pre post x y h, hg.exchange pre post x y h, smul_add]
  rotate pre post q t h := by
    rw [hf.rotate pre post q t h, hg.rotate pre post q t h, smul_add]
  reverse pre post a b h := by
    rw [hf.reverse pre post a b h, hg.reverse pre post a b h, smul_add]

/-- Finite sums have the signs of changes of representative. -/
theorem isKoszul_sum {ι : Type*} (s : Finset ι) {f : ι → CellList α β → Q}
    (hf : ∀ i ∈ s, IsKoszul d n (f i)) : IsKoszul d n fun l => ∑ i ∈ s, f i l where
  exchange pre post x y h := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).exchange pre post x y h
  rotate pre post q t h := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).rotate pre post q t h
  reverse pre post a b h := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).reverse pre post a b h

/-- A function of an item and a list of `n` items that changes in both arguments by the signs of
changes of representative. -/
structure IsKoszulPair (d : ℤ) (n : ℕ) (F : Item α β → CellList α β → Q) : Prop where
  koszul : ∀ x, IsKoszul d n (F x)
  rotate : ∀ h t l, F (disc (h :: t)) l =
    ((t.length + 1 - 3 : ℕ) : ℤ).negOnePow • F (disc (t ++ [h])) l
  reverse : ∀ a b l, F (edge a b) l = d.negOnePow • F (edge b a) l

/-- Take out one item, with the sign of moving it to the front. -/
def pull (d : ℤ) : (Item α β → CellList α β → Q) → CellList α β → Q
  | _, [] => 0
  | F, x :: l => F x l +
      pull d (fun y l' => (x.degree d * y.degree d).negOnePow • F y (x :: l')) l

/-- Taking out an item commutes with signs. -/
theorem pull_smul (u : ℤˣ) (l : CellList α β) : ∀ F : Item α β → CellList α β → Q,
    pull d (fun x l' => u • F x l') l = u • pull d F l := by
  induction l with
  | nil => intro F; simp [pull]
  | cons x l ih =>
    intro F
    simp only [pull, smul_add, ← ih]
    congr 2
    funext y l'
    rw [smul_comm]

/-- Only the values on lists with one item less matter. -/
theorem pull_congr {l : CellList α β} : ∀ {F G : Item α β → CellList α β → Q},
    (∀ x l', l'.length + 1 = l.length → F x l' = G x l') → pull d F l = pull d G l := by
  induction l with
  | nil => intro F G _; rfl
  | cons x l ih =>
    intro F G h
    simp only [pull]
    rw [h x l (by simp), ih fun y l' h' => by rw [h y (x :: l') (by simpa using h')]]

/-- Nothing to take out gives zero. -/
theorem pull_eq_zero {l : CellList α β} : ∀ {F : Item α β → CellList α β → Q},
    (∀ x ∈ l, ∀ l', F x l' = 0) → pull d F l = 0 := by
  induction l with
  | nil => intro F _; rfl
  | cons x l ih =>
    intro F h
    rw [pull, h x (by simp), zero_add]
    exact ih fun y hy l' => by rw [h y (by simp [hy]), smul_zero]

/-- Only the first item can be taken out. -/
theorem pull_cons_eq {x : Item α β} {l : CellList α β} {F : Item α β → CellList α β → Q}
    (h : ∀ y ∈ l, ∀ l', F y l' = 0) : pull d F (x :: l) = F x l := by
  rw [pull, pull_eq_zero fun y hy l' => by rw [h y hy, smul_zero], add_zero]

namespace IsKoszulPair

variable {F : Item α β → CellList α β → Q}

/-- Leaving the first item of the list in place, with its sign. -/
theorem cons (hF : IsKoszulPair d (n + 1) F) (x : Item α β) : IsKoszulPair d n fun y l =>
    (x.degree d * y.degree d).negOnePow • F y (x :: l) where
  koszul y := isKoszul_smul ((hF.koszul y).cons x) _
  rotate h t l := by
    rw [hF.rotate h t, smul_comm]
    congr 4
    simp [degree, cellDim, detCount]
  reverse a b l := by
    rw [hF.reverse a b, smul_comm]
    rfl

/-- **Taking out an item keeps the signs.** -/
theorem pull (hF : IsKoszulPair d n F) : IsKoszul d (n + 1) (pull d F) where
  exchange pre := by
    induction pre generalizing F n with
    | nil =>
      intro post x y h
      obtain rfl : post.length + 1 = n := by simpa using h
      have hxy : CircleCap.pull d (fun z l' => (y.degree d * z.degree d).negOnePow •
            (x.degree d * z.degree d).negOnePow • F z (x :: y :: l')) post =
          (x.degree d * y.degree d).negOnePow •
            CircleCap.pull d (fun z l' => (x.degree d * z.degree d).negOnePow •
              (y.degree d * z.degree d).negOnePow • F z (y :: x :: l')) post := by
        rw [← pull_smul]
        refine pull_congr fun z l' h' => ?_
        have := (hF.koszul z).exchange [] l' x y (by simp; omega)
        simp only [nil_append] at this
        rw [this, smul_comm (x.degree d * y.degree d).negOnePow,
          smul_comm (x.degree d * y.degree d).negOnePow,
          smul_comm (y.degree d * z.degree d).negOnePow]
      simp only [nil_append, CircleCap.pull, hxy, smul_add]
      rw [mul_comm (y.degree d) (x.degree d), smul_smul, Int.units_mul_self, one_smul]
      abel
    | cons z pre ih =>
      intro post x y h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length + 1, by simp at h; omega⟩
      simp only [cons_append, CircleCap.pull]
      rw [(hF.koszul z).exchange pre post x y (by simp at h; omega),
        ih (hF.cons z) post x y (by simp at h; omega), smul_add]
  rotate pre := by
    induction pre generalizing F n with
    | nil =>
      intro post q t h
      obtain rfl : post.length = n := by simpa using h
      have e : degree d (disc (q :: t) : Item α β) = degree d (disc (t ++ [q]) : Item α β) := by
        simp [degree, cellDim, detCount]
      simp only [nil_append, CircleCap.pull, smul_add, ← pull_smul]
      rw [hF.rotate q t]
      congr 1
      refine pull_congr fun z l' h' => ?_
      have := (hF.koszul z).rotate [] l' q t (by simp; omega)
      simp only [nil_append] at this
      rw [this, e, smul_comm]
    | cons z pre ih =>
      intro post q t h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length, by simp at h; omega⟩
      simp only [cons_append, CircleCap.pull]
      rw [(hF.koszul z).rotate pre post q t (by simp at h; omega),
        ih (hF.cons z) post q t (by simp at h; omega), smul_add]
  reverse pre := by
    induction pre generalizing F n with
    | nil =>
      intro post a b h
      obtain rfl : post.length = n := by simpa using h
      simp only [nil_append, CircleCap.pull, smul_add, ← pull_smul]
      rw [hF.reverse a b]
      congr 1
      refine pull_congr fun z l' h' => ?_
      have := (hF.koszul z).reverse [] l' a b (by simp; omega)
      simp only [nil_append] at this
      rw [this, smul_comm]
      rfl
    | cons z pre ih =>
      intro post a b h
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨pre.length + post.length, by simp at h; omega⟩
      simp only [cons_append, CircleCap.pull]
      rw [(hF.koszul z).reverse pre post a b (by simp at h; omega),
        ih (hF.cons z) post a b (by simp at h; omega), smul_add]

end IsKoszulPair

/-- A function of a disc from a function of its word read from any slot. -/
def onDisc (T : List (ℕ × Option L) → CellList α β → Q) : Item α β → CellList α β → Q
  | disc w, l => ∑ i ∈ Finset.range w.length,
      ((i : ℤ) * (w.length - 3 : ℕ)).negOnePow • T (w.rotate i) l
  | _, _ => 0

/-- A function of an edge from a function of its ends in order. -/
def onEdge (d : ℤ) (T : ℕ → ℕ → CellList α β → Q) : Item α β → CellList α β → Q
  | edge a b, l => T a b l + d.negOnePow • T b a l
  | _, _ => 0

/-- The number `n (n - 3)` is even. -/
theorem even_mul_sub_three (n : ℕ) : Even ((n : ℤ) * (n - 3 : ℕ)) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]
    simp
  · rw [Nat.cast_sub h, Int.even_mul, Int.even_sub]
    by_cases he : Even (n : ℤ)
    · exact Or.inl he
    · exact Or.inr ⟨fun h => absurd h he, fun h => absurd h (by decide)⟩

/-- Functions of a disc have the signs of rotations. -/
theorem isKoszulPair_onDisc {T : List (ℕ × Option L) → CellList α β → Q}
    (hT : ∀ w, IsKoszul d n (T w)) : IsKoszulPair d n (onDisc T) where
  koszul x := by
    cases x with
    | disc w => exact isKoszul_sum _ fun i _ => isKoszul_smul (hT _) _
    | _ => exact isKoszul_zero
  rotate h t l := by
    have e (i : ℕ) : (t ++ [h]).rotate i = (h :: t).rotate (i + 1) := by
      rw [Nat.add_comm, ← rotate_rotate]
      simp
    simp only [onDisc, e, length_append, length_cons, length_nil, zero_add]
    rw [Finset.sum_range_succ', Finset.sum_range_succ, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← Int.negOnePow_add]
      congr 2
      push_cast
      ring
    · rw [smul_smul, ← Int.negOnePow_add]
      have h₁ := even_mul_sub_three (t.length + 1)
      have h₂ : ((t.length + 1 - 3 : ℕ) : ℤ) + t.length * (t.length + 1 - 3 : ℕ) =
          ((t.length + 1 : ℕ) : ℤ) * (t.length + 1 - 3 : ℕ) := by
        push_cast
        ring
      rw [h₂, Int.negOnePow_even _ h₁]
      have h₃ : (h :: t).rotate (t.length + 1) = h :: t := rotate_length (h :: t)
      rw [h₃]
      simp
  reverse a b l := by simp [onDisc]

/-- Functions of an edge have the sign of a reversal. -/
theorem isKoszulPair_onEdge {T : ℕ → ℕ → CellList α β → Q} (hT : ∀ a b, IsKoszul d n (T a b)) :
    IsKoszulPair d n (onEdge d T) where
  koszul x := by
    cases x with
    | edge a b => exact isKoszul_add (hT a b) (isKoszul_smul (hT b a) _)
    | _ => exact isKoszul_zero
  rotate h t l := by simp [onEdge]
  reverse a b l := by
    simp only [onEdge, smul_add, smul_smul, Int.units_mul_self, one_smul]
    abel

end FurtherNotions.CircleCap
