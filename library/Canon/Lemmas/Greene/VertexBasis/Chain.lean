/-
Lists of vectors forming a chain.
-/
import Canon.Lemmas.Greene.StringLattice
import Mathlib.Data.Matrix.Mul

/-!
# Chains of vectors

A list of vectors is a chain if consecutive ones pair to `-1` and the others to zero; its Gram
matrix is then the chain matrix of the list of its norms.  The weight of a chain sums the
numerators of the prefixes of the norms times the entries at `0`; for a vertex basis of a
changemaker lattice it is the class `k`.

## Main definitions

* `Greene.IsChainList`, `Greene.norms`, `Greene.weightSum`.

## Main statements

* `Greene.IsChainList.append`, `Greene.IsChainList.reverse`: joining and reversing chains.
* `Greene.IsChainList.dotProduct_get`: the Gram matrix.
-/

namespace Greene

open Matrix

variable {ι : Type*} [Fintype ι]

/-- Consecutive vectors pair to `-1`, the others to zero. -/
def IsChainList : List (ι → ℤ) → Prop
  | [] => True
  | x :: l => (∀ y ∈ l.head?, x ⬝ᵥ y = -1) ∧ (∀ y ∈ l.tail, x ⬝ᵥ y = 0) ∧ IsChainList l

/-- The norms of a list of vectors. -/
def norms (l : List (ι → ℤ)) : List ℤ :=
  l.map fun x => x ⬝ᵥ x

/-- The norms of a concatenation. -/
@[simp] theorem norms_append (l m : List (ι → ℤ)) : norms (l ++ m) = norms l ++ norms m :=
  List.map_append ..

/-- The norms of a list by its first vector. -/
@[simp] theorem norms_cons (x : ι → ℤ) (l : List (ι → ℤ)) :
    norms (x :: l) = (x ⬝ᵥ x) :: norms l := rfl

/-- The empty list has no norms. -/
@[simp] theorem norms_nil : norms ([] : List (ι → ℤ)) = [] := rfl

/-- The norms of a reversed list. -/
@[simp] theorem norms_reverse (l : List (ι → ℤ)) : norms l.reverse = (norms l).reverse :=
  List.map_reverse ..

/-- Negation does not change the norms. -/
@[simp] theorem norms_map_neg (l : List (ι → ℤ)) : norms (l.map (-·)) = norms l := by
  simp [norms, Function.comp_def]

/-- The empty list is a chain. -/
theorem isChainList_nil : IsChainList ([] : List (ι → ℤ)) := trivial

/-- A list with one vector is a chain. -/
theorem isChainList_singleton (x : ι → ℤ) : IsChainList [x] :=
  ⟨by simp, by simp, trivial⟩

/-- A chain grows at the front. -/
theorem IsChainList.cons {x : ι → ℤ} {l : List (ι → ℤ)} (h : IsChainList l)
    (h1 : ∀ y ∈ l.head?, x ⬝ᵥ y = -1) (h2 : ∀ y ∈ l.tail, x ⬝ᵥ y = 0) : IsChainList (x :: l) :=
  ⟨h1, h2, h⟩

/-- Two chains join if the adjacent ends pair to `-1` and all other pairs to zero. -/
theorem IsChainList.append {l m : List (ι → ℤ)} (hl : IsChainList l) (hm : IsChainList m)
    (h1 : ∀ x ∈ l.getLast?, ∀ y ∈ m.head?, x ⬝ᵥ y = -1)
    (h2 : ∀ x ∈ l.dropLast, ∀ y ∈ m, x ⬝ᵥ y = 0) (h3 : ∀ x ∈ l, ∀ y ∈ m.tail, x ⬝ᵥ y = 0) :
    IsChainList (l ++ m) := by
  induction l with
  | nil => exact hm
  | cons x l ih =>
    obtain ⟨e1, e2, hl'⟩ := hl
    cases l with
    | nil =>
      exact ⟨fun y hy => h1 x (by simp) y hy, fun y hy => h3 x (by simp) y hy, hm⟩
    | cons z l =>
      refine ⟨fun y hy => e1 y (by simpa using hy), fun y hy => ?_, ih hl'
        (fun a ha => h1 a (by simpa using ha))
        (fun a ha => h2 a (List.mem_cons_of_mem x ha))
        fun a ha => h3 a (List.mem_cons_of_mem x ha)⟩
      rcases List.mem_append.1 (show y ∈ l ++ m from hy) with hy' | hy'
      · exact e2 y hy'
      · exact h2 x List.mem_cons_self y hy'

/-- The two parts of a chain and their pairings. -/
theorem IsChainList.of_append {l m : List (ι → ℤ)} (h : IsChainList (l ++ m)) :
    IsChainList l ∧ IsChainList m ∧ (∀ x ∈ l.getLast?, ∀ y ∈ m.head?, x ⬝ᵥ y = -1) ∧
      (∀ x ∈ l.dropLast, ∀ y ∈ m, x ⬝ᵥ y = 0) ∧ ∀ x ∈ l, ∀ y ∈ m.tail, x ⬝ᵥ y = 0 := by
  induction l with
  | nil => exact ⟨trivial, h, by simp, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨h1, h2, h'⟩ := h
    change IsChainList (l ++ m) at h'
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih h'
    cases l with
    | nil =>
      exact ⟨isChainList_singleton x, g2,
        fun a ha y hy => by obtain rfl : x = a := (by simpa using ha); exact h1 y hy,
        by simp,
        fun a ha y hy => by obtain rfl : a = x := (by simpa using ha); exact h2 y hy⟩
    | cons z l =>
      refine ⟨g1.cons (fun y hy => h1 y (by simpa using hy))
          (fun y hy => h2 y (List.mem_append_left _ hy)), g2, fun a ha => g3 a (by simpa using ha),
        fun a ha y hy => ?_, fun a ha y hy => ?_⟩
      · rcases List.mem_cons.1 (show a ∈ x :: (z :: l).dropLast from ha) with rfl | ha
        · exact h2 y (List.mem_append_right _ hy)
        · exact g4 a ha y hy
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact h2 y (List.mem_append_right _ (List.mem_of_mem_tail hy))
        · exact g5 a ha y hy

/-- Reversing a chain gives a chain. -/
theorem IsChainList.reverse {l : List (ι → ℤ)} (h : IsChainList l) : IsChainList l.reverse := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    obtain ⟨h1, h2, hl⟩ := h
    rw [List.reverse_cons]
    refine (ih hl).append (isChainList_singleton x) (fun a ha y hy => ?_) (fun a ha y hy => ?_)
      (by simp)
    · obtain rfl : y = x := by simpa using hy.symm
      rw [dotProduct_comm]
      exact h1 a (by simpa using ha)
    · obtain rfl : y = x := by simpa using hy
      rw [dotProduct_comm]
      refine h2 a ?_
      rw [List.dropLast_reverse] at ha
      exact List.mem_reverse.1 ha

/-- The negatives of a chain form a chain. -/
theorem IsChainList.map_neg {l : List (ι → ℤ)} (h : IsChainList l) :
    IsChainList (l.map (-·)) := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    obtain ⟨h1, h2, hl⟩ := h
    refine ⟨fun y hy => ?_, fun y hy => ?_, ih hl⟩
    · cases l with
      | nil => simp at hy
      | cons z l =>
        obtain rfl : -z = y := by simpa using hy
        simpa using h1 z rfl
    · cases l with
      | nil => simp at hy
      | cons z l =>
        obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (show y ∈ l.map (-·) from hy)
        simpa using h2 z' hz'

/-- The first vector of a chain pairs with all of it as a row of the chain matrix does. -/
theorem IsChainList.dotProduct_head {x : ι → ℤ} {l : List (ι → ℤ)} (h : IsChainList (x :: l))
    (j : ℕ) (hj : j < l.length) : x ⬝ᵥ l[j] = if j = 0 then -1 else 0 := by
  obtain ⟨h1, h2, -⟩ := h
  cases l with
  | nil => simp at hj
  | cons z l =>
    cases j with
    | zero => simpa using h1 z rfl
    | succ j => simpa using h2 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))

/-- **The Gram matrix of a chain.** -/
theorem IsChainList.dotProduct_get {l : List (ι → ℤ)} (h : IsChainList l) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) :
    l[i] ⬝ᵥ l[j] =
      if i = j then (norms l)[i]'(by simpa [norms] using hi)
      else if i + 1 = j ∨ j + 1 = i then -1 else 0 := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero j).symm]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          h.dotProduct_head j (Nat.lt_of_succ_lt_succ hj)]
        exact if_congr (by omega) rfl rfl
    | succ i =>
      cases j with
      | zero =>
        rw [if_neg (Nat.succ_ne_zero i)]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, dotProduct_comm _ x,
          h.dotProduct_head i (Nat.lt_of_succ_lt_succ hi)]
        exact if_congr (by omega) rfl rfl
      | succ j =>
        simp only [List.getElem_cons_succ, norms_cons, Nat.add_right_cancel_iff]
        exact ih h.2.2 i j _ _

/-- The sum, over the pairs of a norm and a value, of the numerator of the norms before, starting
after `pre`, times the value. -/
def weightSum : List ℤ → List (ℤ × ℤ) → ℤ
  | _, [] => 0
  | pre, (a, c) :: d => c * num pre + weightSum (pre ++ [a]) d

/-- The weight of nothing is zero. -/
@[simp] theorem weightSum_nil (pre : List ℤ) : weightSum pre [] = 0 := rfl

/-- The weight by the first pair. -/
theorem weightSum_cons (pre : List ℤ) (a c : ℤ) (d : List (ℤ × ℤ)) :
    weightSum pre ((a, c) :: d) = c * num pre + weightSum (pre ++ [a]) d := rfl

/-- The weight of a concatenation. -/
theorem weightSum_append (pre : List ℤ) (d e : List (ℤ × ℤ)) :
    weightSum pre (d ++ e) = weightSum pre d + weightSum (pre ++ d.map Prod.fst) e := by
  induction d generalizing pre with
  | nil => simp
  | cons x d ih =>
    obtain ⟨a, c⟩ := x
    rw [List.cons_append, weightSum_cons, weightSum_cons, ih]
    simp [add_assoc]

/-- Zero values weigh nothing. -/
theorem weightSum_eq_zero {pre : List ℤ} {d : List (ℤ × ℤ)} (h : ∀ x ∈ d, x.2 = 0) :
    weightSum pre d = 0 := by
  induction d generalizing pre with
  | nil => rfl
  | cons x d ih =>
    obtain ⟨a, c⟩ := x
    rw [weightSum_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      show c = 0 from h (a, c) List.mem_cons_self]
    simp

end Greene
