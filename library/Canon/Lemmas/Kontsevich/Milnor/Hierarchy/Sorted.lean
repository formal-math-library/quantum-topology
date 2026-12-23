/-
Lists of the elements of a finite set sorted by a key.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Lattice

/-!
# Finite sets listed by increasing key

The legs of a chord diagram on a strand are met in an order; when the legs are points of the
strand, the order is that of their positions.  This file lists the elements of a finite set by
increasing value of a key (`Kontsevich.Milnor.sortBy`) and proves the facts about such lists that
are used to move one leg along a strand: the list is the only duplicate-free list of the elements
of the set along which the key increases, it depends only on the comparisons of the keys, a new
element is inserted between the elements with smaller and with larger keys, and the part of the
list between two keys is a block.

## Main definitions

* `Kontsevich.Milnor.sortBy`: the elements of a finite set, listed by increasing key.

## Main statements

* `Kontsevich.Milnor.eq_sortBy`: uniqueness of the sorted list when the key is injective.
* `Kontsevich.Milnor.sortBy_congr`: the list depends only on the comparisons of the keys.
* `Kontsevich.Milnor.sortBy_insert`: the place of a new element.
* `Kontsevich.Milnor.filter_lt_eq_append`, `Kontsevich.Milnor.filter_gt_eq_append`: the block
  between two keys.
-/

namespace Kontsevich

namespace Milnor

variable {L K K' : Type*} [LinearOrder K] [LinearOrder K']

/-- The elements of the finite set `s`, listed by increasing key. -/
noncomputable def sortBy (key : L → K) (s : Finset L) : List L :=
  s.toList.mergeSort fun a b => decide (key a ≤ key b)

/-- The sorted list of a finite set is a permutation of its list of elements. -/
theorem sortBy_perm (key : L → K) (s : Finset L) : (sortBy key s).Perm s.toList :=
  List.mergeSort_perm _ _

/-- The elements of the sorted list are the elements of the set. -/
@[simp]
theorem mem_sortBy {key : L → K} {s : Finset L} {a : L} : a ∈ sortBy key s ↔ a ∈ s := by
  rw [(sortBy_perm key s).mem_iff, Finset.mem_toList]

/-- No element is listed twice in the sorted list of a finite set. -/
theorem nodup_sortBy (key : L → K) (s : Finset L) : (sortBy key s).Nodup :=
  (sortBy_perm key s).nodup_iff.mpr s.nodup_toList

/-- The key does not decrease along the sorted list. -/
theorem pairwise_sortBy (key : L → K) (s : Finset L) :
    (sortBy key s).Pairwise fun a b => key a ≤ key b := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (key a) (key b)) s.toList
  exact h.imp (by simp)

/-- The key increases along the sorted list when it is injective on the set. -/
theorem pairwise_lt_sortBy {key : L → K} {s : Finset L} (hinj : Set.InjOn key s) :
    (sortBy key s).Pairwise fun a b => key a < key b := by
  have h1 := pairwise_sortBy key s
  have h2 := nodup_sortBy key s
  rw [List.Nodup] at h2
  refine (h1.and h2).imp_of_mem ?_
  intro a b ha hb hab
  exact lt_of_le_of_ne hab.1 fun e => hab.2 (hinj (mem_sortBy.mp ha) (mem_sortBy.mp hb) e)

/-- The sorted list is the only duplicate-free list of the elements of the set along which the
key does not decrease, when the key is injective on the set. -/
theorem eq_sortBy {key : L → K} {s : Finset L} (hinj : Set.InjOn key s) {l : List L}
    (hl : l.Nodup) (hmem : ∀ a, a ∈ l ↔ a ∈ s) (hp : l.Pairwise fun a b => key a ≤ key b) :
    l = sortBy key s := by
  refine List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b) ?_ hp (pairwise_sortBy key s) ?_
  · intro a b ha hb hab hba
    exact hinj ((hmem a).mp ha) (mem_sortBy.mp hb) (le_antisymm hab hba)
  · exact (List.perm_ext_iff_of_nodup hl (nodup_sortBy key s)).mpr fun a => by
      rw [hmem, mem_sortBy]

/-- The sorted list depends only on the comparisons of the keys of the elements of the set. -/
theorem sortBy_congr {key : L → K} {key' : L → K'} {s : Finset L} (hinj : Set.InjOn key' s)
    (h : ∀ a ∈ s, ∀ b ∈ s, key a ≤ key b → key' a ≤ key' b) :
    sortBy key s = sortBy key' s :=
  eq_sortBy hinj (nodup_sortBy key s) (fun _ => mem_sortBy)
    ((pairwise_sortBy key s).imp_of_mem fun ha hb hab =>
      h _ (mem_sortBy.mp ha) _ (mem_sortBy.mp hb) hab)

/-- A list along which the key does not decrease is cut in two by a condition that passes to
the elements with smaller keys. -/
theorem filter_append_filter_not {key : L → K} {l : List L}
    (hl : l.Pairwise fun a b => key a ≤ key b) (p : L → Prop) [DecidablePred p]
    (hp : ∀ a ∈ l, ∀ b ∈ l, key a ≤ key b → p b → p a) :
    l.filter (fun x => decide (p x)) ++ l.filter (fun x => decide (¬ p x)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have ih' := ih hl.2 fun x hx y hy => hp x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)
    by_cases ha : p a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        List.cons_append, ih']
    · have hnone : ∀ x ∈ l, ¬ p x := fun x hx hpx =>
        ha (hp a List.mem_cons_self x (List.mem_cons_of_mem _ hx) (hl.1 x hx) hpx)
      have h1 : l.filter (fun x => decide (p x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simpa using hnone x hx
      have h2 : l.filter (fun x => decide (¬ p x)) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simpa using hnone x hx
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        h1, h2, List.nil_append]

/-- The sorted list of a set with a new element: the new element stands between the elements
with smaller keys and those with larger keys. -/
theorem sortBy_insert [DecidableEq L] {key : L → K} {s : Finset L} {q : L} (hq : q ∉ s)
    (hinj : Set.InjOn key (insert q s : Finset L)) :
    sortBy key (insert q s) = (sortBy key s).filter (fun x => decide (key x < key q)) ++
      q :: (sortBy key s).filter (fun x => decide (key q < key x)) := by
  have hne : ∀ x ∈ s, key x ≠ key q := fun x hx e =>
    hq (hinj (Finset.mem_insert_self q s) (Finset.mem_insert_of_mem hx) e.symm ▸ hx)
  refine (eq_sortBy hinj ?_ ?_ ?_).symm
  · rw [List.nodup_append]
    refine ⟨(nodup_sortBy key s).filter _, ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => hq (mem_sortBy.mp (List.mem_filter.mp h).1), (nodup_sortBy key s).filter _⟩
    · intro a ha b hb
      rw [List.mem_filter, decide_eq_true_eq] at ha
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun e => hq (e ▸ mem_sortBy.mp ha.1)
      · rw [List.mem_filter, decide_eq_true_eq] at hb
        exact fun e => absurd (e ▸ ha.2) (not_lt.mpr hb.2.le)
  · intro a
    simp only [List.mem_append, List.mem_filter, List.mem_cons, mem_sortBy, decide_eq_true_eq,
      Finset.mem_insert]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inr h.1
      · exact Or.inl rfl
      · exact Or.inr h.1
    · rintro (rfl | h)
      · exact Or.inr (Or.inl rfl)
      · rcases lt_or_gt_of_ne (hne a h) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h, h'⟩)
  · rw [List.pairwise_append]
    refine ⟨(pairwise_sortBy key s).filter _, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun a ha => ?_, (pairwise_sortBy key s).filter _⟩
      rw [List.mem_filter, decide_eq_true_eq] at ha
      exact ha.2.le
    · intro a ha b hb
      rw [List.mem_filter, decide_eq_true_eq] at ha
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha.2.le
      · rw [List.mem_filter, decide_eq_true_eq] at hb
        exact (ha.2.trans hb.2).le

/-- In a list along which the key does not decrease, the elements with keys above `c₁` are those
with keys between `c₁` and `c₂`, followed by those with keys above `c₂`. -/
theorem filter_gt_eq_append {key : L → K} {l : List L}
    (hl : l.Pairwise fun a b => key a ≤ key b) {c₁ c₂ : K} (hc : c₁ < c₂)
    (h₂ : ∀ x ∈ l, key x ≠ c₂) :
    l.filter (fun x => decide (c₁ < key x)) =
      l.filter (fun x => decide (c₁ < key x ∧ key x < c₂)) ++
        l.filter (fun x => decide (c₂ < key x)) := by
  have h := filter_append_filter_not (l := l.filter fun x => decide (c₁ < key x))
    (hl.filter _) (fun x => key x < c₂)
    (fun a _ b _ hab hb => lt_of_le_of_lt hab hb)
  rw [List.filter_filter, List.filter_filter] at h
  rw [← h]
  congr 1
  · refine List.filter_congr fun x _ => ?_
    by_cases h1 : c₁ < key x <;> by_cases h3 : key x < c₂ <;> simp [h1, h3]
  · refine List.filter_congr fun x hx => ?_
    have hx2 := h₂ x hx
    by_cases h1 : c₁ < key x <;> by_cases h3 : key x < c₂
    · simp [h1, h3, not_lt.mpr h3.le]
    · simp [h1, h3, lt_of_le_of_ne (not_lt.mp h3) (Ne.symm hx2)]
    · simp [h1, h3, not_lt.mpr h3.le]
    · have : ¬ c₂ < key x := fun h => h1 (hc.trans h)
      simp [h1, h3, this]

/-- In a list along which the key does not decrease, the elements with keys below `c₂` are those
with keys below `c₁`, followed by those with keys between `c₁` and `c₂`. -/
theorem filter_lt_eq_append {key : L → K} {l : List L}
    (hl : l.Pairwise fun a b => key a ≤ key b) {c₁ c₂ : K} (hc : c₁ < c₂)
    (h₁ : ∀ x ∈ l, key x ≠ c₁) :
    l.filter (fun x => decide (key x < c₂)) =
      l.filter (fun x => decide (key x < c₁)) ++
        l.filter (fun x => decide (c₁ < key x ∧ key x < c₂)) := by
  have h := filter_append_filter_not (l := l.filter fun x => decide (key x < c₂))
    (hl.filter _) (fun x => key x < c₁)
    (fun a _ b _ hab hb => lt_of_le_of_lt hab hb)
  rw [List.filter_filter, List.filter_filter] at h
  rw [← h]
  congr 1
  · refine List.filter_congr fun x _ => ?_
    by_cases h1 : key x < c₁ <;> by_cases h3 : key x < c₂
    · simp [h1, h3]
    · exact absurd (h1.trans hc) h3
    · simp [h1, h3]
    · simp [h1, h3]
  · refine List.filter_congr fun x hx => ?_
    have hx1 := h₁ x hx
    by_cases h1 : key x < c₁ <;> by_cases h3 : key x < c₂
    · simp [h1, h3, not_lt.mpr h1.le]
    · simp [h1, h3]
    · simp [h1, h3, lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hx1)]
    · simp [h1, h3]

end Milnor

end Kontsevich
