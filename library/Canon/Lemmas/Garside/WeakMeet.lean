import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Order.MinMax
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra

/-!
# Meets in the weak order by merge sort

Let `x` and `y` be two families of keys indexed by positions. Call a pair of positions `i < j`
*admissible* when `x i ≤ x j` and `y j ≤ y i`. Among the arrangements of the positions all of
whose inversions are admissible there is one whose set of inversions is the largest. This file
computes it by a merge sort, due to Thurston, which merges two adjacent blocks with the help of
the running maxima and minima of the keys. For the keys `x = α` and `y = β⁻¹` of two
permutations this is the computation of the left-weighted form of a product of two permutation
braids, that is, of a meet in the weak order of the symmetric group.

## Main definitions

* `Garside.WeakMeet.merge`, `Garside.WeakMeet.pass`, `Garside.WeakMeet.sort`: the merge of two
  adjacent blocks, one pass over all pairs of adjacent blocks of a given width, and the sort.
  They act on lists of any type with two key functions, so that the sort of the list of the
  pairs of keys themselves is the list of the pairs of keys in the new arrangement.
* `Garside.WeakMeet.Step`, `Garside.WeakMeet.Reach`, `Garside.WeakMeet.Before`: a pair of
  positions that is not admissible, chains of such pairs, and the order of the arrangement.

## Main results

* `Garside.WeakMeet.sort_perm`, `Garside.WeakMeet.sort_map`: the sort rearranges the list and
  commutes with maps through which the keys factor.
* `Garside.WeakMeet.Before.trans`: the order of the arrangement is transitive.
* `Garside.WeakMeet.merge_pairwise`: the merge of two ordered adjacent blocks is ordered.
* `Garside.WeakMeet.sort_pairwise`: the sort of a segment is ordered.
* `Garside.WeakMeet.exists_perm_sort`: for injective keys indexed by `Fin n`, the sort is the
  arrangement with the largest set of admissible inversions.
-/

namespace Garside.WeakMeet

variable {γ α β : Type*} [LinearOrder α] [LinearOrder β] (kx : γ → α) (ky : γ → β)

/-- The greatest first key of the entries of `a :: l`. -/
def supKey : γ → List γ → α
  | a, [] => kx a
  | a, b :: l => max (kx a) (supKey b l)

/-- The least second key of the entries of `a :: l`. -/
def infKey : γ → List γ → β
  | a, [] => ky a
  | a, b :: l => min (ky a) (infKey b l)

/-- The merge of a low block `l` and a high block `r`, given the least first key `px` and the
greatest second key `py` among the entries of the high block that were already taken, its
present head included. The head `b` of the high block goes before the head `a` of the low block
exactly when no first key of what is left of the low block exceeds `px` and no second key of it
is less than `py`. -/
def mergeAux : List γ → List γ → α → β → List γ
  | [], r, _, _ => r
  | a :: l, [], _, _ => a :: l
  | a :: l, b :: r, px, py =>
    if supKey kx a l ≤ px ∧ py ≤ infKey ky a l then
      b :: mergeAux (a :: l) r (r.head?.elim px fun c => min px (kx c))
        (r.head?.elim py fun c => max py (ky c))
    else a :: mergeAux l (b :: r) px py
termination_by l r => l.length + r.length

/-- The merge of a low block `l` and a high block `r`. -/
def merge (l r : List γ) : List γ :=
  match r with
  | [] => l
  | b :: _ => mergeAux kx ky l r (kx b) (ky b)

/-- One pass of the sort: the list is cut into blocks of width `w`, and the first block is
merged with the second, the third with the fourth, and so on. -/
def pass (w : ℕ) (l : List γ) : List γ :=
  if w = 0 ∨ l.length ≤ w then l
  else merge kx ky (l.take w) ((l.drop w).take w) ++ pass w (l.drop (2 * w))
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- The passes of widths `w`, `2 * w`, `4 * w`, … below `n`, one after the other. -/
def sortFrom (n w : ℕ) (l : List γ) : List γ :=
  if 0 < w ∧ w < n then sortFrom n (2 * w) (pass kx ky w l) else l
termination_by n - w
decreasing_by omega

/-- The sort: passes of widths `1`, `2`, `4`, … below the length of the list. -/
def sort (l : List γ) : List γ :=
  sortFrom kx ky l.length 1 l

/-! ### Unfolding lemmas -/

variable {kx ky}

/-- The merge with an empty low block is the high block. -/
@[simp] lemma mergeAux_nil_left (r : List γ) (px : α) (py : β) :
    mergeAux kx ky [] r px py = r := by
  rw [mergeAux]

/-- The merge with an empty high block is the low block. -/
@[simp] lemma mergeAux_nil_right (a : γ) (l : List γ) (px : α) (py : β) :
    mergeAux kx ky (a :: l) [] px py = a :: l := by
  rw [mergeAux]

/-- The step of the merge on two blocks that are not empty. -/
lemma mergeAux_cons_cons (a : γ) (l : List γ) (b : γ) (r : List γ) (px : α) (py : β) :
    mergeAux kx ky (a :: l) (b :: r) px py =
      if supKey kx a l ≤ px ∧ py ≤ infKey ky a l then
        b :: mergeAux kx ky (a :: l) r (r.head?.elim px fun c => min px (kx c))
          (r.head?.elim py fun c => max py (ky c))
      else a :: mergeAux kx ky l (b :: r) px py := by
  rw [mergeAux]

/-- The merge with an empty high block is the low block. -/
@[simp] lemma merge_nil_right (l : List γ) : merge kx ky l [] = l := rfl

/-- The merge starts with the keys of the first entry of the high block. -/
lemma merge_cons_right (l : List γ) (b : γ) (r : List γ) :
    merge kx ky l (b :: r) = mergeAux kx ky l (b :: r) (kx b) (ky b) := rfl

/-- A pass does nothing to a list that is not longer than the width. -/
lemma pass_of_le {w : ℕ} {l : List γ} (h : w = 0 ∨ l.length ≤ w) : pass kx ky w l = l := by
  rw [pass, if_pos h]

/-- A pass merges the first two blocks and goes on with the rest of the list. -/
lemma pass_of_lt {w : ℕ} {l : List γ} (hw : 0 < w) (h : w < l.length) :
    pass kx ky w l =
      merge kx ky (l.take w) ((l.drop w).take w) ++ pass kx ky w (l.drop (2 * w)) := by
  rw [pass, if_neg (by omega)]

/-- Below the bound, the sort makes a pass and doubles the width. -/
lemma sortFrom_of_lt {n w : ℕ} (l : List γ) (hw : 0 < w) (h : w < n) :
    sortFrom kx ky n w l = sortFrom kx ky n (2 * w) (pass kx ky w l) := by
  rw [sortFrom, if_pos ⟨hw, h⟩]

/-- At the bound, the sort stops. -/
lemma sortFrom_of_le {n w : ℕ} (l : List γ) (h : ¬ (0 < w ∧ w < n)) :
    sortFrom kx ky n w l = l := by
  rw [sortFrom, if_neg h]

/-! ### Rearrangement and naturality -/

/-- The merge is a rearrangement of the two blocks. -/
lemma mergeAux_perm : ∀ (n : ℕ) (l r : List γ) (px : α) (py : β), l.length + r.length = n →
    (mergeAux kx ky l r px py).Perm (l ++ r) := by
  intro n
  induction n with
  | zero =>
    intro l r px py hn
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl
    simp
  | succ n ih =>
    intro l r px py hn
    cases l with
    | nil => simp
    | cons a l =>
      cases r with
      | nil => simp
      | cons b r =>
        rw [mergeAux_cons_cons]
        split_ifs
        · exact (List.Perm.cons b (ih (a :: l) r _ _
            (by simp only [List.length_cons] at hn ⊢; omega))).trans List.perm_middle.symm
        · exact List.Perm.cons a (ih l (b :: r) _ _
            (by simp only [List.length_cons] at hn ⊢; omega))

/-- The merge is a rearrangement of the two blocks. -/
lemma merge_perm (l r : List γ) : (merge kx ky l r).Perm (l ++ r) := by
  cases r with
  | nil => simp
  | cons b r => exact mergeAux_perm _ _ _ _ _ rfl

/-- The length of a merge is the sum of the lengths of the two blocks. -/
@[simp] lemma length_merge (l r : List γ) :
    (merge kx ky l r).length = l.length + r.length := by
  rw [(merge_perm l r).length_eq, List.length_append]

/-- A pass is a rearrangement of the list. -/
lemma pass_perm (w : ℕ) : ∀ (n : ℕ) (l : List γ), l.length ≤ n → (pass kx ky w l).Perm l := by
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [pass_of_le (Or.inr (by omega))]
  | succ n ih =>
    intro l hl
    by_cases h : w = 0 ∨ l.length ≤ w
    · rw [pass_of_le h]
    · rw [not_or, not_le] at h
      rw [pass_of_lt (Nat.pos_of_ne_zero h.1) h.2]
      have h₁ := merge_perm (kx := kx) (ky := ky) (l.take w) ((l.drop w).take w)
      have h₂ := ih (l.drop (2 * w)) (by rw [List.length_drop]; omega)
      have h₃ : l = (l.take w ++ (l.drop w).take w) ++ l.drop (2 * w) := by
        rw [List.append_assoc, Nat.two_mul, ← List.drop_drop, List.take_append_drop,
          List.take_append_drop]
      exact (List.Perm.append h₁ h₂).trans (by rw [← h₃])

/-- A pass keeps the length of the list. -/
@[simp] lemma length_pass (w : ℕ) (l : List γ) : (pass kx ky w l).length = l.length :=
  (pass_perm w _ l le_rfl).length_eq

/-- The sort is a rearrangement of the list. -/
lemma sortFrom_perm (n : ℕ) : ∀ (d w : ℕ) (l : List γ), n - w ≤ d →
    (sortFrom kx ky n w l).Perm l := by
  intro d
  induction d with
  | zero =>
    intro w l hd
    rw [sortFrom_of_le l (by omega)]
  | succ d ih =>
    intro w l hd
    by_cases h : 0 < w ∧ w < n
    · rw [sortFrom_of_lt l h.1 h.2]
      exact (ih (2 * w) _ (by omega)).trans (pass_perm w _ l le_rfl)
    · rw [sortFrom_of_le l h]

/-- The sort is a rearrangement of the list. -/
lemma sort_perm (l : List γ) : (sort kx ky l).Perm l :=
  sortFrom_perm _ _ _ _ le_rfl

/-- The sort keeps the length of the list. -/
@[simp] lemma length_sort (l : List γ) : (sort kx ky l).length = l.length :=
  (sort_perm l).length_eq

section Map

variable {δ : Type*} (f : δ → γ)

/-- The greatest first key commutes with a map through which the keys factor. -/
lemma supKey_map (a : δ) (l : List δ) :
    supKey kx (f a) (l.map f) = supKey (fun c => kx (f c)) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, supKey, ih]

/-- The least second key commutes with a map through which the keys factor. -/
lemma infKey_map (a : δ) (l : List δ) :
    infKey ky (f a) (l.map f) = infKey (fun c => ky (f c)) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, infKey, ih]

/-- The merge commutes with a map through which the keys factor. -/
lemma mergeAux_map : ∀ (n : ℕ) (l r : List δ) (px : α) (py : β), l.length + r.length = n →
    mergeAux kx ky (l.map f) (r.map f) px py =
      (mergeAux (fun c => kx (f c)) (fun c => ky (f c)) l r px py).map f := by
  intro n
  induction n with
  | zero =>
    intro l r px py hn
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl
    simp
  | succ n ih =>
    intro l r px py hn
    cases l with
    | nil => simp
    | cons a l =>
      cases r with
      | nil => simp
      | cons b r =>
        rw [List.map_cons, List.map_cons, mergeAux_cons_cons, mergeAux_cons_cons, supKey_map,
          infKey_map]
        split_ifs
        · rw [List.map_cons, ← List.map_cons, ih (a :: l) r _ _
            (by simp only [List.length_cons] at hn ⊢; omega)]
          cases r <;> rfl
        · rw [List.map_cons, ← List.map_cons (f := f) (a := b), ih l (b :: r) _ _
            (by simp only [List.length_cons] at hn ⊢; omega)]

/-- The merge commutes with a map through which the keys factor. -/
lemma merge_map (l r : List δ) :
    merge kx ky (l.map f) (r.map f) =
      (merge (fun c => kx (f c)) (fun c => ky (f c)) l r).map f := by
  cases r with
  | nil => rfl
  | cons b r =>
    rw [List.map_cons, merge_cons_right, merge_cons_right, ← List.map_cons,
      mergeAux_map f _ _ _ _ _ rfl]

/-- A pass commutes with a map through which the keys factor. -/
lemma pass_map (w : ℕ) : ∀ (n : ℕ) (l : List δ), l.length ≤ n →
    pass kx ky w (l.map f) = (pass (fun c => kx (f c)) (fun c => ky (f c)) w l).map f := by
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [pass_of_le (Or.inr (by rw [List.length_map]; omega)), pass_of_le (Or.inr (by omega))]
  | succ n ih =>
    intro l hl
    by_cases h : w = 0 ∨ l.length ≤ w
    · rw [pass_of_le (by rwa [List.length_map]), pass_of_le h]
    · rw [not_or, not_le] at h
      rw [pass_of_lt (Nat.pos_of_ne_zero h.1) (by rw [List.length_map]; exact h.2),
        pass_of_lt (Nat.pos_of_ne_zero h.1) h.2, List.map_append, ← List.map_take,
        ← List.map_drop, ← List.map_take, ← List.map_drop, merge_map,
        ih (l.drop (2 * w)) (by rw [List.length_drop]; omega)]

/-- The sort commutes with a map through which the keys factor. -/
lemma sortFrom_map (n : ℕ) : ∀ (d w : ℕ) (l : List δ), n - w ≤ d →
    sortFrom kx ky n w (l.map f) =
      (sortFrom (fun c => kx (f c)) (fun c => ky (f c)) n w l).map f := by
  intro d
  induction d with
  | zero =>
    intro w l hd
    rw [sortFrom_of_le _ (by omega), sortFrom_of_le _ (by omega)]
  | succ d ih =>
    intro w l hd
    by_cases h : 0 < w ∧ w < n
    · rw [sortFrom_of_lt _ h.1 h.2, sortFrom_of_lt _ h.1 h.2, pass_map f w _ l le_rfl,
        ih (2 * w) _ (by omega)]
    · rw [sortFrom_of_le _ h, sortFrom_of_le _ h]

/-- The sort commutes with a map through which the keys factor. -/
lemma sort_map (l : List δ) :
    sort kx ky (l.map f) = (sort (fun c => kx (f c)) (fun c => ky (f c)) l).map f := by
  rw [sort, sort, List.length_map, sortFrom_map f _ _ _ _ le_rfl]

end Map

/-! ### The order of the arrangement -/

section Order

variable [LinearOrder γ] (kx ky)

/-- A step: a pair of positions `i < j` that is not admissible, so that `j` may not be moved
before `i`. -/
def Step (i j : γ) : Prop :=
  i < j ∧ (kx j < kx i ∨ ky i < ky j)

/-- The position `j` can be reached from `i` by an increasing chain of steps. -/
def Reach : γ → γ → Prop :=
  Relation.ReflTransGen (Step kx ky)

/-- The order of the arrangement with the largest set of admissible inversions: `i` stands
before `j` when `i < j` and `j` can be reached from `i`, or `j < i` and `i` cannot be reached
from `j`. -/
def Before (i j : γ) : Prop :=
  (i < j ∧ Reach kx ky i j) ∨ (j < i ∧ ¬ Reach kx ky j i)

variable {kx ky}

/-- A chain of steps goes up. -/
lemma Reach.le {i j : γ} (h : Reach kx ky i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1.le

/-- Every position is reached from itself. -/
lemma Reach.refl (i : γ) : Reach kx ky i i := Relation.ReflTransGen.refl

/-- Chains of steps compose. -/
lemma Reach.trans {i j k : γ} (h₁ : Reach kx ky i j) (h₂ : Reach kx ky j k) : Reach kx ky i k :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A step is a chain. -/
lemma Step.reach {i j : γ} (h : Step kx ky i j) : Reach kx ky i j :=
  Relation.ReflTransGen.single h

/-- Two consecutive pairs that are not steps compose to a pair that is not a step. -/
lemma not_step_trans {i k j : γ} (hik : i < k) (hkj : k < j) (h₁ : ¬ Step kx ky i k)
    (h₂ : ¬ Step kx ky k j) : ¬ Step kx ky i j := by
  simp only [Step, not_and, not_or, not_lt] at h₁ h₂ ⊢
  intro _
  exact ⟨(h₁ hik).1.trans (h₂ hkj).1, (h₂ hkj).2.trans (h₁ hik).2⟩

/-- A chain from `i` to `j` that passes over `k` gives a chain from `i` to `k` or a chain from
`k` to `j`. -/
lemma Reach.split {i j k : γ} (h : Reach kx ky i j) (hik : i ≤ k) (hkj : k ≤ j) :
    Reach kx ky i k ∨ Reach kx ky k j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr (by rw [le_antisymm hkj hik]; exact Reach.refl _)
  | @head i c hs hcj ih =>
    rcases le_or_gt c k with hck | hkc
    · rcases ih hck with h | h
      · exact Or.inl (hs.reach.trans h)
      · exact Or.inr h
    · rcases hik.eq_or_lt with rfl | hik'
      · exact Or.inl (Reach.refl _)
      · by_cases h₁ : Step kx ky i k
        · exact Or.inl h₁.reach
        · by_cases h₂ : Step kx ky k c
          · exact Or.inr (h₂.reach.trans hcj)
          · exact absurd hs (not_step_trans hik' hkc h₁ h₂)

/-- A position does not stand before itself. -/
lemma Before.ne {i j : γ} (h : Before kx ky i j) : i ≠ j := by
  rcases h with h | h
  · exact h.1.ne
  · exact h.1.ne'

/-- The order of the arrangement is asymmetric. -/
lemma Before.asymm {i j : γ} (h : Before kx ky i j) : ¬ Before kx ky j i := by
  rintro (h' | h')
  · rcases h with h | h
    · exact lt_asymm h.1 h'.1
    · exact h.2 h'.2
  · rcases h with h | h
    · exact h'.2 h.2
    · exact lt_asymm h.1 h'.1

/-- The order of the arrangement is transitive. -/
lemma Before.trans {i j k : γ} (h₁ : Before kx ky i j) (h₂ : Before kx ky j k) :
    Before kx ky i k := by
  have hik : i ≠ k := by
    rintro rfl
    exact h₁.asymm h₂
  rcases h₁ with ⟨hij, r₁⟩ | ⟨hji, r₁⟩ <;> rcases h₂ with ⟨hjk, r₂⟩ | ⟨hkj, r₂⟩
  · exact Or.inl ⟨hij.trans hjk, r₁.trans r₂⟩
  · rcases lt_or_gt_of_ne hik with h | h
    · refine Or.inl ⟨h, ?_⟩
      rcases r₁.split h.le hkj.le with h' | h'
      · exact h'
      · exact absurd h' r₂
    · exact Or.inr ⟨h, fun h' => r₂ (h'.trans r₁)⟩
  · rcases lt_or_gt_of_ne hik with h | h
    · refine Or.inl ⟨h, ?_⟩
      rcases r₂.split hji.le h.le with h' | h'
      · exact absurd h' r₁
      · exact h'
    · exact Or.inr ⟨h, fun h' => r₁ (r₂.trans h')⟩
  · refine Or.inr ⟨hkj.trans hji, fun h' => ?_⟩
    rcases h'.split hkj.le hji.le with h'' | h''
    · exact r₂ h''
    · exact r₁ h''

/-! ### The merge of two adjacent blocks -/

omit [LinearOrder γ] in
/-- The greatest first key of `a :: l` bounds the first keys of its entries. -/
lemma le_supKey {a : γ} {l : List γ} {k : γ} (hk : k ∈ a :: l) : kx k ≤ supKey kx a l := by
  induction l generalizing a with
  | nil =>
    rw [List.mem_singleton] at hk
    rw [hk]; exact le_rfl
  | cons b l ih =>
    rw [supKey]
    rcases List.mem_cons.1 hk with rfl | hk'
    · exact le_max_left _ _
    · exact (ih hk').trans (le_max_right _ _)

omit [LinearOrder γ] in
/-- The greatest first key of `a :: l` is the first key of an entry. -/
lemma exists_supKey_eq (a : γ) (l : List γ) : ∃ k ∈ a :: l, supKey kx a l = kx k := by
  induction l generalizing a with
  | nil => exact ⟨a, List.mem_singleton_self a, rfl⟩
  | cons b l ih =>
    rw [supKey]
    rcases max_cases (kx a) (supKey kx b l) with h | h
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨k, hk, e⟩ := ih b
      exact ⟨k, List.mem_cons_of_mem _ hk, h.1.trans e⟩

omit [LinearOrder γ] in
/-- The least second key of `a :: l` bounds the second keys of its entries. -/
lemma infKey_le {a : γ} {l : List γ} {k : γ} (hk : k ∈ a :: l) : infKey ky a l ≤ ky k := by
  induction l generalizing a with
  | nil =>
    rw [List.mem_singleton] at hk
    rw [hk]; exact le_rfl
  | cons b l ih =>
    rw [infKey]
    rcases List.mem_cons.1 hk with rfl | hk'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hk')

omit [LinearOrder γ] in
/-- The least second key of `a :: l` is the second key of an entry. -/
lemma exists_infKey_eq (a : γ) (l : List γ) : ∃ k ∈ a :: l, infKey ky a l = ky k := by
  induction l generalizing a with
  | nil => exact ⟨a, List.mem_singleton_self a, rfl⟩
  | cons b l ih =>
    rw [infKey]
    rcases min_cases (ky a) (infKey ky b l) with h | h
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨k, hk, e⟩ := ih b
      exact ⟨k, List.mem_cons_of_mem _ hk, h.1.trans e⟩

/-- A chain from a low block to a high block crosses from the one to the other by a step. -/
lemma Reach.exists_cross {S T : Set γ} (hST : ∀ u ∈ S, ∀ v ∈ T, u < v)
    (hconv : ∀ u ∈ S, ∀ v ∈ T, ∀ k, u ≤ k → k ≤ v → k ∈ S ∨ k ∈ T)
    {a b : γ} (hb : b ∈ T) (h : Reach kx ky a b) (ha : a ∈ S) :
    ∃ k ∈ S, ∃ k' ∈ T, Reach kx ky a k ∧ Step kx ky k k' ∧ Reach kx ky k' b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (hST _ ha _ hb) (lt_irrefl _)
  | @head a c hs hcb ih =>
    rcases hconv a ha b hb c hs.1.le (Reach.le hcb) with hc | hc
    · obtain ⟨k, hk, k', hk', h₁, h₂, h₃⟩ := ih hc
      exact ⟨k, hk, k', hk', hs.reach.trans h₁, h₂, h₃⟩
    · exact ⟨a, ha, c, hc, Reach.refl _, hs, hcb⟩

/-- The test of the merge decides the order of the heads of the two blocks. -/
lemma test_iff {Lp l P r : List γ} {a b : γ} {px : α} {py : β}
    (hL : (Lp ++ a :: l).Pairwise (Before kx ky)) (hR : (P ++ b :: r).Pairwise (Before kx ky))
    (hlt : ∀ u ∈ Lp ++ a :: l, ∀ v ∈ P ++ b :: r, u < v)
    (hconv : ∀ u ∈ Lp ++ a :: l, ∀ v ∈ P ++ b :: r, ∀ k, u ≤ k → k ≤ v →
      k ∈ Lp ++ a :: l ∨ k ∈ P ++ b :: r)
    (hpx : ∀ v ∈ P ++ [b], px ≤ kx v) (hpx' : ∃ v ∈ P ++ [b], px = kx v)
    (hpy : ∀ v ∈ P ++ [b], ky v ≤ py) (hpy' : ∃ v ∈ P ++ [b], py = ky v) :
    (supKey kx a l ≤ px ∧ py ≤ infKey ky a l) ↔ ¬ Reach kx ky a b := by
  have haL : a ∈ Lp ++ a :: l := by simp
  have hbR : b ∈ P ++ b :: r := by simp
  have hsubL : ∀ k ∈ a :: l, k ∈ Lp ++ a :: l := fun k hk => List.mem_append_right _ hk
  have hsubR : ∀ v ∈ P ++ [b], v ∈ P ++ b :: r := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · rw [List.mem_singleton] at h
      rw [h]; exact hbR
  have hL' := List.pairwise_append.1 hL
  have hR' := List.pairwise_append.1 hR
  have hLa := List.pairwise_cons.1 hL'.2.1
  have hRb := List.pairwise_cons.1 hR'.2.1
  -- an element of the low block reached from `a` stands at or after `a`
  have H1 : ∀ k ∈ Lp ++ a :: l, Reach kx ky a k → k ∈ a :: l := by
    intro k hk hr
    rcases List.mem_append.1 hk with h | h
    · rcases hL'.2.2 k h a List.mem_cons_self with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact absurd (Reach.le hr) (not_le.2 h₁)
      · exact absurd hr h₂
    · exact h
  -- an element of the high block from which `b` is reached stands at or before `b`
  have H2 : ∀ v ∈ P ++ b :: r, Reach kx ky v b → v ∈ P ++ [b] := by
    intro v hv hr
    rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · rcases hRb.1 v h with ⟨h₁, -⟩ | ⟨-, h₂⟩
        · exact absurd (Reach.le hr) (not_le.2 h₁)
        · exact absurd hr h₂
  have H3 : ∀ k ∈ a :: l, ∀ v, Step kx ky k v → a < v →
      ∃ k₂ ∈ a :: l, Reach kx ky a k₂ ∧ Step kx ky k₂ v := by
    intro k hk v hs hav
    rcases List.mem_cons.1 hk with rfl | hk'
    · exact ⟨k, List.mem_cons_self, Reach.refl _, hs⟩
    · rcases hLa.1 k hk' with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨k, hk, h₂, hs⟩
      · have hns : ¬ Step kx ky k a := fun h => h₂ h.reach
        simp only [Step, not_and, not_or, not_lt] at hns
        refine ⟨a, List.mem_cons_self, Reach.refl _, hav, ?_⟩
        rcases hs.2 with h | h
        · exact Or.inl (h.trans_le (hns h₁).1)
        · exact Or.inr ((hns h₁).2.trans_lt h)
  have H4 : ∀ v ∈ P ++ [b], ∀ u, Step kx ky u v → u < b →
      ∃ v₂, Step kx ky u v₂ ∧ Reach kx ky v₂ b := by
    intro v hv u hs hub
    rcases List.mem_append.1 hv with hv' | hv'
    · rcases hR'.2.2 v hv' b List.mem_cons_self with ⟨-, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨v, hs, h₂⟩
      · have hns : ¬ Step kx ky b v := fun h => h₂ h.reach
        simp only [Step, not_and, not_or, not_lt] at hns
        refine ⟨b, ⟨hub, ?_⟩, Reach.refl _⟩
        rcases hs.2 with h | h
        · exact Or.inl ((hns h₁).1.trans_lt h)
        · exact Or.inr (h.trans_le (hns h₁).2)
    · rw [List.mem_singleton] at hv'
      subst hv'
      exact ⟨v, hs, Reach.refl _⟩
  constructor
  · rintro ⟨h₁, h₂⟩ hr
    obtain ⟨k, hk, k', hk', r₁, hs, r₂⟩ := Reach.exists_cross (S := {u | u ∈ Lp ++ a :: l})
      (T := {v | v ∈ P ++ b :: r}) hlt hconv hbR hr haL
    have hk₁ := H1 k hk r₁
    have hk₂ := H2 k' hk' r₂
    rcases hs.2 with h | h
    · exact absurd (((hpx k' hk₂).trans_lt h).trans_le ((le_supKey hk₁).trans h₁)) (lt_irrefl _)
    · exact absurd ((((infKey_le hk₁).trans_lt h).trans_le (hpy k' hk₂)).trans_le h₂)
        (lt_irrefl _)
  · intro hr
    by_contra ht
    apply hr
    have key : ∀ k ∈ a :: l, ∀ v ∈ P ++ [b], (kx v < kx k ∨ ky k < ky v) → Reach kx ky a b := by
      intro k hk v hv h
      have hs : Step kx ky k v := ⟨hlt k (hsubL k hk) v (hsubR v hv), h⟩
      obtain ⟨k₂, hk₂, r₁, hs₂⟩ := H3 k hk v hs (hlt a haL v (hsubR v hv))
      obtain ⟨v₂, hs₃, r₂⟩ := H4 v hv k₂ hs₂ (hlt k₂ (hsubL k₂ hk₂) b hbR)
      exact r₁.trans (hs₃.reach.trans r₂)
    rw [not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · obtain ⟨k, hk, e₁⟩ := exists_supKey_eq (kx := kx) a l
      obtain ⟨v, hv, e₂⟩ := hpx'
      exact key k hk v hv (Or.inl (by rw [← e₁, ← e₂]; exact h))
    · obtain ⟨k, hk, e₁⟩ := exists_infKey_eq (ky := ky) a l
      obtain ⟨v, hv, e₂⟩ := hpy'
      exact key k hk v hv (Or.inr (by rw [← e₁, ← e₂]; exact h))

/-- The invariant of the merge: with `Lp` and `P` the parts of the two blocks already taken,
the merge of the remaining parts is ordered. -/
lemma mergeAux_pairwise : ∀ (n : ℕ) (Lp l P r : List γ) (px : α) (py : β),
    l.length + r.length = n →
    (Lp ++ l).Pairwise (Before kx ky) → (P ++ r).Pairwise (Before kx ky) →
    (∀ u ∈ Lp ++ l, ∀ v ∈ P ++ r, u < v) →
    (∀ u ∈ Lp ++ l, ∀ v ∈ P ++ r, ∀ k, u ≤ k → k ≤ v → k ∈ Lp ++ l ∨ k ∈ P ++ r) →
    (∀ b r', r = b :: r' → (∀ v ∈ P ++ [b], px ≤ kx v) ∧ (∃ v ∈ P ++ [b], px = kx v) ∧
      (∀ v ∈ P ++ [b], ky v ≤ py) ∧ (∃ v ∈ P ++ [b], py = ky v)) →
    (mergeAux kx ky l r px py).Pairwise (Before kx ky) := by
  intro n
  induction n with
  | zero =>
    intro Lp l P r px py hn hL hR _ _ _
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    have hr : r = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl hr
    simp
  | succ n ih =>
    intro Lp l P r px py hn hL hR hlt hconv hacc
    cases l with
    | nil =>
      rw [mergeAux_nil_left]
      exact (List.pairwise_append.1 hR).2.1
    | cons a l =>
      cases r with
      | nil =>
        rw [mergeAux_nil_right]
        exact (List.pairwise_append.1 hL).2.1
      | cons b r =>
        obtain ⟨hpx, hpx', hpy, hpy'⟩ := hacc b r rfl
        have htest := test_iff hL hR hlt hconv hpx hpx' hpy hpy'
        have haL : a ∈ Lp ++ a :: l := by simp
        have hbR : b ∈ P ++ b :: r := by simp
        have hab : a < b := hlt a haL b hbR
        have hLa := List.pairwise_cons.1 (List.pairwise_append.1 hL).2.1
        have hRb := List.pairwise_cons.1 (List.pairwise_append.1 hR).2.1
        rw [mergeAux_cons_cons]
        split_ifs with ht
        · -- the head of the high block goes first
          have hba : Before kx ky b a := Or.inr ⟨hab, htest.1 ht⟩
          have hR₂ : ((P ++ [b]) ++ r).Pairwise (Before kx ky) := by
            rw [List.append_assoc]; exact hR
          have hmem : ∀ v, v ∈ (P ++ [b]) ++ r ↔ v ∈ P ++ b :: r := by
            intro v; rw [List.append_assoc]; rfl
          have h₁ := ih Lp (a :: l) (P ++ [b]) r
            (r.head?.elim px fun c => min px (kx c)) (r.head?.elim py fun c => max py (ky c))
            (by simp only [List.length_cons] at hn ⊢; omega) hL hR₂
            (fun u hu v hv => hlt u hu v ((hmem v).1 hv))
            (fun u hu v hv k h₁ h₂ => (hconv u hu v ((hmem v).1 hv) k h₁ h₂).imp id (hmem k).2)
            (by
              rintro c r' rfl
              simp only [List.head?_cons, Option.elim_some]
              refine ⟨fun v hv => ?_, ?_, fun v hv => ?_, ?_⟩
              · rcases List.mem_append.1 hv with h | h
                · exact (min_le_left _ _).trans (hpx v h)
                · rw [List.mem_singleton] at h
                  rw [h]; exact min_le_right _ _
              · rcases min_cases px (kx c) with h | h
                · obtain ⟨v, hv, e⟩ := hpx'
                  exact ⟨v, List.mem_append_left _ hv, h.1.trans e⟩
                · exact ⟨c, by simp, h.1⟩
              · rcases List.mem_append.1 hv with h | h
                · exact (hpy v h).trans (le_max_left _ _)
                · rw [List.mem_singleton] at h
                  rw [h]; exact le_max_right _ _
              · rcases max_cases py (ky c) with h | h
                · obtain ⟨v, hv, e⟩ := hpy'
                  exact ⟨v, List.mem_append_left _ hv, h.1.trans e⟩
                · exact ⟨c, by simp, h.1⟩)
          refine List.pairwise_cons.2 ⟨fun c hc => ?_, h₁⟩
          rcases List.mem_append.1 ((mergeAux_perm _ _ _ _ _ rfl).subset hc) with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact hba
            · exact hba.trans (hLa.1 c h)
          · exact hRb.1 c h
        · -- the head of the low block goes first
          have hr : Reach kx ky a b := by
            by_contra h
            exact ht (htest.2 h)
          have hab' : Before kx ky a b := Or.inl ⟨hab, hr⟩
          have hL₂ : ((Lp ++ [a]) ++ l).Pairwise (Before kx ky) := by
            rw [List.append_assoc]; exact hL
          have hmem : ∀ v, v ∈ (Lp ++ [a]) ++ l ↔ v ∈ Lp ++ a :: l := by
            intro v; rw [List.append_assoc]; rfl
          have h₁ := ih (Lp ++ [a]) l P (b :: r) px py
            (by simp only [List.length_cons] at hn ⊢; omega) hL₂ hR
            (fun u hu v hv => hlt u ((hmem u).1 hu) v hv)
            (fun u hu v hv k h₁ h₂ => (hconv u ((hmem u).1 hu) v hv k h₁ h₂).imp (hmem k).2 id)
            (by
              rintro c r' h
              obtain ⟨rfl, rfl⟩ := List.cons.inj h
              exact ⟨hpx, hpx', hpy, hpy'⟩)
          refine List.pairwise_cons.2 ⟨fun c hc => ?_, h₁⟩
          rcases List.mem_append.1 ((mergeAux_perm _ _ _ _ _ rfl).subset hc) with h | h
          · exact hLa.1 c h
          · rcases List.mem_cons.1 h with rfl | h
            · exact hab'
            · exact hab'.trans (hRb.1 c h)

/-- **The merge of two ordered adjacent blocks is ordered.** -/
theorem merge_pairwise {L R : List γ} (hL : L.Pairwise (Before kx ky))
    (hR : R.Pairwise (Before kx ky)) (hlt : ∀ u ∈ L, ∀ v ∈ R, u < v)
    (hconv : ∀ u ∈ L, ∀ v ∈ R, ∀ k, u ≤ k → k ≤ v → k ∈ L ∨ k ∈ R) :
    (merge kx ky L R).Pairwise (Before kx ky) := by
  cases R with
  | nil => simpa using hL
  | cons b r =>
    rw [merge_cons_right]
    exact mergeAux_pairwise _ [] L [] (b :: r) (kx b) (ky b) rfl (by simpa using hL)
      (by simpa using hR) (by simpa using hlt) (by simpa using hconv)
      (by
        rintro c r' h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simp)

/-! ### Passes and the sort -/

/-- A list of positions is a segment: it is increasing, and it contains every position between
two of its entries. -/
def IsSegment (l : List γ) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ u ∈ l, ∀ v ∈ l, ∀ k, u ≤ k → k ≤ v → k ∈ l

/-- An initial part of a segment is a segment. -/
lemma IsSegment.of_append_left {l₁ l₂ : List γ} (h : IsSegment (l₁ ++ l₂)) : IsSegment l₁ := by
  obtain ⟨h₁, h₂, h₃⟩ := List.pairwise_append.1 h.1
  refine ⟨h₁, fun u hu v hv k huk hkv => ?_⟩
  rcases List.mem_append.1 (h.2 u (List.mem_append_left _ hu) v (List.mem_append_left _ hv) k
    huk hkv) with hk | hk
  · exact hk
  · exact absurd hkv (not_le.2 (h₃ v hv k hk))

/-- A final part of a segment is a segment. -/
lemma IsSegment.of_append_right {l₁ l₂ : List γ} (h : IsSegment (l₁ ++ l₂)) : IsSegment l₂ := by
  obtain ⟨h₁, h₂, h₃⟩ := List.pairwise_append.1 h.1
  refine ⟨h₂, fun u hu v hv k huk hkv => ?_⟩
  rcases List.mem_append.1 (h.2 u (List.mem_append_right _ hu) v (List.mem_append_right _ hv) k
    huk hkv) with hk | hk
  · exact absurd huk (not_le.2 (h₃ k hk u hu))
  · exact hk

variable (kx ky) in
/-- The list `l` consists of blocks of width `w`, the last one possibly shorter, each of which
is the ordered arrangement of the corresponding block of `l₀`. -/
inductive Blocks (w : ℕ) : List γ → List γ → Prop
  | last {l₀ l : List γ} : l₀.length ≤ w → l.Perm l₀ → l.Pairwise (Before kx ky) →
      Blocks w l₀ l
  | cons {b₀ b l₀ l : List γ} : b₀.length = w → b.Perm b₀ → b.Pairwise (Before kx ky) →
      Blocks w l₀ l → Blocks w (b₀ ++ l₀) (b ++ l)

/-- A list made of arrangements of the blocks of `l₀` is a rearrangement of `l₀`. -/
lemma Blocks.perm {w : ℕ} {l₀ l : List γ} (h : Blocks kx ky w l₀ l) : l.Perm l₀ := by
  induction h with
  | last _ hp _ => exact hp
  | cons _ hp _ _ ih => exact List.Perm.append hp ih

/-- If the width is at least the length, there is one block, and the list is ordered. -/
lemma Blocks.pairwise {w : ℕ} {l₀ l : List γ} (h : Blocks kx ky w l₀ l) (hw : l₀.length ≤ w) :
    l.Pairwise (Before kx ky) := by
  cases h with
  | last _ _ hpw => exact hpw
  | @cons b₀ b l₀' l' hb hp hpw ht =>
    have h0 : l₀' = [] := List.length_eq_zero_iff.1 (by rw [List.length_append] at hw; omega)
    subst h0
    have h1 : l' = [] := List.Perm.eq_nil ht.perm
    subst h1
    simpa using hpw

/-- Every list consists of ordered blocks of width one. -/
lemma blocks_one (l₀ : List γ) : Blocks kx ky 1 l₀ l₀ := by
  induction l₀ with
  | nil => exact Blocks.last (by simp) (List.Perm.refl _) List.Pairwise.nil
  | cons a l₀ ih =>
    exact Blocks.cons (b₀ := [a]) (b := [a]) rfl (List.Perm.refl _) (List.pairwise_singleton _ _) ih

/-- The hypotheses of the merge for two adjacent blocks of a segment. -/
lemma merge_blocks {b₀ b₀' b b' : List γ} (hseg : IsSegment (b₀ ++ b₀')) (hp : b.Perm b₀)
    (hp' : b'.Perm b₀') (hpw : b.Pairwise (Before kx ky)) (hpw' : b'.Pairwise (Before kx ky)) :
    (merge kx ky b b').Pairwise (Before kx ky) ∧ (merge kx ky b b').Perm (b₀ ++ b₀') := by
  obtain ⟨-, -, h₃⟩ := List.pairwise_append.1 hseg.1
  refine ⟨merge_pairwise hpw hpw' (fun u hu v hv => h₃ u (hp.subset hu) v (hp'.subset hv))
    (fun u hu v hv k huk hkv => ?_), (merge_perm b b').trans (List.Perm.append hp hp')⟩
  rcases List.mem_append.1 (hseg.2 u (List.mem_append_left _ (hp.subset hu)) v
    (List.mem_append_right _ (hp'.subset hv)) k huk hkv) with hk | hk
  · exact Or.inl (hp.symm.subset hk)
  · exact Or.inr (hp'.symm.subset hk)

/-- A pass turns ordered blocks of width `w` into ordered blocks of width `2 * w`. -/
lemma Blocks.pass {w : ℕ} (hw : 0 < w) : ∀ (n : ℕ) (l₀ l : List γ), l.length ≤ n →
    IsSegment l₀ → Blocks kx ky w l₀ l → Blocks kx ky (2 * w) l₀ (pass kx ky w l) := by
  intro n
  induction n with
  | zero =>
    intro l₀ l hn _ h
    have hl : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst hl
    have h0 : l₀ = [] := List.Perm.eq_nil h.perm.symm
    subst h0
    rw [pass_of_le (Or.inr (by simp))]
    exact Blocks.last (by simp) (List.Perm.refl _) List.Pairwise.nil
  | succ n ih =>
    intro l₀ l hn hseg h
    cases h with
    | last hlen hp hpw =>
      rw [pass_of_le (Or.inr (by rw [hp.length_eq]; exact hlen))]
      exact Blocks.last (by omega) hp hpw
    | @cons b₀ b l₀' l' hb hp hpw ht =>
      have hbl : b.length = w := by rw [hp.length_eq, hb]
      cases ht with
      | last hlen' hp' hpw' =>
        have hl' : l'.length ≤ w := by rw [hp'.length_eq]; exact hlen'
        have hpass : Garside.WeakMeet.pass kx ky w (b ++ l') = merge kx ky b l' := by
          rcases Nat.eq_zero_or_pos l'.length with h0 | h0
          · have : l' = [] := List.length_eq_zero_iff.1 h0
            subst this
            rw [pass_of_le (Or.inr (by simp [hbl]))]
            simp
          · rw [pass_of_lt hw (by rw [List.length_append]; omega), List.take_left' hbl,
              List.drop_left' hbl, List.take_of_length_le hl', Nat.two_mul, ← List.drop_drop,
              List.drop_left' hbl, List.drop_of_length_le hl',
              pass_of_le (Or.inr (by simp)), List.append_nil]
        rw [hpass]
        obtain ⟨h₁, h₂⟩ := merge_blocks hseg hp hp' hpw hpw'
        exact Blocks.last (by rw [List.length_append]; omega) h₂ h₁
      | @cons b₀' b' l₀'' l'' hb' hp' hpw' ht' =>
        have hbl' : b'.length = w := by rw [hp'.length_eq, hb']
        have hpass : Garside.WeakMeet.pass kx ky w (b ++ (b' ++ l'')) =
            merge kx ky b b' ++ Garside.WeakMeet.pass kx ky w l'' := by
          rw [pass_of_lt hw (by simp only [List.length_append]; omega), List.take_left' hbl,
            List.drop_left' hbl, List.take_left' hbl', Nat.two_mul, ← List.drop_drop,
            List.drop_left' hbl, List.drop_left' hbl']
        rw [hpass, ← List.append_assoc]
        have hseg' : IsSegment ((b₀ ++ b₀') ++ l₀'') := by rw [List.append_assoc]; exact hseg
        obtain ⟨h₁, h₂⟩ := merge_blocks hseg'.of_append_left hp hp' hpw hpw'
        refine Blocks.cons (by rw [List.length_append]; omega) h₂ h₁
          (ih l₀'' l'' ?_ hseg'.of_append_right ht')
        simp only [List.length_append] at hn
        omega

/-- The passes of widths `w`, `2 * w`, … below the length turn ordered blocks of width `w` into
the ordered arrangement of the whole list. -/
lemma sortFrom_pairwise {l₀ : List γ} (hseg : IsSegment l₀) : ∀ (d w : ℕ) (l : List γ),
    l₀.length - w ≤ d → 0 < w → Blocks kx ky w l₀ l →
    (sortFrom kx ky l₀.length w l).Pairwise (Before kx ky) := by
  intro d
  induction d with
  | zero =>
    intro w l hd hw h
    rw [sortFrom_of_le l (by omega)]
    exact h.pairwise (by omega)
  | succ d ih =>
    intro w l hd hw h
    by_cases hlt : w < l₀.length
    · rw [sortFrom_of_lt l hw hlt]
      exact ih (2 * w) _ (by omega) (by omega) (Blocks.pass hw _ l₀ l le_rfl hseg h)
    · rw [sortFrom_of_le l (by omega)]
      exact h.pairwise (by omega)

/-- **The sort of a segment is its ordered arrangement.** -/
theorem sort_pairwise {l₀ : List γ} (hseg : IsSegment l₀) :
    (sort kx ky l₀).Pairwise (Before kx ky) :=
  sortFrom_pairwise hseg _ 1 l₀ le_rfl Nat.one_pos (blocks_one l₀)

end Order

/-! ### Families of keys indexed by `Fin n` -/

section Fin

variable {n : ℕ}

/-- The list of all elements of `Fin n` in increasing order is a segment. -/
lemma isSegment_finRange (n : ℕ) : IsSegment (List.finRange n) :=
  ⟨List.pairwise_lt_finRange n, fun _ _ _ _ k _ _ => List.mem_finRange k⟩

/-- **The sort computes the arrangement with the largest set of admissible inversions.** Let `x`
and `y` be injective families of keys indexed by `Fin n`. The sort of the list of the pairs
`(x i, y i)` is the list of the pairs `(x (s t), y (s t))` for a permutation `s` such that every
pair `c < d` which `s` brings out of order, `d` standing before `c`, is admissible, that is,
`x c < x d` and `y d < y c`; and every permutation `s'` with this property brings out of order
only pairs that `s` brings out of order. -/
theorem exists_perm_sort (x : Fin n → α) (y : Fin n → β) (hx : Function.Injective x)
    (hy : Function.Injective y) :
    ∃ s : Equiv.Perm (Fin n),
      sort Prod.fst Prod.snd (List.ofFn fun i => (x i, y i)) =
          List.ofFn (fun t => (x (s t), y (s t))) ∧
        (∀ c d, c < d → s.symm d < s.symm c → x c < x d ∧ y d < y c) ∧
        ∀ s' : Equiv.Perm (Fin n),
          (∀ c d, c < d → s'.symm d < s'.symm c → x c < x d ∧ y d < y c) →
            ∀ c d, c < d → s'.symm d < s'.symm c → s.symm d < s.symm c := by
  set L := sort x y (List.finRange n) with hL
  have hperm : L.Perm (List.finRange n) := sort_perm _
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : L.Nodup := hperm.nodup_iff.2 (List.nodup_finRange n)
  have hpw : L.Pairwise (Before x y) := sort_pairwise (isSegment_finRange n)
  let sf : Fin n → Fin n := fun t => L[t.val]'(by rw [hlen]; exact t.isLt)
  have hinj : Function.Injective sf := by
    intro t t' h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 h)
  let s : Equiv.Perm (Fin n) := Equiv.ofBijective sf ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hs : ∀ t, s t = sf t := fun t => rfl
  have hLs : L = List.ofFn s := by
    apply List.ext_getElem
    · rw [hlen, List.length_ofFn]
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      rfl
  have hB : ∀ i j : Fin n, i < j → Before x y (s i) (s j) := by
    intro i j hij
    exact (List.pairwise_iff_getElem.1 hpw) i.val j.val (by rw [hlen]; exact i.isLt)
      (by rw [hlen]; exact j.isLt) hij
  have hB' : ∀ c d : Fin n, Before x y d c → s.symm d < s.symm c := by
    intro c d h
    rcases lt_trichotomy (s.symm d) (s.symm c) with h' | h' | h'
    · exact h'
    · exact absurd (s.symm.injective h') h.ne
    · have := hB _ _ h'
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact absurd this h.asymm
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [List.ofFn_eq_map, sort_map (fun i => (x i, y i)) (List.finRange n)]
    change List.map _ L = _
    rw [hLs, List.map_ofFn]
    rfl
  · intro c d hcd h
    have hb := hB _ _ h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hb
    rcases hb with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact absurd hcd (lt_asymm h₁)
    · have hns : ¬ Step x y c d := fun h => h₂ h.reach
      simp only [Step, not_and, not_or, not_lt] at hns
      exact ⟨lt_of_le_of_ne (hns hcd).1 fun e => hcd.ne (hx e),
        lt_of_le_of_ne (hns hcd).2 fun e => hcd.ne' (hy e)⟩
  · intro s' hs' c d hcd h
    apply hB'
    refine Or.inr ⟨hcd, fun hr => ?_⟩
    have hmono : ∀ u v, Reach x y u v → s'.symm u ≤ s'.symm v := by
      intro u v huv
      induction huv with
      | refl => exact le_rfl
      | @tail m v _ hstep ih =>
        refine ih.trans ?_
        by_contra hlt
        obtain ⟨h₁, h₂⟩ := hs' m v hstep.1 (not_le.1 hlt)
        rcases hstep.2 with h | h
        · exact lt_asymm h h₁
        · exact lt_asymm h h₂
    exact absurd (hmono c d hr) (not_le.2 h)

end Fin

end Garside.WeakMeet
