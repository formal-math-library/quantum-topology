import Canon.Lemmas.Jacobi.Cabling.Cable
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Sorting a list by laps

Rules for the list `Jacobi.lapSort f l`, the entries of `l` sorted by their laps `f`, entries of
the same lap keeping their order: it is sorted, sorting commutes with filtering and with renaming,
a list splits at every threshold of the laps, and an entry of extreme lap stays at its end of the
list. The last section moves the first entry of a list to the end, the step that turns a list of
the legs on a circle into a rotated list.
-/

namespace Jacobi

variable {α : Type*} {n : ℕ}

/-- A list sorted for a relation is the list of its entries with a property that passes from an
entry to all smaller ones, followed by the list of the other entries. -/
theorem filter_append_filter_not_of_pairwise {R : α → α → Prop} {p : α → Bool}
    (hp : ∀ a b, R a b → p b = true → p a = true) :
    ∀ {m : List α}, m.Pairwise R → m.filter p ++ m.filter (fun b => !p b) = m
  | [], _ => rfl
  | a :: m, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [ha]), List.cons_append,
        filter_append_filter_not_of_pairwise hp h.2]
    · have hm : ∀ b ∈ m, ¬ p b = true := fun b hb hpb => ha (hp a b (h.1 b hb) hpb)
      rw [List.filter_cons_of_neg ha, List.filter_cons_of_pos (by simp [ha]),
        List.filter_eq_nil_iff.mpr hm, List.nil_append,
        List.filter_eq_self.mpr (by simpa using hm)]

/-- Concatenating lists that are empty except the one of a given index, over a list of indices
without repetitions that contains this index, gives the list of that index. -/
theorem flatMap_ite_eq_of_nodup {ι : Type*} [DecidableEq ι] (i : ι) (l : List α) :
    ∀ {L : List ι}, L.Nodup → i ∈ L → (L.flatMap fun j => if j = i then l else []) = l
  | [], _, h => absurd h List.not_mem_nil
  | b :: L, hL, h => by
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons]
    by_cases hb : b = i
    · have hnil : (L.flatMap fun j => if j = i then l else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        have hji : j ≠ i := fun hji => hL.1 (hb ▸ hji ▸ hj)
        rw [if_neg hji]
      rw [if_pos hb, hnil, List.append_nil]
    · have hi : i ∈ L := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      rw [if_neg hb, List.nil_append, flatMap_ite_eq_of_nodup i l hL.2 hi]

/-- Sorting by laps depends only on the laps of the entries of the list. -/
theorem lapSort_congr {f g : α → Fin n} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    lapSort f l = lapSort g l := by
  unfold lapSort
  refine List.flatMap_congr fun j _ => List.filter_congr fun a ha => ?_
  rw [h a ha]

/-- Sorting by laps commutes with filtering. -/
theorem filter_lapSort (f : α → Fin n) (p : α → Bool) (l : List α) :
    (lapSort f l).filter p = lapSort f (l.filter p) := by
  unfold lapSort
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.filter_filter, List.filter_filter]
  exact List.filter_congr fun a _ => Bool.and_comm _ _

/-- Sorting by laps commutes with renaming the entries. -/
theorem lapSort_map {β : Type*} (f : β → Fin n) (g : α → β) (l : List α) :
    lapSort f (l.map g) = (lapSort (f ∘ g) l).map g := by
  unfold lapSort
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.filter_map]
  rfl

/-- A list sorted by laps is sorted: the laps do not decrease along it. -/
theorem pairwise_lapSort (f : α → Fin n) (l : List α) :
    (lapSort f l).Pairwise fun a b => f a ≤ f b := by
  unfold lapSort
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => List.pairwise_of_forall_mem_list fun a ha b hb => ?_, ?_⟩
  · have h1 : f a = j := by simpa using (List.mem_filter.mp ha).2
    have h2 : f b = j := by simpa using (List.mem_filter.mp hb).2
    rw [h1, h2]
  · refine (List.pairwise_lt_finRange n).imp ?_
    intro i j hij a ha b hb
    have h1 : f a = i := by simpa using (List.mem_filter.mp ha).2
    have h2 : f b = j := by simpa using (List.mem_filter.mp hb).2
    rw [h1, h2]
    exact hij.le

/-- A list whose entries all have the same lap is not changed by sorting. -/
theorem lapSort_eq_self_of_forall_eq {f : α → Fin n} {l : List α} (i : Fin n)
    (h : ∀ a ∈ l, f a = i) : lapSort f l = l := by
  unfold lapSort
  have key : ∀ j ∈ List.finRange n, (l.filter fun a => f a = j) = if j = i then l else [] := by
    intro j _
    by_cases hj : j = i
    · rw [if_pos hj]
      exact List.filter_eq_self.mpr fun a ha => by simp [h a ha, hj]
    · rw [if_neg hj]
      refine List.filter_eq_nil_iff.mpr fun a ha => ?_
      have hij : ¬ i = j := fun h' => hj h'.symm
      simpa [h a ha] using hij
  rw [List.flatMap_congr key]
  exact flatMap_ite_eq_of_nodup i l (List.nodup_finRange n) (List.mem_finRange i)

/-- Sorting by laps splits at every threshold: for a property that passes from an entry to all
entries of smaller or equal lap, the sorted list is the sorted list of the entries with the
property followed by the sorted list of the others. -/
theorem lapSort_eq_append (f : α → Fin n) {p : α → Bool}
    (hp : ∀ a b, f a ≤ f b → p b = true → p a = true) (l : List α) :
    lapSort f l = lapSort f (l.filter p) ++ lapSort f (l.filter fun b => !p b) := by
  rw [← filter_lapSort, ← filter_lapSort]
  exact (filter_append_filter_not_of_pairwise hp (pairwise_lapSort f l)).symm

/-- A first entry of least lap stays first. -/
theorem lapSort_cons_of_forall_le {f : α → Fin n} {a : α} {l : List α}
    (h : ∀ b ∈ l, f a ≤ f b) : lapSort f (a :: l) = a :: lapSort f l := by
  have hp : ∀ x y, f x ≤ f y → decide (f y ≤ f a) = true → decide (f x ≤ f a) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq] at hy ⊢
    exact hxy.trans hy
  have h1 : (a :: l).filter (fun b => decide (f b ≤ f a)) =
      a :: l.filter (fun b => decide (f b ≤ f a)) :=
    List.filter_cons_of_pos (by simp)
  have h2 : (a :: l).filter (fun b => !decide (f b ≤ f a)) =
      l.filter (fun b => !decide (f b ≤ f a)) :=
    List.filter_cons_of_neg (by simp)
  have h3 : ∀ b ∈ a :: l.filter (fun b => decide (f b ≤ f a)), f b = f a := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · have hb' := List.mem_filter.mp hb
      exact le_antisymm (by simpa using hb'.2) (h b hb'.1)
  have h4 : ∀ b ∈ l.filter (fun b => decide (f b ≤ f a)), f b = f a :=
    fun b hb => h3 b (List.mem_cons_of_mem _ hb)
  rw [lapSort_eq_append f hp (a :: l), lapSort_eq_append f hp l, h1, h2,
    lapSort_eq_self_of_forall_eq (f a) h3, lapSort_eq_self_of_forall_eq (f a) h4,
    List.cons_append]

/-- A last entry of greatest lap stays last. -/
theorem lapSort_concat_of_forall_le {f : α → Fin n} {a : α} {l : List α}
    (h : ∀ b ∈ l, f b ≤ f a) : lapSort f (l ++ [a]) = lapSort f l ++ [a] := by
  have hp : ∀ x y, f x ≤ f y → decide (f y < f a) = true → decide (f x < f a) = true := by
    intro x y hxy hy
    simp only [decide_eq_true_eq] at hy ⊢
    exact lt_of_le_of_lt hxy hy
  have h1 : (l ++ [a]).filter (fun b => decide (f b < f a)) =
      l.filter (fun b => decide (f b < f a)) := by
    rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_nil, List.append_nil]
  have h2 : (l ++ [a]).filter (fun b => !decide (f b < f a)) =
      l.filter (fun b => !decide (f b < f a)) ++ [a] := by
    rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil]
  have h4 : ∀ b ∈ l.filter (fun b => !decide (f b < f a)), f b = f a := by
    intro b hb
    have hb' := List.mem_filter.mp hb
    exact le_antisymm (h b hb'.1) (by simpa using hb'.2)
  have h3 : ∀ b ∈ l.filter (fun b => !decide (f b < f a)) ++ [a], f b = f a := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h4 b hb
    · rw [List.mem_singleton.mp hb]
  rw [lapSort_eq_append f hp (l ++ [a]), lapSort_eq_append f hp l, h1, h2,
    lapSort_eq_self_of_forall_eq (f a) h3, lapSort_eq_self_of_forall_eq (f a) h4,
    List.append_assoc]

/-- Moving the first entry of a list to the end and lowering its lap by one, cyclically: either
the sorted list does not change, or the entry is first before and last after, the rest being the
same. Here `f` gives the laps after the move. -/
theorem lapSort_cons_update_finRotate [DecidableEq α] (f : α → Fin n) {a : α} {l : List α}
    (ha : a ∉ l) :
    lapSort (Function.update f a (finRotate n (f a))) (a :: l) = lapSort f (l ++ [a]) ∨
      ∃ m, lapSort (Function.update f a (finRotate n (f a))) (a :: l) = a :: m ∧
        lapSort f (l ++ [a]) = m ++ [a] := by
  have hne : ∀ b ∈ l, b ≠ a := fun b hb hba => ha (hba ▸ hb)
  have hl : ∀ b ∈ l, Function.update f a (finRotate n (f a)) b = f b :=
    fun b hb => Function.update_of_ne (hne b hb) _ _
  cases n with
  | zero => exact (f a).elim0
  | succ n =>
    by_cases hlast : f a = Fin.last n
    · right
      refine ⟨lapSort f l, ?_, lapSort_concat_of_forall_le fun b _ => ?_⟩
      · rw [lapSort_cons_of_forall_le, lapSort_congr hl]
        intro b _
        rw [Function.update_self, hlast, finRotate_last]
        exact Fin.zero_le _
      · rw [hlast]
        exact Fin.le_last _
    · left
      have hrot : ((finRotate (n + 1) (f a) : Fin (n + 1)) : ℕ) = (f a : ℕ) + 1 :=
        coe_finRotate_of_ne_last hlast
      have hp : ∀ (g : α → Fin (n + 1)) (x y : α), g x ≤ g y → decide (g y ≤ f a) = true →
          decide (g x ≤ f a) = true := by
        intro g x y hxy hy
        simp only [decide_eq_true_eq] at hy ⊢
        exact hxy.trans hy
      have e1 : (a :: l).filter
          (fun b => decide (Function.update f a (finRotate (n + 1) (f a)) b ≤ f a)) =
          l.filter (fun b => decide (f b ≤ f a)) := by
        rw [List.filter_cons_of_neg]
        · exact List.filter_congr fun b hb => by rw [hl b hb]
        · rw [Function.update_self, decide_eq_true_eq, Fin.le_def, hrot]
          omega
      have e2 : (a :: l).filter
          (fun b => !decide (Function.update f a (finRotate (n + 1) (f a)) b ≤ f a)) =
          a :: l.filter (fun b => !decide (f b ≤ f a)) := by
        rw [List.filter_cons_of_pos]
        · congr 1
          exact List.filter_congr fun b hb => by rw [hl b hb]
        · rw [Function.update_self, Bool.not_eq_true', decide_eq_false_iff_not, Fin.le_def, hrot]
          omega
      have e3 : (l ++ [a]).filter (fun b => decide (f b ≤ f a)) =
          l.filter (fun b => decide (f b ≤ f a)) ++ [a] := by
        rw [List.filter_append, List.filter_cons_of_pos (by simp), List.filter_nil]
      have e4 : (l ++ [a]).filter (fun b => !decide (f b ≤ f a)) =
          l.filter (fun b => !decide (f b ≤ f a)) := by
        rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_nil,
          List.append_nil]
      have hl' : ∀ (p : α → Bool), ∀ b ∈ l.filter p,
          Function.update f a (finRotate (n + 1) (f a)) b = f b :=
        fun p b hb => hl b (List.mem_filter.mp hb).1
      rw [lapSort_eq_append _ (hp _) (a :: l), lapSort_eq_append f (hp f) (l ++ [a]), e1, e2, e3,
        e4, lapSort_congr (hl' _), lapSort_cons_of_forall_le, lapSort_congr (hl' _),
        lapSort_concat_of_forall_le, List.append_assoc, List.singleton_append]
      · intro b hb
        have hb' := List.mem_filter.mp hb
        simpa using hb'.2
      · intro b hb
        have hb' := List.mem_filter.mp hb
        have hlt : ¬ f b ≤ f a := by simpa using hb'.2
        rw [Function.update_self, hl b hb'.1, Fin.le_def, hrot]
        rw [Fin.le_def] at hlt
        omega

end Jacobi
