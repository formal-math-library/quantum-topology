import Canon.Lemmas.LMO.UnionGraft
import Canon.Lemmas.LMO.Trees
import Canon.LMO.Tree

/-!
# The recursion for the elements `T_m^n` with any base point

The element `T_m^n` of Le, Murakami and Ohtsuki is defined by a recursion over the group of the
least leg. This file shows that `T_m^n` is carried along the isomorphisms of ordered sets of
legs, and that the recursion holds with the group of any leg in place of the group of the least
one: the groups are not ordered among themselves.

## Main results

* `LMO.forest_orderIso`: `T_m^n` is carried along an isomorphism of ordered sets of legs.
* `LMO.forest_succ_eq_sum_base`: `T_m^(n+1)` is the sum, over the groups `B` of any fixed point,
  of the union of `T` on `B` with `T^n` on the other points.

The proof of the second result expands the sum over the groups of a point `x` once more, at a
second point `y`: the terms are those of the groups that contain both points and those of the
pairs of disjoint groups of `x` and of `y` (`LMO.forestPairTerm`), and both kinds are symmetric
in `x` and `y`.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

variable (R : Type*) [CommRing R]

/-- An isomorphism of ordered sets, restricted to subsets that correspond to each other. -/
def subtypeIso {α β : Type*} [LE α] [LE β] (e : α ≃o β) {p : α → Prop} {q : β → Prop}
    (h : ∀ a, p a ↔ q (e a)) : {a // p a} ≃o {b // q b} where
  toEquiv := e.toEquiv.subtypeEquiv h
  map_rel_iff' := e.map_rel_iff

/-- A subset of a subset is a subset of the whole set, with the same order. -/
def subSubIso {α : Type*} [LE α] {p : α → Prop} {q : {a // p a} → Prop} {r : α → Prop}
    (h : ∀ a, r a ↔ ∃ h : p a, q ⟨a, h⟩) : {a // r a} ≃o {b : {a // p a} // q b} where
  toFun a := ⟨⟨a.1, ((h a.1).1 a.2).fst⟩, ((h a.1).1 a.2).snd⟩
  invFun b := ⟨b.1.1, (h b.1.1).2 ⟨b.1.2, b.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- In a union of three graphs the first two can be exchanged, up to the names of the legs. -/
theorem union_left_comm {L M N : Type*} [DecidableEq L] [DecidableEq M] [DecidableEq N]
    (x : Space R L) (y : Space R M) (z : Space R N) :
    Space.union R y (Space.union R x z) =
      Space.relabelLegs R
        ((Equiv.sumAssoc L M N).symm.trans
          ((Equiv.sumCongr (Equiv.sumComm L M) (Equiv.refl N)).trans (Equiv.sumAssoc M L N)))
        (Space.union R x (Space.union R y z)) := by
  rw [← Space.union_assoc R y x z, ← Space.union_comm R x y, Space.union_relabelLegs_left,
    relabelLegs_relabelLegs, ← Space.union_assoc R x y z, relabelLegs_relabelLegs]
  congr 2
  ext s
  rcases s with (a | b) | c <;> rfl

/-- A sum over the subsets of the complement of a set `B` is a sum over the subsets of the whole
set that do not meet `B`. -/
theorem sum_finset_subtype {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (P : Finset α → Prop) [DecidablePred P] (F : Finset {a // a ∉ B} → M) :
    ∑ C' ∈ (Finset.univ : Finset (Finset {a // a ∉ B})).filter
        (fun C' => P (C'.map (Function.Embedding.subtype _))), F C' =
      ∑ C ∈ (Finset.univ : Finset (Finset α)).filter (fun C => P C ∧ Disjoint B C),
        F (C.subtype (· ∉ B)) := by
  have hl : ∀ C' : Finset {a // a ∉ B},
      (C'.map (Function.Embedding.subtype _)).subtype (· ∉ B) = C' := fun C' => by
    ext b
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨c, hc, hcb⟩ => Subtype.ext hcb ▸ hc, fun hb => ⟨b, hb, rfl⟩⟩
  have hr : ∀ C : Finset α, Disjoint B C →
      (C.subtype (· ∉ B)).map (Function.Embedding.subtype _) = C := fun C hC =>
    Finset.subtype_map_of_mem fun a ha => Finset.disjoint_right.mp hC ha
  refine Finset.sum_nbij' (fun C' => C'.map (Function.Embedding.subtype _))
    (fun C => C.subtype (· ∉ B)) ?_ ?_ ?_ ?_ ?_
  · intro C' hC'
    rw [Finset.mem_filter] at hC' ⊢
    refine ⟨Finset.mem_univ _, hC'.2, Finset.disjoint_right.mpr fun a ha => ?_⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
    exact b.2
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ _, by rw [hr C hC.2.2]; exact hC.2.1⟩
  · intro C' _
    exact hl C'
  · intro C hC
    exact hr C (Finset.mem_filter.mp hC).2.2
  · intro C' _
    rw [hl C']

variable [Algebra ℚ R]

/-- The element `T_m^n` is carried along an isomorphism of ordered sets of legs. -/
theorem forest_orderIso (n : ℕ) {α β : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    [Fintype β] [LinearOrder β] [DecidableEq β] (e : α ≃o β) :
    Space.relabelLegs R e.toEquiv (forest R n α) = forest R n β := by
  induction n generalizing α β with
  | zero =>
    have hc : Fintype.card α = Fintype.card β := Fintype.card_congr e.toEquiv
    rw [forest, forest]
    by_cases h : Fintype.card α = 0
    · rw [dif_pos h, dif_pos (hc ▸ h), Space.relabelLegs_cls]
      congr 1
      apply Diagram.ext
      intro y
      have : IsEmpty β := Fintype.card_eq_zero_iff.mp (hc ▸ h)
      rcases y with ⟨v, _⟩ | l
      · exact v.elim0
      · exact isEmptyElim l
    · rw [dif_neg h, dif_neg (hc ▸ h), map_zero]
  | succ n ih =>
    rw [forest, forest, map_sum]
    refine Finset.sum_equiv e.toEquiv.finsetCongr ?_ ?_
    · intro B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply,
        Finset.card_map]
      refine and_congr_right fun _ => ⟨fun h x => ?_, fun h x => ?_⟩
      · obtain ⟨y, hy, hyx⟩ := h (e.symm x)
        exact ⟨e y, Finset.mem_map_of_mem _ hy, by simpa using e.monotone hyx⟩
      · obtain ⟨y, hy, hyx⟩ := h (e x)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨z, hz, e.le_iff_le.mp hyx⟩
    · intro B _
      have h1 : ∀ a, a ∈ B ↔ e a ∈ e.toEquiv.finsetCongr B := fun a => by simp
      have h2 : ∀ a, a ∉ B ↔ e a ∉ e.toEquiv.finsetCongr B := fun a => by simp
      rw [← relabelLegs_treeOn R (subtypeIso e (q := (· ∈ e.toEquiv.finsetCongr B)) h1),
        ← ih (subtypeIso e (q := (· ∉ e.toEquiv.finsetCongr B)) h2),
        Space.union_relabelLegs, relabelLegs_relabelLegs, relabelLegs_relabelLegs]
      congr 2
      ext x
      rcases x with b | b <;> rfl

/-- The term of two groups: the union of `T` on a group `B`, of `T` on the part of a second
group `C` outside `B` and of `T^n` on the other points. The last two are first put together on
the complement of `B`, as in the recursion for `T^(n+1)` on that complement. -/
def forestPairTerm (n : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (B C : Finset α) : Space R α :=
  Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
    (Space.union R (treeOn R {a // a ∈ B})
      (Space.relabelLegs R (Equiv.sumCompl (· ∈ C.subtype (· ∉ B)))
        (Space.union R (treeOn R {b // b ∈ C.subtype (· ∉ B)})
          (forest R n {b // b ∉ C.subtype (· ∉ B)}))))

/-- For disjoint groups `B` and `C`, the term of the two groups is the union of `T` on `B`, of
`T` on `C` and of `T^n` on the other points, each leg being named by its point. -/
theorem forestPairTerm_eq (n : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    {B C : Finset α} (h : Disjoint B C) (q : α → Prop) [DecidablePred q]
    (hq : ∀ a, q a ↔ a ∉ B ∧ a ∉ C) :
    ∃ g : {a // a ∈ B} ⊕ ({a // a ∈ C} ⊕ {a // q a}) ≃ α,
      (∀ x, g x = Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val) x) ∧
      forestPairTerm R n B C = Space.relabelLegs R g
        (Space.union R (treeOn R {a // a ∈ B})
          (Space.union R (treeOn R {a // a ∈ C}) (forest R n {a // q a}))) := by
  have h1 : ∀ a, a ∈ C ↔ ∃ h : a ∉ B, (⟨a, h⟩ : {a // a ∉ B}) ∈ C.subtype (· ∉ B) := fun a => by
    simp only [Finset.mem_subtype]
    exact ⟨fun ha => ⟨Finset.disjoint_right.mp h ha, ha⟩, fun ⟨_, ha⟩ => ha⟩
  have h2 : ∀ a, q a ↔ ∃ h : a ∉ B, (⟨a, h⟩ : {a // a ∉ B}) ∉ C.subtype (· ∉ B) := fun a => by
    simp only [Finset.mem_subtype, hq]
    exact ⟨fun ⟨ha, hc⟩ => ⟨ha, hc⟩, fun ⟨ha, hc⟩ => ⟨ha, hc⟩⟩
  refine ⟨(Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (subSubIso (q := (· ∈ C.subtype (· ∉ B))) h1).toEquiv
      (subSubIso (q := (· ∉ C.subtype (· ∉ B))) h2).toEquiv).trans
        (Equiv.sumCompl (· ∈ C.subtype (· ∉ B))))).trans (Equiv.sumCompl (· ∈ B)), ?_, ?_⟩
  · intro x
    rcases x with b | c | e <;> rfl
  · rw [forestPairTerm, ← relabelLegs_treeOn R (subSubIso (q := (· ∈ C.subtype (· ∉ B))) h1),
      ← forest_orderIso R n (subSubIso (q := (· ∉ C.subtype (· ∉ B))) h2),
      Space.union_relabelLegs, relabelLegs_relabelLegs, Space.union_relabelLegs_right,
      relabelLegs_relabelLegs]

/-- The term of two disjoint groups does not depend on the order of the two groups. -/
theorem forestPairTerm_comm (n : ℕ) {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    {B C : Finset α} (h : Disjoint B C) : forestPairTerm R n B C = forestPairTerm R n C B := by
  obtain ⟨g, hg, h1⟩ := forestPairTerm_eq R n h (fun a => a ∉ B ∧ a ∉ C) fun a => Iff.rfl
  obtain ⟨g', hg', h2⟩ := forestPairTerm_eq R n h.symm (fun a => a ∉ B ∧ a ∉ C) fun a => and_comm
  rw [h1, h2, union_left_comm R (treeOn R {a // a ∈ B}) (treeOn R {a // a ∈ C}),
    relabelLegs_relabelLegs]
  congr 2
  ext x
  rw [hg, Equiv.trans_apply, hg']
  rcases x with b | c | e <;> rfl

/-- A term of the recursion for `T_m^1` vanishes unless its group is the whole set of legs. -/
theorem forest_zero_term {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α] {B : Finset α}
    (hB : B ≠ Finset.univ) :
    Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
      (Space.union R (treeOn R {a // a ∈ B}) (forest R 0 {a // a ∉ B})) = 0 := by
  have hne : Fintype.card {a // a ∉ B} ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
      by_contra hcon
      exact hB (Finset.eq_univ_iff_forall.mpr fun a => by_contra fun ha => hcon ⟨a, ha⟩)
    have : Nonempty {a // a ∉ B} := ⟨⟨a, ha⟩⟩
    exact Fintype.card_ne_zero
  rw [forest, dif_neg hne, map_zero, map_zero]

/-- Given the recursion with any base point for `T^(n+1)`, the sum for `T^(n+2)` over the groups
of a point `x` splits, for a second point `y`, into the terms of the groups that contain `y` and
the terms of two disjoint groups, of `x` and of `y`. -/
theorem sum_base_expand (n : ℕ)
    (ih : ∀ (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β] (z : β),
      forest R (n + 1) β =
        ∑ B ∈ (Finset.univ : Finset (Finset β)).filter (fun B => 2 ≤ B.card ∧ z ∈ B),
          Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})))
    {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α] (x y : α) :
    ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ x ∈ B),
        Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R (n + 1) {a // a ∉ B})) =
      ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => (2 ≤ B.card ∧ x ∈ B) ∧ y ∈ B),
          Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R (n + 1) {a // a ∉ B})) +
        ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => (2 ≤ B.card ∧ x ∈ B) ∧ y ∉ B),
          ∑ C ∈ (Finset.univ : Finset (Finset α)).filter
              (fun C => (2 ≤ C.card ∧ y ∈ C) ∧ Disjoint B C),
            forestPairTerm R n B C := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun B => y ∈ B), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  refine Finset.sum_congr rfl fun B hB => ?_
  have hy : y ∉ B := (Finset.mem_filter.mp hB).2.2
  have hf : (Finset.univ : Finset (Finset {a // a ∉ B})).filter
      (fun C' => 2 ≤ C'.card ∧ (⟨y, hy⟩ : {a // a ∉ B}) ∈ C') =
      Finset.univ.filter (fun C' => (fun C : Finset α => 2 ≤ C.card ∧ y ∈ C)
        (C'.map (Function.Embedding.subtype _))) :=
    Finset.filter_congr fun C' _ => by simp [hy]
  rw [ih {a // a ∉ B} ⟨y, hy⟩, map_sum, map_sum, hf]
  exact sum_finset_subtype B (fun C => 2 ≤ C.card ∧ y ∈ C) _

/-- The recursion for `T_m^(n+1)` holds with the group of any point `x₀` in place of the group
of the least point: `T_m^(n+1)` is the sum, over the groups `B` of at least two points that
contain `x₀`, of the union of `T` on `B` with `T^n` on the other points. -/
theorem forest_succ_eq_sum_base (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α]
    (x₀ : α) :
    forest R (n + 1) α =
      ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ x₀ ∈ B),
        Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) := by
  induction n generalizing α with
  | zero =>
    rw [forest_one]
    by_cases h2 : 2 ≤ Fintype.card α
    · rw [Finset.sum_eq_single_of_mem Finset.univ, forest_one_term]
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [Finset.card_univ], Finset.mem_univ _⟩
      · intro B _ hB
        exact forest_zero_term R hB
    · unfold treeOn
      rw [dif_neg h2]
      symm
      refine Finset.sum_eq_zero fun B hB => ?_
      have := (Finset.mem_filter.mp hB).2.1
      have := Finset.card_le_univ B
      omega
  | succ n ih =>
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, ∀ x, a₀ ≤ x := by
      have : Nonempty α := ⟨x₀⟩
      exact Finite.exists_min id
    have hleast : forest R (n + 1 + 1) α =
        ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 ≤ B.card ∧ a₀ ∈ B),
          Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
            (Space.union R (treeOn R {a // a ∈ B}) (forest R (n + 1) {a // a ∉ B})) := by
      rw [forest]
      refine Finset.sum_congr (Finset.filter_congr fun B _ => and_congr_right fun _ => ?_)
        fun _ _ => rfl
      refine ⟨fun h => ?_, fun h x => ⟨a₀, h, ha₀ x⟩⟩
      obtain ⟨y, hy, hya⟩ := h a₀
      rwa [le_antisymm hya (ha₀ y)] at hy
    rw [hleast, sum_base_expand R n ih a₀ x₀, sum_base_expand R n ih x₀ a₀]
    congr 1
    · exact Finset.sum_congr (Finset.filter_congr fun B _ => by tauto) fun _ _ => rfl
    · refine (Finset.sum_comm'
        (t' := Finset.univ.filter fun C : Finset α => (2 ≤ C.card ∧ x₀ ∈ C) ∧ a₀ ∉ C)
        (s' := fun C => Finset.univ.filter fun B : Finset α =>
          (2 ≤ B.card ∧ a₀ ∈ B) ∧ Disjoint C B) ?_).trans ?_
      · intro B C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hB, -⟩, hC, hd⟩
          exact ⟨⟨hB, hd.symm⟩, hC, fun h => Finset.disjoint_left.mp hd hB.2 h⟩
        · rintro ⟨⟨hB, hd⟩, hC, -⟩
          exact ⟨⟨hB, fun h => Finset.disjoint_left.mp hd hC.2 h⟩, hC, hd.symm⟩
      · exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun B hB =>
          forestPairTerm_comm R n (Finset.mem_filter.mp hB).2.2.symm

end LMO

end
