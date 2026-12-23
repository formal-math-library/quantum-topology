import Canon.Lemmas.LMO.ForestSymm
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The elements `T_m^n` as sums over all configurations

The element `T_m^n` of Le, Murakami and Ohtsuki is the sum of all configurations of a disjoint
union of `n` trees `T`.  The definition counts each configuration once, by a recursion over the
tree at the least leg.  Here the legs are coloured with `n` colours in all ways, with a tree `T` on
each colour, so that each configuration occurs `n!` times.

## Main definitions

* `LMO.unionFamily`: the disjoint union of a finite sequence of elements.

## Main results

* `LMO.factorial_smul_forest`: `n!` times `T_m^n` is the sum over the colourings of the legs.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest

variable (R : Type*) [CommRing R]

/-- The first of a finite sequence of sets and the others together are all of them. -/
def sumSigmaSucc {n : ℕ} (L : Fin (n + 1) → Type) : L 0 ⊕ (Σ i : Fin n, L i.succ) ≃ Σ i, L i where
  toFun := Sum.elim (Sigma.mk 0) fun x => ⟨x.1.succ, x.2⟩
  invFun x := Fin.cases (motive := fun i => L i → L 0 ⊕ (Σ i : Fin n, L i.succ)) Sum.inl
    (fun i a => Sum.inr ⟨i, a⟩) x.1 x.2
  left_inv x := by rcases x with a | ⟨i, a⟩ <;> rfl
  right_inv x := by
    obtain ⟨i, a⟩ := x
    induction i using Fin.cases <;> rfl

/-- The disjoint union of a finite sequence of elements. -/
def unionFamily : (n : ℕ) → (L : Fin n → Type) → [∀ i, DecidableEq (L i)] →
    (∀ i, Space R (L i)) → Space R (Σ i, L i)
  | 0, L, _, _ =>
    haveI : IsEmpty (Σ i, L i) := ⟨fun x => x.1.elim0⟩
    (Diagram.nil (Fin 0) (Σ i, L i)).cls R
  | n + 1, L, _, x =>
    Space.relabelLegs R (sumSigmaSucc L)
      (Space.union R (x 0) (unionFamily n (fun i => L i.succ) fun i => x i.succ))

/-- The disjoint union of renamed elements. -/
theorem unionFamily_relabelLegs (n : ℕ) (L M : Fin n → Type) [∀ i, DecidableEq (L i)]
    [∀ i, DecidableEq (M i)] (e : ∀ i, L i ≃ M i) (x : ∀ i, Space R (L i)) :
    unionFamily R n M (fun i => Space.relabelLegs R (e i) (x i)) =
      Space.relabelLegs R (Equiv.sigmaCongrRight e) (unionFamily R n L x) := by
  induction n with
  | zero =>
    rw [unionFamily, unionFamily, Space.relabelLegs_cls]
    congr 1
    apply Diagram.ext
    intro y
    rcases y with ⟨v, _⟩ | l
    · exact v.elim0
    · exact l.1.elim0
  | succ n ih =>
    rw [unionFamily, unionFamily, ih, Space.union_relabelLegs, relabelLegs_relabelLegs,
      relabelLegs_relabelLegs]
    congr 2
    ext z : 1
    rcases z with a | ⟨i, a⟩ <;> rfl

/-- A disjoint union with a factor zero is zero. -/
theorem unionFamily_eq_zero {n : ℕ} {L : Fin n → Type} [∀ i, DecidableEq (L i)]
    {x : ∀ i, Space R (L i)} {i : Fin n} (h : x i = 0) : unionFamily R n L x = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [unionFamily]
    induction i using Fin.cases with
    | zero => rw [h, map_zero, LinearMap.zero_apply, map_zero]
    | succ i => rw [ih (x := fun i => x i.succ) (i := i) h, map_zero, map_zero]

variable [Algebra ℚ R]

/-- There is no tree `T` on fewer than two legs. -/
theorem treeOn_of_card_lt_two {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (h : ¬2 ≤ Fintype.card α) : treeOn R α = 0 :=
  dif_neg h

/-- The sum over the trees `T` of all the configurations counts `T_m^(n+1)` once for each of its
`n + 1` trees. -/
theorem sum_union_treeOn_forest (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    ∑ B : Finset α, Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) =
      (n + 1) • forest R (n + 1) α := by
  have hz : ∀ (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β] (B : Finset β)
      (y : Space R {b // b ∉ B}), ¬2 ≤ B.card →
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {b // b ∈ B}) y) = 0 := fun β _ _ _ B y hB => by
    rw [treeOn_of_card_lt_two R (by rwa [Fintype.card_coe]), map_zero, LinearMap.zero_apply,
      map_zero]
  -- the configurations whose tree at the point `z` is the one removed
  have hbase : ∀ (k : ℕ) (β : Type) [Fintype β] [LinearOrder β] [DecidableEq β] (z : β),
      ∑ B ∈ (Finset.univ : Finset (Finset β)).filter (fun B => z ∈ B),
        Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
          (Space.union R (treeOn R {b // b ∈ B}) (forest R k {b // b ∉ B})) =
        forest R (k + 1) β := fun k β _ _ _ z => by
    rw [forest_succ_eq_sum_base R k β z]
    refine (Finset.sum_subset (fun B hB => ?_) fun B hB hB' => ?_).symm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2.2⟩
    · exact hz β B _ fun h => hB' (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hB).2⟩)
  induction n generalizing α with
  | zero =>
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
    · rw [Finset.sum_eq_zero fun B _ => hz α B _ fun h => ?_, forest, Finset.sum_eq_zero, smul_zero]
      · intro B hB
        exact hz α B _ fun h => by simp [Finset.eq_empty_of_isEmpty B] at h
      · simp [Finset.eq_empty_of_isEmpty B] at h
    · rw [zero_add, one_smul, ← hbase 0 α x₀]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun B _ hB => ?_).symm
      exact forest_zero_term R fun h => hB (by simp [h])
  | succ n ih =>
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
    · rw [Finset.sum_eq_zero fun B _ => hz α B _ fun h => ?_, forest, Finset.sum_eq_zero, smul_zero]
      · intro B hB
        exact hz α B _ fun h => by simp [Finset.eq_empty_of_isEmpty B] at h
      · simp [Finset.eq_empty_of_isEmpty B] at h
    · rw [← Finset.sum_filter_add_sum_filter_not _ (fun B => x₀ ∈ B), hbase, add_comm,
        add_smul (n + 1) 1, one_smul]
      congr 1
      rw [← hbase (n + 1) α x₀, Finset.smul_sum]
      trans ∑ B ∈ Finset.univ.filter (fun B : Finset α => x₀ ∉ B),
        ∑ C ∈ Finset.univ.filter (fun C : Finset α => x₀ ∈ C ∧ Disjoint B C), forestPairTerm R n B C
      · refine Finset.sum_congr rfl fun B hB => ?_
        have hx := (Finset.mem_filter.mp hB).2
        have hf : (Finset.univ : Finset (Finset {a // a ∉ B})).filter
            (fun C' => (⟨x₀, hx⟩ : {a // a ∉ B}) ∈ C') =
            Finset.univ.filter (fun C' => (fun C : Finset α => x₀ ∈ C)
              (C'.map (Function.Embedding.subtype _))) :=
          Finset.filter_congr fun C' _ => by simp [hx]
        rw [← hbase n {a // a ∉ B} ⟨x₀, hx⟩, map_sum, map_sum, hf]
        exact sum_finset_subtype B (fun C => x₀ ∈ C) _
      · rw [Finset.sum_comm' (t' := Finset.univ.filter fun C : Finset α => x₀ ∈ C)
          (s' := fun C => Finset.univ.filter fun B : Finset α => True ∧ Disjoint C B) fun B C => ?_]
        · refine Finset.sum_congr rfl fun C _ => ?_
          rw [← map_nsmul, ← map_nsmul, ← ih {a // a ∉ C}, map_sum, map_sum,
            ← Finset.filter_true (s := (Finset.univ : Finset (Finset {a // a ∉ C})))]
          refine Eq.trans (Finset.sum_congr rfl fun B hB => ?_)
            (sum_finset_subtype C (fun _ => True) _).symm
          exact forestPairTerm_comm R n (Finset.mem_filter.mp hB).2.2.symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h.2.2.symm, h.2.1⟩, fun h =>
            ⟨fun hx => Finset.disjoint_left.mp h.1 h.2 hx, h.2, h.1.symm⟩⟩

/-- The disjoint union of the elements `T` on the legs of each colour. -/
def colouredTrees {n : ℕ} {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α] (c : α → Fin n) :
    Space R α :=
  Space.relabelLegs R (Equiv.sigmaFiberEquiv c)
    (unionFamily R n (fun i => {a // c a = i}) fun i => treeOn R {a // c a = i})

/-- A colouring with `n + 1` colours is the set of the legs of the first colour and a colouring of
the others. -/
theorem colouredTrees_succ {n : ℕ} {α : Type} [Fintype α] [LinearOrder α] [DecidableEq α]
    (B : Finset α) (c : {a // a ∉ B} → Fin n) :
    colouredTrees R (fun a => if h : a ∈ B then (0 : Fin (n + 1)) else (c ⟨a, h⟩).succ) =
      Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (colouredTrees R c)) := by
  set d : α → Fin (n + 1) := fun a => if h : a ∈ B then 0 else (c ⟨a, h⟩).succ with hd
  have h0 : ∀ a, a ∈ B ↔ d a = 0 := fun a => by
    by_cases h : a ∈ B <;> simp [hd, h, Fin.succ_ne_zero]
  have hs : ∀ i a, d a = i.succ ↔ ∃ h : a ∉ B, c ⟨a, h⟩ = i := fun i a => by
    by_cases h : a ∈ B <;> simp [hd, h, (Fin.succ_ne_zero i).symm]
  have ht : (fun i : Fin n => treeOn R {a // d a = i.succ}) = fun i =>
      Space.relabelLegs R (subSubIso (q := fun b => c b = i) (hs i)).symm.toEquiv
        (treeOn R {b // c b = i}) :=
    funext fun i => (relabelLegs_treeOn R _).symm
  rw [colouredTrees, colouredTrees, unionFamily, ht, unionFamily_relabelLegs,
    ← relabelLegs_treeOn R (subtypeIso (OrderIso.refl α) (p := (· ∈ B)) (q := (d · = 0)) h0),
    Space.union_relabelLegs,
    relabelLegs_relabelLegs, relabelLegs_relabelLegs, Space.union_relabelLegs_right,
    relabelLegs_relabelLegs]
  congr 2
  ext x
  rcases x with b | ⟨i, b⟩ <;> rfl

/-- **The element `T_m^n` is the sum of all configurations** of a disjoint union of `n` trees `T`
with at least two legs each.  The trees are numbered here, so that each configuration occurs `n!`
times. -/
theorem factorial_smul_forest (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    n.factorial • forest R n α =
      ∑ c : α → Fin n with ∀ i, 2 ≤ Fintype.card {a // c a = i}, colouredTrees R c := by
  have hne : ∀ c ∈ (Finset.univ : Finset (α → Fin n)), colouredTrees R c ≠ 0 →
      ∀ i, 2 ≤ Fintype.card {a // c a = i} := fun c _ hc i => by
    by_contra h
    exact hc (by
      rw [colouredTrees, unionFamily_eq_zero R (i := i) (treeOn_of_card_lt_two R h), map_zero])
  rw [Finset.sum_filter_of_ne hne]
  clear hne
  induction n generalizing α with
  | zero =>
    rw [Nat.factorial_zero, one_smul, forest]
    by_cases h : Fintype.card α = 0
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h
      rw [dif_pos h, Fintype.sum_unique, colouredTrees, unionFamily, Space.relabelLegs_cls]
      congr 1
      apply Diagram.ext
      intro y
      rcases y with ⟨v, _⟩ | l
      · exact v.elim0
      · exact isEmptyElim l
    · have : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
      have : IsEmpty (α → Fin 0) := ⟨fun c => (c (Classical.arbitrary α)).elim0⟩
      rw [dif_neg h, Fintype.sum_empty]
  | succ n ih =>
    rw [Nat.factorial_succ, mul_comm, mul_smul, ← sum_union_treeOn_forest, Finset.smul_sum]
    have hB : ∀ B : Finset α, n.factorial • Space.relabelLegs R (Equiv.sumCompl (· ∈ B))
        (Space.union R (treeOn R {a // a ∈ B}) (forest R n {a // a ∉ B})) =
        ∑ c : {a // a ∉ B} → Fin n,
          colouredTrees R (fun a => if h : a ∈ B then (0 : Fin (n + 1)) else (c ⟨a, h⟩).succ) :=
      fun B => by
        rw [← map_nsmul, ← map_nsmul, ih, map_sum, map_sum]
        exact Finset.sum_congr rfl fun c _ => (colouredTrees_succ R B c).symm
    rw [Finset.sum_congr rfl fun B _ => hB B, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ a => if h : a ∈ x.1 then 0 else (x.2 ⟨a, h⟩).succ)
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ hxy => ?_) (fun c _ => ?_) fun _ _ => rfl
    · obtain ⟨B, c⟩ := x
      obtain ⟨B', c'⟩ := y
      obtain rfl : B = B' := by
        ext a
        have := congrFun hxy a
        by_cases h : a ∈ B <;> by_cases h' : a ∈ B' <;>
          simp [h, h', Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] at this ⊢
      refine congrArg (Sigma.mk B) (funext fun a => ?_)
      have := congrFun hxy a
      simpa [a.2] using this
    · refine ⟨⟨Finset.univ.filter fun a => c a = 0, fun a => (c a).pred fun h => a.2 (by simp [h])⟩,
        by simp, funext fun a => ?_⟩
      by_cases h : c a = 0 <;> simp [h]

end LMO

end
