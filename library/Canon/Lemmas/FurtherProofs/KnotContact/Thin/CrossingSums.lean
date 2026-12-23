/-
The numbers of a letter of thin knots from the sums over the crossings of all words.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Totals
import Mathlib.Data.List.ReduceOption

/-!
# Sums over crossings

The half turns with one letter change by a sum over the crossings of two strands when the half
circle moves once round the knot.  In a word where the two strands cross once, this sum is a single
number of a letter, and the half turns before it do not depend on the word behind it.  So the number
is the same for all resting strands.

## Main result

* `KnotContact.Thin.Blocks.exists_forall_eq`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Braid

variable {n : ℕ}

/-! ### Cycles -/

/-- A cycle of all elements with three given successive ones. -/
private theorem exists_sameCycle (x y z : Fin n) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    ∃ P : Equiv.Perm (Fin n), (∀ i j, P.SameCycle i j) ∧ P x = y ∧ P y = z := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE (Nat.le_add_left 3 n)) ![x, y, z]
    (Fin.castLE_injective _) fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  have hmem (i : Fin (n + 3)) : finRotate (n + 3) i ≠ i :=
    Equiv.Perm.mem_support.1 (support_finRotate ▸ Finset.mem_univ _)
  refine ⟨σ * finRotate (n + 3) * σ⁻¹, fun i j => Equiv.Perm.sameCycle_conj.2
    (isCycle_finRotate.sameCycle (hmem _) (hmem _)), ?_, ?_⟩
  · rw [← show σ 0 = x from hσ 0, ← show σ 1 = y from hσ 1]
    simp
  · rw [← show σ 1 = y from hσ 1, ← show σ 2 = z from hσ 2]
    simp
    rfl

private theorem exists_pairMap_eq (p q : OffDiag (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), pairMap σ p = q := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun b : Bool => bif b then p.1.1 else p.1.2)
    (fun b => bif b then q.1.1 else q.1.2) (by have := p.2; rintro (_ | _) (_ | _) h <;> grind)
    (by have := q.2; rintro (_ | _) (_ | _) h <;> grind)
  exact ⟨σ, Subtype.ext (Prod.ext (hσ true) (hσ false))⟩

private theorem pairMap_inv_mul {σ τ : Equiv.Perm (Fin n)} {p q : OffDiag (Fin n)}
    (h : pairMap τ p = pairMap σ q) : pairMap (σ⁻¹ * τ) p = q :=
  Subtype.ext (Prod.ext (σ.symm_apply_eq.2 (congrArg (·.1.1) h))
    (σ.symm_apply_eq.2 (congrArg (·.1.2) h)))

/-- There is one pair of places where the two strands of a knot can end in the opposite order, for
all places where the second one can begin. -/
private theorem exists_pairMap_eq_of_lt_iff (hn : 4 ≤ n) (b : Bool) : ∃ q : OffDiag (Fin n),
    (q.1.1 < q.1.2 ↔ b = false) ∧ ∀ p : OffDiag (Fin n), (p.1.1 < p.1.2 ↔ b = true) →
      ∃ P : Equiv.Perm (Fin n), (∀ i j, P.SameCycle i j) ∧ ∃ r : OffDiag (Fin n), r.1.2 = p.1.2 ∧
        (r.1.1 < r.1.2 ↔ b = true) ∧ pairMap P r = q := by
  let o : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  cases b with
  | false =>
    refine ⟨⟨(o, l), by grind⟩, by grind, fun ⟨(z, y), hne⟩ hp => ?_⟩
    by_cases h : y = o
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle i o l (by grind)
      exact ⟨P, hP, ⟨(i, o), by grind⟩, h.symm, by grind, Subtype.ext (Prod.ext h2 h3)⟩
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle y l o (by grind)
      exact ⟨P, hP, ⟨(l, y), by grind⟩, rfl, by grind, Subtype.ext (Prod.ext h3 h2)⟩
  | true =>
    refine ⟨⟨(l, o), by grind⟩, by grind, fun ⟨(z, y), hne⟩ hp => ?_⟩
    by_cases h : y = l
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle i l o (by grind)
      exact ⟨P, hP, ⟨(i, l), by grind⟩, h.symm, by grind, Subtype.ext (Prod.ext h2 h3)⟩
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle y o l (by grind)
      exact ⟨P, hP, ⟨(o, y), by grind⟩, rfl, by grind, Subtype.ext (Prod.ext h3 h2)⟩

/-- Two strands of a knot can end in the order in which they begin. -/
private theorem exists_lt_iff_lt (hn : 4 ≤ n) (b : Bool) (p : OffDiag (Fin n))
    (hp : p.1.1 < p.1.2 ↔ b = true) : ∃ P : Equiv.Perm (Fin n), (∀ i j, P.SameCycle i j) ∧
      ∃ r : OffDiag (Fin n), r.1.2 = p.1.2 ∧ (r.1.1 < r.1.2 ↔ b = true) ∧
        (P r.1.1 < P r.1.2 ↔ b = true) := by
  obtain ⟨⟨z, y⟩, hne⟩ := p
  cases b with
  | false =>
    let j : Fin n := ⟨n - 3, by omega⟩
    let i : Fin n := ⟨n - 2, by omega⟩
    let l : Fin n := ⟨n - 1, by omega⟩
    by_cases h : y = i
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle l i j (by grind)
      exact ⟨P, hP, ⟨(l, i), by grind⟩, h.symm, by grind, by grind⟩
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle y i l (by grind)
      exact ⟨P, hP, ⟨(i, y), by grind⟩, rfl, by grind, by grind⟩
  | true =>
    let o : Fin n := ⟨0, by omega⟩
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨2, by omega⟩
    by_cases h : y = i
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle o i j (by grind)
      exact ⟨P, hP, ⟨(o, i), by grind⟩, h.symm, by grind, by grind⟩
    · obtain ⟨P, hP, h2, h3⟩ := exists_sameCycle y i o (by grind)
      exact ⟨P, hP, ⟨(i, y), by grind⟩, rfl, by grind, by grind⟩

private theorem eq_of_forall_lt_iff (hn : 4 ≤ n) {G : Fin n → ℤ} (h : ∀ b : Bool, ∃ C,
    ∀ p : OffDiag (Fin n), (p.1.1 < p.1.2 ↔ b = true) → G p.1.2 = C) (i j : Fin n) : G i = G j := by
  obtain ⟨C, hC⟩ := h true
  obtain ⟨C', hC'⟩ := h false
  let o : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have h1 := hC ⟨(o, a), by grind⟩ (by grind)
  have h2 := hC' ⟨(c, a), by grind⟩ (by grind)
  have key (i : Fin n) : G i = C := by
    by_cases h : i = o
    · have := hC' ⟨(a, o), by grind⟩ (by grind)
      grind
    · exact hC ⟨(o, i), by grind⟩ (by grind)
  rw [key, key]

/-! ### The strands of a letter -/

private theorem adjSwap_outer (g : Fin (n - 1) × Bool) :
    BraidGroup.adjSwap n g.1 (outer g) = inner g := by
  obtain ⟨a, _ | _⟩ := g
  exacts [Equiv.swap_apply_right _ _, Equiv.swap_apply_left _ _]

private theorem adjSwap_inner (g : Fin (n - 1) × Bool) :
    BraidGroup.adjSwap n g.1 (inner g) = outer g := by
  obtain ⟨a, _ | _⟩ := g
  exacts [Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _]

private theorem outward_ne_inward (g : Fin (n - 1) × Bool) : outward g ≠ inward g := fun h =>
  outer_ne_inner g (congrArg (·.1.1) h)

private theorem pairMap_outward (g : Fin (n - 1) × Bool) :
    pairMap (BraidGroup.adjSwap n g.1) (outward g) = inward g :=
  Subtype.ext (Prod.ext (adjSwap_outer g) (adjSwap_inner g))

private theorem pairMap_inward (g : Fin (n - 1) × Bool) :
    pairMap (BraidGroup.adjSwap n g.1) (inward g) = outward g :=
  Subtype.ext (Prod.ext (adjSwap_inner g) (adjSwap_outer g))

private theorem outer_lt_inner (g : Fin (n - 1) × Bool) : outer g < inner g ↔ g.2 = true := by
  obtain ⟨a, _ | _⟩ := g
  · exact iff_of_false (Nat.lt_succ_self a.val).not_gt (by simp)
  · exact iff_of_true (Nat.lt_succ_self a.val) rfl

private theorem inner_lt_outer (g : Fin (n - 1) × Bool) : inner g < outer g ↔ g.2 = false := by
  have h1 := outer_ne_inner g
  have h2 := outer_lt_inner g
  grind

namespace Blocks

/-! ### Joining blocks -/

private theorem slot_cons (b : Option (Fin (n - 1) × Bool)) (β : Blocks n) (j : ℕ) :
    slot (b :: β) (j + 1) = β.slot j * b.elim 1 fun g => BraidGroup.adjSwap n g.1 := by
  cases b <;> rfl

private theorem slot_succ (β : Blocks n) {j : ℕ} {g : Fin (n - 1) × Bool}
    (h : β.getD j none = some g) : β.slot (j + 1) = BraidGroup.adjSwap n g.1 * β.slot j := by
  have h : β[j]? = some (some g) := by grind
  rw [slot, List.take_add_one, List.reduceOption_append, strandPerm_append, slot, h]
  rfl

private theorem slot_append (β γ : Blocks n) (j : ℕ) :
    slot (β ++ γ) (β.length + j) = γ.slot j * β.slot β.length := by
  rw [slot, List.take_length_add_append, List.reduceOption_append, strandPerm_append, slot, slot,
    List.take_length]

private theorem slot_append_of_le (β γ : Blocks n) {j : ℕ} (h : j ≤ β.length) :
    slot (β ++ γ) j = β.slot j := by
  rw [slot, List.take_append_of_le_length h, slot]

variable {x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ}

private theorem factor_append_of_le (β γ : Blocks n) (p : OffDiag (Fin n)) {j : ℕ}
    (h : j ≤ β.length) : factor (β ++ γ) x p j = β.factor x p j := by
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [List.getD_append _ _ _ _ (hk.trans_le h), slot_append_of_le _ _ (hk.le.trans h)]

private theorem factor_append (β γ : Blocks n) (p : OffDiag (Fin n)) (j : ℕ) :
    factor (β ++ γ) x p (β.length + j) = β.factor x p β.length *
      γ.factor (fun k => x (β.length + k)) (pairMap (β.slot β.length) p) j := by
  rw [factor, Finset.prod_range_add]
  refine congrArg₂ (· * ·) (factor_append_of_le β γ p le_rfl) (Finset.prod_congr rfl fun k _ => ?_)
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), slot_append, Nat.add_sub_cancel_left]
  rfl

private theorem isUnit_factor (hx : ∀ k g p, IsUnit (x k g p)) (β : Blocks n) (p : OffDiag (Fin n))
    (j : ℕ) : IsUnit (β.factor x p j) := by
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  cases β.getD k none with
  | none => exact isUnit_one
  | some g => exact hx k g _

/-- The strands of a cord that keep their order in a block do not cross there. -/
private theorem elim_eq_zero (β : Blocks n) {j : ℕ} (p : OffDiag (Fin n))
    (h : β.slot j p.1.1 < β.slot j p.1.2 ↔ β.slot (j + 1) p.1.1 < β.slot (j + 1) p.1.2) (c : ℤ)
    (F S : Fin (n - 1) × Bool → ℤ) : ((β.getD j none).elim 0 fun g => c *
      ((if pairMap (β.slot j) p = outward g then F g else 0) +
        if pairMap (β.slot j) p = inward g then S g else 0)) = 0 := by
  cases hg : β.getD j none with
  | none => rfl
  | some g =>
    have hne := outer_ne_inner g
    rw [slot_succ β hg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    have h1 (q : OffDiag (Fin n)) (hq : q = outward g ∨ q = inward g) :
        pairMap (β.slot j) p ≠ q := by
      rintro rfl
      obtain h1 | h1 := hq
      all_goals
        rw [show β.slot j p.1.1 = _ from congrArg (·.1.1) h1,
          show β.slot j p.1.2 = _ from congrArg (·.1.2) h1] at h
        simp only [outward, inward, adjSwap_outer, adjSwap_inner] at h
        grind
    simp [h1]

/-- The sum over the crossings of two strands that keep their order before and after the blocks
`γ`. -/
private theorem crossingSum_append (β γ δ : Blocks n)
    (F S : ℕ → Fin (n - 1) × Bool → Fin n → ℤ) (p : OffDiag (Fin n))
    (hβ : ∀ j, β.slot j p.1.1 < β.slot j p.1.2 ↔ p.1.1 < p.1.2) {q : OffDiag (Fin n)}
    (hq : pairMap (γ.slot γ.length * β.slot β.length) p = q)
    (hδ : ∀ j, δ.slot j q.1.1 < δ.slot j q.1.2 ↔ q.1.1 < q.1.2) :
    crossingSum (β ++ (γ ++ δ)) x F S p = β.factor x p β.length *
      γ.crossingSum (fun k => x (β.length + k)) (fun k g _ => F (β.length + k) g p.1.2)
        (fun k g _ => S (β.length + k) g (δ.slot δ.length q.1.1))
        (pairMap (β.slot β.length) p) := by
  subst hq
  rw [crossingSum, List.length_append, List.length_append, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_eq_zero, zero_add, add_eq_left.2, crossingSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), slot_append, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ hj, slot_append_of_le _ _ hj.le, factor_append,
      factor_append_of_le _ _ _ hj.le, slot_append, slot_append]
    cases γ.getD j none with
    | none => simp
    | some g => exact mul_assoc _ _ _
  · refine Finset.sum_eq_zero fun j _ => elim_eq_zero _ p ?_ _ _ _
    rw [add_assoc, add_assoc, slot_append, slot_append, slot_append, slot_append]
    exact (hδ j).trans (hδ (j + 1)).symm
  · intro j hj
    have hj := Finset.mem_range.1 hj
    refine elim_eq_zero _ p ?_ _ _ _
    rw [slot_append_of_le _ _ hj.le, slot_append_of_le _ _ hj, hβ, hβ]

/-! ### Words for permutations -/

private theorem sum_lt_sum_swap {R : Equiv.Perm (Fin (n + 1))} {i : Fin n}
    (hi : R i.succ < R i.castSucc) :
    ∑ k, k.val * (R k).val < ∑ k, k.val * (R (Equiv.swap i.castSucc i.succ k)).val := by
  have h := Fintype.sum_eq_add (f := fun k => (k.val : ℤ) *
    (R (Equiv.swap i.castSucc i.succ k)).val - k.val * (R k).val) i.castSucc i.succ
    i.castSucc_lt_succ.ne fun k hk => by rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2, sub_self]
  rw [Finset.sum_sub_distrib, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.val_succ,
    Fin.val_castSucc] at h
  rw [← Nat.cast_lt (α := ℤ)]
  push_cast at h ⊢
  have := Nat.cast_lt (α := ℤ).2 hi
  linarith

/-- Blocks for a permutation where two strands keep their order. -/
private theorem exists_slot_eq (m : ℕ) {R : Equiv.Perm (Fin (n + 1))} {u v : Fin (n + 1)}
    (huv : u < v) (hR : R u < R v) (hm : (n + 1) ^ 3 ≤ m + ∑ i, i.val * (R i).val) :
    ∃ β : Blocks (n + 1), β.length = m ∧ β.slot m = R ∧ ∀ j, β.slot j u < β.slot j v := by
  induction m generalizing R u v with
  | zero =>
    have h := Finset.sum_le_sum fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 (R i).2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    nlinarith
  | succ m ih =>
    by_cases hi : ∃ i : Fin n, R i.succ < R i.castSucc
    · obtain ⟨i, hi⟩ := hi
      let s := Equiv.swap i.castSucc i.succ
      have hs : s u < s v := by
        have h : u = i.castSucc → v ≠ i.succ := by
          rintro rfl rfl
          exact hi.not_gt hR
        have h1 := i.val_succ
        have h2 := i.val_castSucc
        simp only [s, Equiv.swap_apply_def]
        split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      obtain ⟨β, h1, h2, h3⟩ := @ih (R * s) (s u) (s v) hs (by simpa [s] using hR) (by
        have := sum_lt_sum_swap hi
        change _ ≤ m + ∑ k, k.val * (R (Equiv.swap i.castSucc i.succ k)).val
        omega)
      refine ⟨some (i, true) :: β, by simp [h1], ?_, fun j => ?_⟩
      · rw [slot_cons, h2]
        exact (mul_assoc _ _ _).trans (congrArg (R * ·) (Equiv.swap_mul_self _ _))
      · obtain _ | j := j
        · exact huv
        · rw [slot_cons]
          exact h3 j
    · have h (j : ℕ) : slot (List.replicate (m + 1) none : Blocks (n + 1)) j = 1 := by
        rw [slot, List.take_replicate, List.reduceOption_replicate_none, strandPerm_nil]
      refine ⟨List.replicate (m + 1) none, List.length_replicate, ?_, fun j => by rwa [h j]⟩
      rw [h]
      push Not at hi
      have hR : StrictMono R := Fin.strictMono_iff_lt_succ.2 fun i =>
        (hi i).lt_of_ne (R.injective.ne i.castSucc_lt_succ.ne)
      exact DFunLike.coe_injective ((strictMono_id.range_inj hR).1 (by simp))

/-- There are `m` blocks with the permutation `R`, the first and the last one are empty, and the
strands of the cord `p` keep their order up to their end `q`. -/
private structure IsWord (β : Blocks n) (m : ℕ) (R : Equiv.Perm (Fin n)) (p q : OffDiag (Fin n)) :
    Prop where
  length_eq : β.length = m
  pos : 0 < m
  slot_eq : β.slot m = R
  map_eq : pairMap R p = q
  first : β.getD 0 none = none
  last : β.getD (m - 1) none = none
  lt_iff : ∀ j, β.slot j p.1.1 < β.slot j p.1.2 ↔ p.1.1 < p.1.2

private theorem exists_isWord {R : Equiv.Perm (Fin n)} {p q : OffDiag (Fin n)}
    (hq : pairMap R p = q) (h : p.1.1 < p.1.2 ↔ q.1.1 < q.1.2) {m : ℕ} (hm : n ^ 3 + 2 ≤ m) :
    ∃ β : Blocks n, β.IsWord m R p q := by
  subst hq
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨β, h1, h2, h3⟩ : ∃ β : Blocks n, β.length = m ∧ β.slot m = R ∧
      ∀ j, β.slot j p.1.1 < β.slot j p.1.2 ↔ p.1.1 < p.1.2 := by
    obtain _ | n := n
    · exact p.1.1.elim0
    have hm : (n + 1) ^ 3 ≤ m + ∑ i, i.val * (R i).val := by omega
    obtain hp | hp := lt_or_gt_of_ne p.2
    · obtain ⟨β, h1, h2, h3⟩ := exists_slot_eq m hp (h.1 hp) hm
      exact ⟨β, h1, h2, fun j => iff_of_true (h3 j) hp⟩
    · obtain ⟨β, h1, h2, h3⟩ := exists_slot_eq m hp ((R.injective.ne p.2).lt_or_gt.resolve_left
        fun h' => hp.not_gt (h.2 h')) hm
      exact ⟨β, h1, h2, fun j => iff_of_false (h3 j).not_gt hp.not_gt⟩
  have h4 (j : ℕ) : slot (none :: (β ++ [none])) (j + 1) = β.slot j := by
    have h5 : ([none].take (j - β.length) : Blocks n).reduceOption = [] := by
      cases j - β.length <;> simp
    rw [slot_cons, slot, List.take_append, List.reduceOption_append, h5, List.append_nil]
    rfl
  refine ⟨none :: (β ++ [none]), by simp [h1], by omega, ?_, rfl, rfl, by simp [← h1], fun j => ?_⟩
  · rw [h4, ← h2, slot, slot, List.take_of_length_le (by omega), List.take_of_length_le h1.le]
  · obtain _ | j := j
    · rfl
    · rw [h4, h3]

/-! ### Words with one crossing or two -/

section Sums

variable {M : ℕ} {F S : ℕ → Fin (n - 1) × Bool → Fin n → ℤ} {α β : Fin n → Fin n → ℤ} {N : ℤ}
  (hx : ∀ k g p, IsUnit (x k g p)) (hα : ∀ i j, j < i → α i j = 0) (hβ : ∀ i j, i < j → β i j = 0)
  (hN : N ≠ 0) (H : ∀ w : Blocks n, w.IsClosed M → ∀ p : OffDiag (Fin n),
    let p' := pairMap (w.slot M) p
    α p.1.1 p.1.2 + N * w.crossingSum x F S p = w.factor x p M * α p'.1.1 p'.1.2 ∧
      β p.1.1 p.1.2 + N * w.crossingSum x F S p = w.factor x p M * β p'.1.1 p'.1.2)

include hx hα hβ hN H

private theorem IsWord.crossingSum_eq {a b c : Blocks n} {k m : ℕ} {P R W : Equiv.Perm (Fin n)}
    {p q r p' : OffDiag (Fin n)} (ha : a.IsWord k R p q) (hb : pairMap (b.slot b.length) q = r)
    (hc : c.IsWord m W r p') (hM : k + (b.length + m) = M) (hP : ∀ i j, P.SameCycle i j)
    (hPR : W * (b.slot b.length * R) = P) :
    let e := b.crossingSum (fun j => x (k + j)) (fun j g _ => F (k + j) g p.1.2)
      (fun j g _ => S (k + j) g p'.1.1) q
    ((p.1.1 < p.1.2 ↔ p'.1.1 < p'.1.2) → e = 0) ∧ (¬(p.1.1 < p.1.2 ↔ p'.1.1 < p'.1.2) →
      N * e = factor (b ++ c) (fun j => x (k + j)) q (b.length + m) *
          (α p'.1.1 p'.1.2 + β p'.1.1 p'.1.2) ∧
        N * e = -(a.factor x p k * (α p.1.1 p.1.2 + β p.1.1 p.1.2))) := by
  subst hPR hb
  obtain rfl := ha.map_eq
  intro e
  have hslot : slot (a ++ (b ++ c)) M = W * (b.slot b.length * R) := by
    rw [← hM, ← ha.length_eq, slot_append, slot_append, hc.slot_eq, ha.length_eq, ha.slot_eq,
      mul_assoc]
  have hw : IsClosed M (a ++ (b ++ c)) := by
    refine ⟨by simp [ha.length_eq, hc.length_eq, hM], ?_, ?_, hslot ▸ hP⟩
    · rw [List.getD_append _ _ _ _ (ha.length_eq ▸ ha.pos), ha.first]
    · have := hc.pos
      rw [show M - 1 = a.length + (b.length + (m - 1)) by have := ha.length_eq; omega,
        List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hc.last]
  have h3 : crossingSum (a ++ (b ++ c)) x F S p = a.factor x p k * e := by
    rw [crossingSum_append a b c F S p ha.lt_iff (by rw [ha.length_eq, ha.slot_eq]; rfl) hc.lt_iff,
      ha.length_eq, ha.slot_eq, hc.length_eq, hc.slot_eq]
    simp only [e, ← hc.map_eq]
    rfl
  have h4 : factor (a ++ (b ++ c)) x p M =
      a.factor x p k * factor (b ++ c) (fun j => x (k + j)) (pairMap R p) (b.length + m) := by
    rw [← hM, ← ha.length_eq, factor_append, ha.length_eq, ha.slot_eq]
  obtain ⟨h1, h2⟩ := H _ hw p
  rw [h3, h4, hslot, show pairMap (W * (b.slot b.length * R)) p = p' from hc.map_eq] at h1 h2
  have h6 := Int.isUnit_mul_self (isUnit_factor hx a p k)
  generalize a.factor x p k = f at h1 h2 h6 ⊢
  generalize factor (b ++ c) (fun j => x (k + j)) (pairMap R p) (b.length + m) = f' at h1 h2 ⊢
  have e1 : N * e = f' * α p'.1.1 p'.1.2 - f * α p.1.1 p.1.2 := by
    linear_combination f * h1 - (N * e - f' * α p'.1.1 p'.1.2) * h6
  have e2 : N * e = f' * β p'.1.1 p'.1.2 - f * β p.1.1 p.1.2 := by
    linear_combination f * h2 - (N * e - f' * β p'.1.1 p'.1.2) * h6
  obtain hp | hp := lt_or_gt_of_ne p.2 <;> obtain hp' | hp' := lt_or_gt_of_ne p'.2
  · rw [hβ _ _ hp, hβ _ _ hp'] at e2
    exact ⟨fun _ => by simpa [hN] using e2, fun h => absurd (iff_of_true hp hp') h⟩
  · rw [hβ _ _ hp] at e2 ⊢
    rw [hα _ _ hp'] at e1 ⊢
    exact ⟨fun h => absurd (h.1 hp) hp'.not_gt, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [hα _ _ hp] at e1 ⊢
    rw [hβ _ _ hp'] at e2 ⊢
    exact ⟨fun h => absurd (h.2 hp') hp.not_gt, fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [hα _ _ hp, hα _ _ hp'] at e1
    exact ⟨fun _ => by simpa [hN] using e1, fun h => absurd (iff_of_false hp.not_gt hp'.not_gt) h⟩

/-- The same for given blocks `c` behind the crossings. -/
private theorem IsWord.crossingSum_eq_right {b c : Blocks n} {k m : ℕ} {P W : Equiv.Perm (Fin n)}
    {p q r p' : OffDiag (Fin n)} (hc : c.IsWord m W r p') (hb : pairMap (b.slot b.length) q = r)
    (hM : k + (b.length + m) = M) (hP : ∀ i j, P.SameCycle i j) (hp : pairMap P p = p')
    (hpq : p.1.1 < p.1.2 ↔ q.1.1 < q.1.2) (hk : n ^ 3 + 2 ≤ k) :
    let e := b.crossingSum (fun j => x (k + j)) (fun j g _ => F (k + j) g p.1.2)
      (fun j g _ => S (k + j) g p'.1.1) q
    ((p.1.1 < p.1.2 ↔ p'.1.1 < p'.1.2) → e = 0) ∧ (¬(p.1.1 < p.1.2 ↔ p'.1.1 < p'.1.2) →
      N * e = factor (b ++ c) (fun j => x (k + j)) q (b.length + m) *
        (α p'.1.1 p'.1.2 + β p'.1.1 p'.1.2)) := by
  obtain ⟨a, ha⟩ := exists_isWord (pairMap_inv_mul (σ := W * b.slot b.length) (τ := P) (q := q)
    (by rw [hp, ← hc.map_eq, ← hb]; rfl)) hpq hk
  have h := ha.crossingSum_eq hx hα hβ hN H (F := F) (S := S) hb hc hM hP (by group)
  exact ⟨h.1, fun h' => (h.2 h').1⟩

/-- The crossings from the outer strand to the inner one. -/
private theorem exists_forall_finish (hn : 4 ≤ n) {k m : ℕ} (hk : n ^ 3 + 2 ≤ k)
    (hm : n ^ 3 + 2 ≤ m) (hM : k + (1 + m) = M) (g : Fin (n - 1) × Bool) :
    ∃ C, ∀ p : OffDiag (Fin n), (p.1.1 < p.1.2 ↔ g.2 = true) → F k g p.1.2 = C := by
  obtain ⟨p', hp', hp⟩ := exists_pairMap_eq_of_lt_iff hn g.2
  obtain ⟨W, hW⟩ := exists_pairMap_eq (inward g) p'
  obtain ⟨c, hc⟩ := exists_isWord hW ((inner_lt_outer g).trans hp'.symm) hm
  refine ⟨factor (some g :: c) (fun j => x (k + j)) (outward g) (1 + m) *
    (α p'.1.1 p'.1.2 + β p'.1.1 p'.1.2) / N, fun p h => Int.eq_ediv_of_mul_eq_right hN ?_⟩
  obtain ⟨P, hP, r, hr, hr1, h2⟩ := hp p h
  rw [← hr]
  refine Eq.trans ?_ ((hc.crossingSum_eq_right hx hα hβ hN H (F := F) (S := S) (b := [some g])
    (pairMap_outward g) hM hP h2 (hr1.trans (outer_lt_inner g).symm) hk).2 (by grind))
  simp [crossingSum, factor, slot, pairMap, outward_ne_inward g]

/-- The crossings from the inner strand to the outer one. -/
private theorem exists_forall_start (hn : 4 ≤ n) {k m : ℕ} (hk : n ^ 3 + 2 ≤ k)
    (hm : n ^ 3 + 2 ≤ m) (hM : k + (1 + m) = M) (g : Fin (n - 1) × Bool) :
    ∃ C, ∀ p : OffDiag (Fin n), (p.1.1 < p.1.2 ↔ g.2 = false) → S k g p.1.2 = C := by
  obtain ⟨p', hp', hp⟩ := exists_pairMap_eq_of_lt_iff hn !g.2
  obtain ⟨R, hR⟩ := exists_pairMap_eq ⟨(p'.1.2, p'.1.1), p'.2.symm⟩ (inward g)
  obtain ⟨a, ha⟩ := exists_isWord hR (Iff.trans (by grind) (inner_lt_outer g).symm) hk
  refine ⟨-(a.factor x ⟨(p'.1.2, p'.1.1), p'.2.symm⟩ k * (α p'.1.2 p'.1.1 + β p'.1.2 p'.1.1)) / N,
    fun p h => Int.eq_ediv_of_mul_eq_right hN ?_⟩
  obtain ⟨P, hP, r, hr, hr1, rfl⟩ := hp p (by grind)
  let s := BraidGroup.adjSwap n g.1
  obtain ⟨c, hc⟩ := exists_isWord (pairMap_inv_mul (σ := s * R * P) (τ := 1) (p := outward g)
    (q := ⟨(r.1.2, r.1.1), r.2.symm⟩) (by rw [← pairMap_inward, ← hR]; rfl))
    ((outer_lt_inner g).trans (by grind)) hm
  rw [← hr]
  refine Eq.trans ?_ ((ha.crossingSum_eq hx hα hβ hN H (F := F) (S := S) (b := [some g])
    (pairMap_inward g) hc hM (fun i j => (hP i j).inv)
    (show (s * R * P)⁻¹ * 1 * (s * R) = P⁻¹ by group)).2 (by grind)).2
  simp [crossingSum, factor, slot, pairMap, (outward_ne_inward g).symm]

/-- Two strands that cross in a letter and again in its inverse. -/
private theorem add_eq_zero (hn : 4 ≤ n) {k m : ℕ} (hk : n ^ 3 + 2 ≤ k) (hm : n ^ 3 + 2 ≤ m)
    (hM : k + (2 + m) = M) (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n))
    (hp : p.1.1 < p.1.2 ↔ g.2 = true) :
    F k g p.1.2 + x k g (outward g) * F (k + 1) (g.1, !g.2) p.1.2 = 0 ∧
      S k g p.1.2 + x k g (inward g) * S (k + 1) (g.1, !g.2) p.1.2 = 0 := by
  obtain ⟨P, hP, r, hr, hr1, hr2⟩ := exists_lt_iff_lt hn g.2 p hp
  let b : Blocks n := [some g, some (g.1, !g.2)]
  have h0 (q : OffDiag (Fin n)) : pairMap (b.slot 0) q = q := rfl
  have h1 : pairMap (b.slot 1) (outward g) = inward g := pairMap_outward g
  have h1' : pairMap (b.slot 1) (inward g) = outward g := pairMap_inward g
  have h2 (q : OffDiag (Fin n)) : pairMap (b.slot 2) q = q := by
    rw [show b.slot 2 = 1 from Equiv.swap_mul_self _ _]
    rfl
  have h3 := outward_ne_inward g
  have h4 : outward (g.1, !g.2) = inward g := by obtain ⟨_, _ | _⟩ := g <;> rfl
  have h5 : inward (g.1, !g.2) = outward g := by obtain ⟨_, _ | _⟩ := g <;> rfl
  rw [← hr]
  constructor
  · obtain ⟨W, hW⟩ := exists_pairMap_eq (outward g) (pairMap P r)
    obtain ⟨c, hc⟩ := exists_isWord hW ((outer_lt_inner g).trans hr2.symm) hm
    refine Eq.trans ?_ ((hc.crossingSum_eq_right hx hα hβ hN H (F := F) (S := S) (b := b) (h2 _) hM
      hP rfl (hr1.trans (outer_lt_inner g).symm) hk).1 (hr1.trans hr2.symm))
    simp [crossingSum, factor, Finset.sum_range_succ, h0, h1, h3, h3.symm, h4, h5, b]
  · have hne := P.injective.ne r.2
    obtain ⟨W, hW⟩ := exists_pairMap_eq (inward g) ⟨(r.1.2, r.1.1), r.2.symm⟩
    obtain ⟨c, hc⟩ := exists_isWord hW ((inner_lt_outer g).trans (by grind)) hm
    refine Eq.trans ?_ ((hc.crossingSum_eq_right hx hα hβ hN H (F := F) (S := S) (b := b) (h2 _) hM
      (fun i j => (hP i j).inv) (p := ⟨(P r.1.2, P r.1.1), hne.symm⟩) (by simp [pairMap])
      (Iff.trans (by grind) (inner_lt_outer g).symm) hk).1 (by grind))
    simp [crossingSum, factor, Finset.sum_range_succ, h0, h1', h3, h3.symm, h4, h5, b]

end Sums

/-- **The totals of a letter do not depend on the resting strand.**  In the blocks with enough room
before and after them, the sums over the crossings of all knots determine the numbers of a letter.
-/
theorem exists_forall_eq (hn : 4 ≤ n) : ∃ K : ℕ, ∀ {M : ℕ}
    {x : ℕ → Fin (n - 1) × Bool → OffDiag (Fin n) → ℤ} (_ : ∀ k g p, IsUnit (x k g p))
    {F S : ℕ → Fin (n - 1) × Bool → Fin n → ℤ} {α β : Fin n → Fin n → ℤ}
    (_ : ∀ i j, j < i → α i j = 0) (_ : ∀ i j, i < j → β i j = 0) {N : ℤ} (_ : N ≠ 0)
    (_ : ∀ w : Blocks n, w.IsClosed M → ∀ p : OffDiag (Fin n),
      let p' := pairMap (w.slot M) p
      α p.1.1 p.1.2 + N * w.crossingSum x F S p = w.factor x p M * α p'.1.1 p'.1.2 ∧
        β p.1.1 p.1.2 + N * w.crossingSum x F S p = w.factor x p M * β p'.1.1 p'.1.2)
    {k : ℕ} (_ : K ≤ k) (_ : k + K < M) (g : Fin (n - 1) × Bool) (i j : Fin n),
    F k g i = F k g j ∧ S k g i = S k g j := by
  refine ⟨n ^ 3 + 4, fun {M x} hx {F S α β} hα hβ {N} hN H {k} hk hM g i j => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = k + (1 + (m + 1)) := ⟨M - k - 2, by omega⟩
  constructor
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    obtain ⟨C, hC⟩ := exists_forall_finish hx hα hβ hN H hn (k := k) (m := m + 2) (by omega)
      (by omega) (by omega) (g.1, !g.2)
    refine eq_of_forall_lt_iff hn (fun b => ?_) i j
    by_cases hb : b = g.2
    · subst hb
      exact exists_forall_finish hx hα hβ hN H hn (by omega) (by omega) rfl g
    · let y := x k (g.1, !g.2) (outward (g.1, !g.2))
      refine ⟨-(y * C), fun p hp => ?_⟩
      have h := (add_eq_zero hx hα hβ hN H hn (k := k) (m := m + 1) (by omega) (by omega) (by omega)
        (g.1, !g.2) p (by grind)).1
      rw [hC p (by grind), Bool.not_not] at h
      linear_combination y * h - F (k + 1) g p.1.2 * Int.isUnit_mul_self (hx k _ _)
  · obtain ⟨C, hC⟩ := exists_forall_start hx hα hβ hN H hn (k := k + 1) (m := m) (by omega)
      (by omega) (by omega) (g.1, !g.2)
    refine eq_of_forall_lt_iff hn (fun b => ?_) i j
    by_cases hb : b = g.2
    · refine ⟨-(x k g (inward g) * C), fun p hp => ?_⟩
      have h := (add_eq_zero hx hα hβ hN H hn (k := k) (m := m) (by omega) (by omega) (by omega) g p
        (by grind)).2
      rw [hC p (by grind)] at h
      linarith
    · obtain ⟨C, hC⟩ := exists_forall_start hx hα hβ hN H hn (by omega) (by omega) rfl g
      exact ⟨C, fun p hp => hC p (by grind)⟩

end Blocks

end KnotContact.Thin

end
