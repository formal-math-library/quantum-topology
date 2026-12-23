/-
Commuting operators with zero squares and the basis they make.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Commuting operators with zero squares

Finitely many commuting operators with zero squares, whose common kernel is at most a line, make a
basis from every vector which their product does not kill.

## Main results

* `FurtherNotions.exists_operatorProducts`: the products over the finite sets.
* `FurtherNotions.linearIndependent_operatorProducts`, `FurtherNotions.mem_span_operatorProducts`: the
  basis.
-/

namespace FurtherNotions

variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq α]
  {X : α → Module.End k V} {P : Finset α → Module.End k V} {u : V}

/-- Commuting operators have products over finite sets. -/
theorem exists_operatorProducts (hX : ∀ a b, Commute (X a) (X b)) :
    ∃ P : Finset α → Module.End k V, P ∅ = 1 ∧ ∀ a s, a ∉ s → P (insert a s) = X a * P s :=
  ⟨fun s => s.noncommProd X fun _ _ _ _ _ => hX _ _, Finset.noncommProd_empty _ _,
    fun _ _ ha => Finset.noncommProd_insert_of_notMem _ _ _ _ ha⟩

section

variable (hsq : ∀ a, X a * X a = 0) (hP0 : P ∅ = 1)
  (hP : ∀ a s, a ∉ s → P (insert a s) = X a * P s)

include hsq hP in
/-- An operator after a product with it is zero. -/
theorem operator_mul_product {a : α} {s : Finset α} (ha : a ∈ s) : X a * P s = 0 := by
  rw [← Finset.insert_erase ha, hP _ _ (Finset.notMem_erase a s), ← mul_assoc, hsq, zero_mul]

include hP0 hP in
theorem product_mul_product {t s : Finset α} (h : Disjoint t s) : P t * P s = P (t ∪ s) := by
  induction t using Finset.induction_on with
  | empty => rw [hP0, one_mul, Finset.empty_union]
  | insert a t ha ih =>
    rw [Finset.disjoint_insert_left] at h
    rw [hP a t ha, mul_assoc, ih h.2, Finset.insert_union, hP a _ (by simp [ha, h.1])]

include hsq hP0 hP in
theorem product_mul_product_eq_zero (hX : ∀ a b, Commute (X a) (X b)) {t s : Finset α}
    (h : ¬Disjoint t s) : P t * P s = 0 := by
  obtain ⟨a, hat, has⟩ := Finset.not_disjoint_iff.1 h
  have hc : ∀ t : Finset α, Commute (X a) (P t) := fun t => by
    induction t using Finset.induction_on with
    | empty => rw [hP0]; exact Commute.one_right _
    | insert b t hb ih => rw [hP b t hb]; exact (hX a b).mul_right ih
  rw [← Finset.insert_erase hat, hP _ _ (Finset.notMem_erase a t), mul_assoc, ← mul_assoc,
    (hc _).eq, mul_assoc, operator_mul_product hsq hP has, mul_zero]

variable [Fintype α] (hX : ∀ a b, Commute (X a) (X b)) (hu : P Finset.univ u ≠ 0)

include hsq hP0 hP hX hu in
/-- **The products are linearly independent** on a vector which that of all operators does not
kill. -/
theorem linearIndependent_operatorProducts : LinearIndependent k fun s => P s u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  induction s using Finset.strongInduction with
  | H s ih =>
    have h := congrArg (P sᶜ) hg
    rw [map_sum, map_zero, Finset.sum_eq_single s] at h
    · rw [map_smul, ← Module.End.mul_apply, product_mul_product hP0 hP disjoint_compl_left,
        Finset.union_comm, Finset.union_compl] at h
      exact (smul_eq_zero.1 h).resolve_right hu
    · intro t _ hts
      by_cases hd : Disjoint sᶜ t
      · rw [ih t (lt_of_le_of_ne (by simpa using disjoint_compl_left_iff.1 hd) hts), zero_smul,
          map_zero]
      · rw [map_smul, ← Module.End.mul_apply, product_mul_product_eq_zero hsq hP0 hP hX hd,
          LinearMap.zero_apply, smul_zero]
    · simp

include hsq hP0 hP hX hu in
/-- **The products span the space** on that vector, if the common kernel of the operators is at most
a line. -/
theorem mem_span_operatorProducts {e : V} (hker : ∀ v, (∀ a, X a v = 0) → v ∈ Submodule.span k {e})
    (v : V) : v ∈ Submodule.span k (Set.range fun s => P s u) := by
  have key : ∀ (n : ℕ) (v : V), (∀ s : Finset α, s.card = n → P s v = 0) →
      v ∈ Submodule.span k (Set.range fun s => P s u) := by
    intro n
    induction n with
    | zero =>
      intro v h
      have := h ∅ rfl
      rw [hP0, Module.End.one_apply] at this
      rw [this]
      exact zero_mem _
    | succ n ih => 
      intro v h
      have htop : ∀ v, (∀ a, X a v = 0) → ∃ l : k, v = l • P Finset.univ u := fun v hv => by
        obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 (hker v hv)
        obtain ⟨l', hl'⟩ := Submodule.mem_span_singleton.1 (hker (P Finset.univ u) fun a => by
          rw [← Module.End.mul_apply, operator_mul_product hsq hP (Finset.mem_univ a),
            LinearMap.zero_apply])
        have h0 : l' ≠ 0 := fun h0 => hu (by rw [← hl', h0, zero_smul])
        exact ⟨l * l'⁻¹, by rw [← hl', smul_smul, inv_mul_cancel_right₀ h0, hl]⟩
      have hl : ∀ s : Finset α, ∃ l : k, s.card = n → P s v = l • P Finset.univ u := fun s => by
        by_cases hs : s.card = n
        · obtain ⟨l, hl⟩ := htop (P s v) fun a => by
            rw [← Module.End.mul_apply]
            by_cases ha : a ∈ s
            · rw [operator_mul_product hsq hP ha, LinearMap.zero_apply]
            · rw [← hP a s ha]
              exact h _ (by rw [Finset.card_insert_of_notMem ha, hs])
          exact ⟨l, fun _ => hl⟩
        · exact ⟨0, fun h => absurd h hs⟩
      choose l hl using hl
      have hsum : ∑ s ∈ Finset.univ.filter (fun s : Finset α => s.card = n), l s • P sᶜ u ∈
          Submodule.span k (Set.range fun s => P s u) :=
        Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      refine (Submodule.sub_mem_iff_left _ hsum).1 (ih _ fun t ht => ?_)
      rw [map_sub, map_sum, Finset.sum_eq_single t, hl t ht, map_smul, ← Module.End.mul_apply,
        product_mul_product hP0 hP disjoint_compl_right, Finset.union_compl, sub_self]
      · intro s hs hst
        rw [map_smul, ← Module.End.mul_apply, product_mul_product_eq_zero hsq hP0 hP hX,
          LinearMap.zero_apply, smul_zero]
        intro hd
        exact hst (Finset.eq_of_subset_of_card_le (by simpa using disjoint_compl_right_iff.1 hd)
          (by rw [ht, (Finset.mem_filter.1 hs).2])).symm
      · intro h
        exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)).elim
  exact key (Fintype.card α + 1) v fun s hs => absurd (Finset.card_le_univ s) (by omega)

end

end FurtherNotions
