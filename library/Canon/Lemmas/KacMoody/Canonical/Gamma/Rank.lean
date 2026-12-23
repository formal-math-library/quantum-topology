import Canon.Lemmas.KacMoody.Canonical.Gamma.Orientation

/-!
# Ranks on an orientation of a graph of finite type

In every nonempty set of vertices of an orientation of a graph of finite type some vertex has no
arrow to another vertex of the set, for otherwise the sum of the simple roots of the set would
have norm at most zero.  Hence there is a rank function that increases along the arrows.

## Main results

* `KLRAlgebra.exists_rank_of_isFiniteType`: the rank function.
-/

universe u

namespace KLRAlgebra

variable {I : Type u} [Fintype I] (D : Digraph I) [hD : Fact (D.toSimpleGraphStrict = ⊥)]

/-- An orientation of a graph of finite type has a rank function: a natural number for each
vertex that increases along every arrow between two different vertices. -/
theorem exists_rank_of_isFiniteType
    (h : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) :
    ∃ r : I → ℕ, ∀ i j, i ≠ j → D.Adj i j → r i < r j := by
  classical
  have hnot : ∀ i j, i ≠ j → D.Adj i j → ¬ D.Adj j i := fun i j hij h1 h2 => by
    have h' : D.toSimpleGraphStrict.Adj i j := ⟨hij, h1, h2⟩
    rw [hD.out] at h'
    exact h'
  -- a set without a sink has at least twice as many pairs of neighbours as vertices
  have hsink : ∀ S : Finset I, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D.Adj x y := by
    intro S hS
    by_contra hc
    push Not at hc
    have hdeg : ∀ x ∈ S, (S.filter fun y => D.toSimpleGraphInclusive.Adj x y).card =
        (S.filter fun y => x ≠ y ∧ D.Adj x y).card +
          (S.filter fun y => x ≠ y ∧ D.Adj y x).card := by
      intro x _
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2
        fun y _ h1 h2 => hnot x y h1.1 h1.2 h2.2), ← Finset.filter_or]
      refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
      unfold Digraph.toSimpleGraphInclusive
      rw [SimpleGraph.fromRel_adj, and_or_left]
    have hswap : ∑ x ∈ S, (S.filter fun y => x ≠ y ∧ D.Adj y x).card =
        ∑ x ∈ S, (S.filter fun y => x ≠ y ∧ D.Adj x y).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        if_congr (by rw [ne_comm]) rfl rfl
    have hout : ∀ x ∈ S, 1 ≤ (S.filter fun y => x ≠ y ∧ D.Adj x y).card := fun x hx => by
      obtain ⟨y, hy, hxy, hD'⟩ := hc x hx
      exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hxy, hD'⟩⟩
    have h1 := sum_card_adj_lt_of_isFiniteType _ h hS
    have h2 := S.card_nsmul_le_sum _ 1 hout
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, hswap] at h1
    rw [smul_eq_mul, mul_one] at h2
    omega
  suffices H : ∀ S : Finset I, ∃ r : I → ℕ,
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → D.Adj i j → r i < r j by
    obtain ⟨r, hr⟩ := H Finset.univ
    exact ⟨r, fun i j => hr i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    obtain ⟨x, hx, hxout⟩ := hsink S hS
    obtain ⟨r, hr⟩ := ih _ (Finset.erase_ssubset hx)
    refine ⟨Function.update r x ((S.erase x).sup r + 1), fun i hi j hj hij hij' => ?_⟩
    have hix : i ≠ x := fun e => hxout j hj (e ▸ hij) (e ▸ hij')
    have hi' := Finset.mem_erase.2 ⟨hix, hi⟩
    rw [Function.update_of_ne hix]
    by_cases hjx : j = x
    · subst hjx
      rw [Function.update_self]
      exact Nat.lt_succ_of_le (Finset.le_sup hi')
    · rw [Function.update_of_ne hjx]
      exact hr i hi' j (Finset.mem_erase.2 ⟨hjx, hj⟩) hij hij'

end KLRAlgebra
