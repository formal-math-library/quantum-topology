/-
Vertex bases for a triangle followed by expansions.
-/
import Canon.Lemmas.Greene.BergeList.LargeFamilies
import Canon.Lemmas.Greene.JustRight
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The family of Proposition 6.2(3)

Norm three at the index `3`, a triangle closed at the index `m`, then expansions: the vector of
index `m` plus those of the indices `1` and `2` joins the two branches, and the parameters are of
type II.

## Main statements

* `Greene.IsJustRightUpTo.hasBergeBasis_of_isTriangleShape₃`.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- The vector that replaces the one of index `m`. -/
def triangleJoin (m : ℕ) : Fin (n + 1) → ℤ := seg 1 m - unit m + (unit 0 - unit 2)

/-- The basis with which the expansions of Proposition 6.2(3) start. -/
theorem isAugmented_triangle {a : ℕ} (han : a + 4 ≤ n) :
    IsAugmented (n := n) (a + 4) (a + 3) 1 (-1) [] ((stepRun 4 a).reverse.map (-·))
      [triangleJoin (a + 4), -stepVec 2, -stepVec 1] [-(seg 1 3 - unit 3)] [(a : ℤ) + 3] [2] := by
  refine ⟨by omega, by omega, han, one_mul 1, by norm_num, ?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_,
    ?_⟩
  · refine ((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals try simp only [triangleJoin]
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · have h : IsChainList ((seg (a + 3) (a + 4 + 1) : Fin (n + 1) → ℤ) ::
        ((stepRun 4 a).reverse ++ [seg 1 3 - unit 3])) := by
      refine (isChainList_reverse_stepRun_append (by omega) (by omega) (isChainList_singleton _)
        ?_ ?_ ?_).cons ?_ ?_
      all_goals
        simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
          List.forall_mem_cons, forall_mem_head?_reverse_stepRun_append,
          forall_mem_tail_reverse_stepRun_append, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true]
      all_goals and_intros
      all_goals intros
      all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
    simpa using h.map_neg
  · simp only [List.nil_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, triangleJoin]
    and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]
    and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · refine ⟨triangleJoin (a + 4), [-stepVec 2, -stepVec 1], rfl, ?_, ?_⟩
    all_goals
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, triangleJoin]
    all_goals and_intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.nil_append, List.forall_mem_cons, List.forall_mem_map, List.mem_reverse,
      forall_mem_stepRun, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      triangleJoin]
    and_intros
    all_goals intros
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.nil_append, List.forall_mem_map, List.mem_reverse, forall_mem_stepRun]
    intros
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, norms_map_neg, norms_reverse,
      norms_stepRun (by omega) (by omega), List.reverse_replicate,
      show ((a + 4 + 1 - (a + 3) : ℕ) : ℤ) = 2 by omega, List.cons_append]
    have := isComplementary_singleton_replicate (a + 1)
    rw [List.replicate_succ'] at this
    rwa [show (((a + 1 : ℕ) : ℤ) + 2) = (a : ℤ) + 3 by omega] at this

/-- The two branches join to a chain with parameters of type II. -/
theorem join_triangle {a k : ℕ} {ε δ : ℤ} {P Q E F : List (Fin (n + 1) → ℤ)} {α β : List ℤ}
    (hmn : a + 4 ≤ n) (hA : IsAugmented n k ε δ P Q E F α β)
    (hends : (E = [triangleJoin (a + 4), -stepVec 2, -stepVec 1] ∧ F = [-(seg 1 3 - unit 3)] ∧
        α = [(a : ℤ) + 3] ∧ β = [2]) ∨
      (E = [-(seg 1 3 - unit 3)] ∧ F = [triangleJoin (a + 4), -stepVec 2, -stepVec 1] ∧
        α = [2] ∧ β = [(a : ℤ) + 3])) :
    E ≠ [] ∧ F ≠ [] ∧ IsChainList (E ++ F.reverse) ∧
      (∀ z ∈ norms (E ++ F), 2 ≤ z) ∧
      (IsBergeParameter (num (norms (P ++ E ++ (Q ++ F).reverse)))
          (weightSum [] (decoration (P ++ E ++ (Q ++ F).reverse))) ∨
        IsBergeParameter (num (norms (P ++ E ++ (Q ++ F).reverse)))
          (-weightSum [] (decoration (P ++ E ++ (Q ++ F).reverse)))) := by
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration Q.reverse) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => hA.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx =>
        hA.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
  have hbase : IsChainList ([triangleJoin (a + 4), -stepVec 2, -stepVec 1, -(seg 1 3 - unit 3)] :
      List (Fin (n + 1) → ℤ)) := by
    refine (((isChainList_singleton _).cons ?_ ?_).cons ?_ ?_).cons ?_ ?_
    all_goals
      simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff, forall_eq',
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    all_goals and_intros
    all_goals try simp only [triangleJoin]
    all_goals (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  have d0 : (triangleJoin (a + 4) : Fin (n + 1) → ℤ) ⬝ᵥ triangleJoin (a + 4) = a + 4 ∧
      (triangleJoin (a + 4) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 1 := by
    simp only [triangleJoin]
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction)
  have d2 : (stepVec 2 : Fin (n + 1) → ℤ) ⬝ᵥ stepVec 2 = 2 ∧
      (stepVec 2 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
  have d1 : (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ stepVec 1 = 2 ∧
      (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 1 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
  have d3 : (seg 1 3 - unit 3 : Fin (n + 1) → ℤ) ⬝ᵥ (seg 1 3 - unit 3) = 3 ∧
      (seg 1 3 - unit 3 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
  have hc := hA.compl
  rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨by simp, by simp, by simpa using hbase, ?_, ?_⟩
    · simp only [norms_append, norms_cons, norms_nil, neg_dotProduct, dotProduct_neg, neg_neg,
      d0.1, d1.1, d2.1, d3.1,
        List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      omega
    · rw [List.cons_append] at hc
      refine Or.inr ?_
      convert hc.isBergeII_bridge.1.isBergeParameter using 2
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, d0.1, d1.1, d2.1, d3.1]
        ring_nf
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, weightSum_append, weightSum_cons, hzero,
        d0.1, d1.1, d2.1, d3.1, d0.2, d1.2, d2.2,
          d3.2]
        ring_nf
  · refine ⟨by simp, by simp, by simpa using hbase.reverse, ?_, ?_⟩
    · simp only [norms_append, norms_cons, norms_nil, neg_dotProduct, dotProduct_neg, neg_neg,
      d0.1, d1.1, d2.1, d3.1,
        List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      omega
    · rw [List.cons_append] at hc
      refine Or.inl ?_
      convert hc.isBergeII_bridge.1.isBergeParameter using 2
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, d0.1, d1.1, d2.1, d3.1]
        ring_nf
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, weightSum_append, weightSum_cons, hzero,
        d0.1, d1.1, d2.1, d3.1, d0.2, d1.2, d2.2,
          d3.2, num_append, num_cons, den_cons]
        ring

/-- **Proposition 6.2(3): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isTriangleShape₃ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTriangleShape₃ low n) : HasBergeBasis σ := by
  obtain ⟨m, hm, hmn, l2, l3, lm, hmid, hexp⟩ := hS
  have h1 : low 1 = 0 := by
    have := (hR.2 ⟨1, by omega⟩ (fun e => by simpa [Fin.ext_iff] using congrArg Fin.val e)
      (show 1 ≤ n by omega)).2.1
    simpa using this
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
  have hstep : ∀ i, 1 ≤ i → i < a + 4 → i ≠ 3 → stdVec σ i = stepVec i := fun i hi1 hi2 hi3 =>
    hR.stdVec_eq_stepVec hi1 (by omega) (by
      rcases (show i = 1 ∨ i = 2 ∨ 3 < i by omega) with rfl | rfl | e
      · omega
      · omega
      · exact hmid i e hi2)
  have e3 : stdVec σ 3 = seg 1 3 - unit 3 := by rw [hR.stdVec_eq (by omega) (by omega), l3]
  have em : stdVec σ (a + 4) = seg 1 (a + 4) - unit (a + 4) := by
    rw [hR.stdVec_eq (by omega) hmn, lm]
  have hjoin : (triangleJoin (a + 4) : Fin (n + 1) → ℤ) =
      stdVec σ (a + 4) + (stepVec 1 + stepVec 2) := by
    rw [em, triangleJoin, stepVec, stepVec]
    abel
  obtain ⟨k, ε, δ, P, Q, E, F, α, β, hA, -, -, -, hends, hold, hback, hnew⟩ :=
    (isAugmented_triangle hmn).exists_of_isExpansion (low := low) (by
      simp only [JustRight.Big]
      rw [show a + 3 + 1 = a + 4 by omega, lm]
      omega) (fun i h1 h2 => by omega) n hmn le_rfl hexp
  obtain ⟨hE, hF, hEF, h2le, hk⟩ := join_triangle hmn hA hends
  have hfix : ∀ x, x ∈ E ++ F ↔ x = triangleJoin (a + 4) ∨ x = -stepVec 2 ∨ x = -stepVec 1 ∨
      x = -(seg 1 3 - unit 3) := fun x => by
    rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  have hlist : ∀ x, x ∈ P ++ E ++ (Q ++ F).reverse ↔ x ∈ P ++ Q ∨ x ∈ E ++ F := fun x => by
    simp only [List.mem_append, List.mem_reverse]
    tauto
  have hstd : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i ∈
      Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j} := fun i h1 h2 =>
    Submodule.subset_span ⟨i, h1, h2, rfl⟩
  refine HasBergeBasis.of_chain h (hA.isChainList_join hE hF hEF) ?_ ?_ ?_ hk
  · have := hA.compl.two_le_and_ne_nil
    simp only [norms_append, List.forall_mem_append, List.forall_mem_cons, norms_reverse,
      List.mem_reverse] at this h2le ⊢
    exact ⟨⟨this.1.1.1, h2le.1⟩, this.2.1.1.2, h2le.2⟩
  · intro x hx
    rcases (hlist x).1 hx with hx | hx
    · rcases hback x hx with hx | ⟨j, c, hj, hjn, rfl⟩
      · obtain ⟨i, hi, hxi⟩ := mem_stepRun.1 (show -x ∈ stepRun 4 a by simpa using hx)
        rw [← neg_neg x, hxi]
        exact Submodule.neg_mem _ ((hstep i (by omega) (by omega) (by omega)) ▸
          hstd i (by omega) (by omega))
      · exact Submodule.smul_mem _ _ ((hR.stdVec_eq (by omega) hjn) ▸ hstd j (by omega) hjn)
    · rcases (hfix x).1 hx with rfl | rfl | rfl | rfl
      · rw [hjoin, ← hstep 1 le_rfl (by omega) (by omega),
          ← hstep 2 (by omega) (by omega) (by omega)]
        exact Submodule.add_mem _ (hstd _ (by omega) hmn)
          (Submodule.add_mem _ (hstd 1 le_rfl (by omega)) (hstd 2 (by omega) (by omega)))
      · exact Submodule.neg_mem _ ((hstep 2 (by omega) (by omega) (by omega)) ▸
          hstd 2 (by omega) (by omega))
      · exact Submodule.neg_mem _ ((hstep 1 le_rfl (by omega) (by omega)) ▸
          hstd 1 le_rfl (by omega))
      · exact Submodule.neg_mem _ (e3 ▸ hstd 3 (by omega) (by omega))
  · intro j hj hjn
    have hsub : ∀ x, x ∈ P ++ Q ∨ x ∈ E ++ F →
        x ∈ Submodule.span ℤ {y | y ∈ P ++ E ++ (Q ++ F).reverse} := fun x hx =>
      Submodule.subset_span ((hlist x).2 hx)
    have hs1 := neg_mem_iff.1 (hsub (-stepVec 1) (Or.inr ((hfix _).2 (by simp))))
    have hs2 := neg_mem_iff.1 (hsub (-stepVec 2) (Or.inr ((hfix _).2 (by simp))))
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < a + 4) ∨ j = a + 4 ∨ a + 4 < j by omega)
      with rfl | rfl | rfl | hj' | rfl | hj'
    · rwa [hstep 1 hj (by omega) (by omega)]
    · rwa [hstep 2 hj (by omega) (by omega)]
    · rw [e3]
      exact neg_mem_iff.1 (hsub _ (Or.inr ((hfix _).2 (by simp))))
    · rw [hstep j hj (by omega) (by omega)]
      refine neg_mem_iff.1 (hsub _ (Or.inl (hold _ ?_)))
      rw [List.nil_append]
      exact List.mem_map.2 ⟨_, List.mem_reverse.2 (mem_stepRun.2 ⟨j, ⟨hj'.1, by omega⟩, rfl⟩), rfl⟩
    · rw [show stdVec σ (a + 4) = triangleJoin (a + 4) - (stepVec 1 + stepVec 2) by
        rw [hjoin, add_sub_cancel_right]]
      exact Submodule.sub_mem _ (hsub _ (Or.inr ((hfix _).2 (by simp))))
        (Submodule.add_mem _ hs1 hs2)
    · obtain ⟨c, hc, hmem⟩ := hnew j hj' hjn
      have := Submodule.smul_mem _ c (hsub _ (Or.inl hmem))
      rwa [smul_smul, hc, one_smul, ← hR.stdVec_eq hj hjn] at this

end Greene
