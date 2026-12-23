/-
Vertex bases for a just right standard basis grown by expansions.
-/
import Canon.Lemmas.Greene.BergeList.LargeFamilies
import Canon.Lemmas.Greene.JustRight
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The family of Proposition 6.4(3)

Norm `s` at the first index `s` of norm at least three, followed by expansions: the two branches
meet at the vector of index `1`, and the parameters are of type I.

## Main statements

* `Greene.IsJustRightUpTo.hasBergeBasis_of_isExpandedShape`.
-/

namespace Greene

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- The basis with which the expansions of Proposition 6.4(3) start. -/
theorem isAugmented_expanded {s : ℕ} (hs : 3 ≤ s) (hsn : s ≤ n) :
    IsAugmented (n := n) s (s - 1) 1 1 [] (stepRun 2 (s - 2)).reverse [seg 1 s - unit s]
      [stepVec 1] [(s : ℤ)] [] := by
  have hv : ∀ j, 1 ≤ j → j ≤ n → (seg 1 s - unit s : Fin (n + 1) → ℤ) ⬝ᵥ unit j =
      (if j < s then 1 else 0) - if j = s then 1 else 0 := fun j h1 hj => by
    rw [sub_dotProduct, seg_dotProduct_unit _ _ hj, unit_dotProduct_unit _ hj]
    split_ifs <;> omega
  refine ⟨by omega, by omega, hsn, one_mul 1, one_mul 1, isChainList_singleton _, ?_, ?_, ?_, ?_,
    by simp, ?_, ?_, ?_⟩
  · have hrun : IsChainList ((stepRun 1 (s - 1)).reverse : List (Fin (n + 1) → ℤ)) :=
      (isChainList_stepRun _ 1 le_rfl (by omega)).reverse
    rw [show s - 1 = s - 2 + 1 by omega, stepRun_succ, List.reverse_cons] at hrun
    refine hrun.cons (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨c, hc⟩ : ∃ c, s - 2 = c + 1 := ⟨s - 3, by omega⟩
      rw [List.head?_append, List.head?_reverse, getLast?_stepRun _ (by omega)] at hy
      obtain rfl : stepVec (2 + (s - 2) - 1) = y := by simpa using hy
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    · rw [List.tail_append_of_ne_nil (by
        simp only [ne_eq, List.reverse_eq_nil_iff]
        rw [show s - 2 = (s - 3) + 1 by omega, stepRun_succ]
        exact List.cons_ne_nil _ _)] at hy
      obtain ⟨c, hc⟩ : ∃ c, s - 2 = c + 1 := ⟨s - 3, by omega⟩
      rw [hc] at hy
      simp only [List.tail_reverse, List.mem_append, List.mem_reverse, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have hsplit : (stepRun 2 (c + 1) : List (Fin (n + 1) → ℤ)).dropLast = stepRun 2 c := by
          simp [stepRun, List.range'_concat, List.map_append]
        rw [hsplit] at hy
        obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 hy
        simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
          (try split_ifs) <;> first | omega | contradiction
      · (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
            (try split_ifs) <;> first | omega | contradiction)
  · simp only [List.nil_append, List.singleton_append, List.forall_mem_cons, List.mem_append,
      List.mem_reverse, List.mem_singleton, or_imp, forall_and, forall_eq, forall_mem_stepRun]
    refine ⟨fun j h1 h2 => ?_, fun i hi hi' j h1 h2 => ?_, fun j h1 h2 => ?_⟩
    · rw [hv j (by omega) h2]
      split_ifs <;> omega
    all_goals
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
  · simp only [List.mem_append, List.mem_reverse, List.mem_singleton, or_imp, forall_and,
      forall_eq, forall_mem_stepRun]
    refine ⟨fun i hi hi' => ?_, ?_⟩
    all_goals
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
  · refine ⟨_, [], rfl, ?_, by simp⟩
    rw [hv s (by omega) hsn, if_neg (lt_irrefl s), if_pos rfl]
    norm_num
  · intro x hx y hy
    obtain rfl : x = seg 1 s - unit s := by simpa using hx
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [one_smul, sub_dotProduct, seg_dotProduct_seg (by omega),
        unit_dotProduct_seg hsn, if_pos (by omega)]
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 hy)
      rw [stepVec, dotProduct_sub, hv _ (by omega) (by omega), hv _ (by omega) (by omega)]
      split_ifs <;> omega
  · simp only [List.nil_append, List.mem_reverse, forall_mem_stepRun]
    intro i hi hi'
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  · rw [norms_nil, List.nil_append, List.append_nil, norms_reverse,
      norms_stepRun (by omega) (by omega), List.reverse_replicate,
      show ((s + 1 - (s - 1) : ℕ) : ℤ) = 2 by omega]
    have := isComplementary_singleton_replicate (s - 2)
    rwa [show ((s - 2 : ℕ) : ℤ) + 2 = s by omega] at this

/-- **Proposition 6.4(3): a Berge basis.** -/
theorem IsJustRightUpTo.hasBergeBasis_of_isExpandedShape (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsExpandedShape low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hsn, hbelow, hlow, hexp⟩ := hS
  have hstep : ∀ i, 1 ≤ i → i < s → stdVec σ i = stepVec i := fun i h1 h2 =>
    hR.stdVec_eq_stepVec h1 (by omega) (hbelow i h1 h2)
  have hvs : stdVec σ s = seg 1 s - unit s := by rw [hR.stdVec_eq (by omega) hsn, hlow]
  obtain ⟨k, ε, δ, P, Q, E, F, α, β, hA, -, -, -, hends, hold, hback, hnew⟩ :=
    (isAugmented_expanded hs hsn).exists_of_isExpansion (low := low) (by
      simp only [JustRight.Big]
      rw [show s - 1 + 1 = s by omega, hlow]
      omega) (fun i h1 h2 => by omega) n hsn le_rfl hexp
  have hlink : (seg 1 s - unit s : Fin (n + 1) → ℤ) ⬝ᵥ stepVec 1 = -1 := by
    simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
      (try split_ifs) <;> first | omega | contradiction
  obtain ⟨b₁, bs, a, hcompl, hnorms, hweight, hEF⟩ : ∃ (b₁ : ℤ) (bs a : List ℤ),
      IsComplementary a (b₁ :: bs) ∧
        norms (P ++ E ++ (Q ++ F).reverse) = a ++ 2 :: bs.reverse ∧
        weightSum [] (decoration (P ++ E ++ (Q ++ F).reverse)) = num a ∧
        E ≠ [] ∧ F ≠ [] ∧ IsChainList (E ++ F.reverse) := by
    have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
        weightSum pre (decoration Q.reverse) = 0 := fun pre =>
      ⟨weightSum_decoration_eq_zero fun x hx => hA.unit_zero x (List.mem_append_left _ hx),
        weightSum_decoration_eq_zero fun x hx =>
          hA.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
    have hn1 : (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ stepVec 1 = 2 := by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    have hns : (seg 1 s - unit s : Fin (n + 1) → ℤ) ⬝ᵥ (seg 1 s - unit s) = s := by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    have h01 : (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 1 := by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    have h0s : (seg 1 s - unit s : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction
    have hc := hA.compl
    rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine ⟨_, norms Q, norms P ++ [(s : ℤ)], by simpa using hc, by simp [hn1, hns], ?_,
        by simp, by simp, ?_⟩
      · simp [weightSum_append, weightSum_cons, hzero, hn1, hns, h01, h0s]
      · exact (isChainList_singleton _).cons (by simpa using hlink) (by simp)
    · refine ⟨_, norms Q ++ [(s : ℤ)], norms P, by simpa using hc, by simp [hn1, hns], ?_,
        by simp, by simp, ?_⟩
      · simp [weightSum_append, weightSum_cons, hzero, hn1, hns, h01, h0s]
      · refine (isChainList_singleton _).cons ?_ (by simp)
        rw [dotProduct_comm] at hlink
        simpa using hlink
  obtain ⟨hE, hF, hEF⟩ := hEF
  have hfix : ∀ x, x ∈ E ++ F ↔ x = seg 1 s - unit s ∨ x = stepVec 1 := fun x => by
    rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [or_comm]
  have hlist : ∀ x, x ∈ P ++ E ++ (Q ++ F).reverse ↔ x ∈ P ++ Q ∨ x ∈ E ++ F := fun x => by
    simp only [List.mem_append, List.mem_reverse]
    tauto
  refine HasBergeBasis.of_chain h (hA.isChainList_join hE hF hEF) ?_ ?_ ?_ ?_
  · rw [hnorms]
    obtain ⟨⟨ha, -⟩, hb, -⟩ := hcompl.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons, List.mem_reverse] at hb ⊢
    exact ⟨ha, le_rfl, hb.2⟩
  · intro x hx
    rcases (hlist x).1 hx with hx | hx
    · rcases hback x hx with hx | ⟨j, c, hj, hjn, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := mem_stepRun.1 (List.mem_reverse.1 (by simpa using hx))
        exact Submodule.subset_span ⟨i, by omega, by omega, (hstep i (by omega) (by omega)).symm⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨j, by omega, hjn, (hR.stdVec_eq (by omega) hjn).symm⟩)
    · rcases (hfix x).1 hx with rfl | rfl
      · exact Submodule.subset_span ⟨s, by omega, hsn, hvs.symm⟩
      · exact Submodule.subset_span ⟨1, le_rfl, by omega, (hstep 1 le_rfl (by omega)).symm⟩
  · intro j hj hjn
    have hsub : ∀ x, x ∈ P ++ Q ∨ x ∈ E ++ F →
        x ∈ Submodule.span ℤ {y | y ∈ P ++ E ++ (Q ++ F).reverse} := fun x hx =>
      Submodule.subset_span ((hlist x).2 hx)
    rcases lt_trichotomy j s with hjs | rfl | hjs
    · rw [hstep j hj hjs]
      rcases hj.eq_or_lt with rfl | hj'
      · exact hsub _ (Or.inr ((hfix _).2 (Or.inr rfl)))
      · exact hsub _ (Or.inl (hold _ (by
          simpa [mem_stepRun] using ⟨j, ⟨hj', by omega⟩, rfl⟩)))
    · rw [hvs]
      exact hsub _ (Or.inr ((hfix _).2 (Or.inl rfl)))
    · obtain ⟨c, hc, hmem⟩ := hnew j hjs hjn
      have := Submodule.smul_mem _ c (hsub _ (Or.inl hmem))
      rwa [smul_smul, hc, one_smul, ← hR.stdVec_eq hj hjn] at this
  · rw [hnorms]
    rw [hweight]
    exact Or.inl hcompl.isBergeI_join.1.isBergeParameter

end Greene
