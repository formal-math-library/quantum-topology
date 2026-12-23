/-
Vertex bases for the small just right families.
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.JustRight
import Canon.Lemmas.FurtherProofs.VertexBasis.Basis

/-!
# The small just right families

Vertex bases and parameters for the families of Propositions 6.2(1, 2), 6.3 and 6.4(1, 2), of
types I, III, V, IX and X.

## Main statements

* `FurtherProofs.VertexBasis.hasBergeBasis_of_isJoinShape₁`, `₂`, `₃`, `₄`, `₅`.
* `FurtherProofs.VertexBasis.hasBergeBasis_of_forall_small`, `hasBergeBasis_of_isTailShape`.
* `FurtherProofs.VertexBasis.hasBergeBasis_of_isTriangleShape₁`, `₂`.
-/

namespace FurtherProofs.VertexBasis

open Finset Greene Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- **Proposition 6.3(1): a Berge basis.** -/
theorem hasBergeBasis_of_isJoinShape₁ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₁ low n) : HasBergeBasis σ := by
  obtain ⟨rfl, l1, l2, l3, l4⟩ := hS
  let l : List (Fin (4 + 1) → ℤ) :=
    [-(seg 0 1 - unit 1), -(seg 1 3 - unit 3), seg 0 4 - unit 4, -(seg 0 2 - unit 2)]
  -- there are no parameters: three numbers that do not occur
  have hl : IsVertexChain l [(2, -1), (3, 0), (5, 1), (3, -1)] := isVertexChain 9 9 9 (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, neg_mem_iff] at hg
    rw [hR.stdVec_eq h1 h2]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · rw [l1]
      exact hg.1
    · rw [l2]
      exact hg.2.2.2.1
    · rw [l3]
      exact hg.2.1
    · rw [l4]
      exact hg.2.2.1
  · simpa [weightSum_cons, sub_eq_add_neg, add_assoc] using isBergeParameter_justRight_path_fst

/-- **Proposition 6.3(2): a Berge basis.** -/
theorem hasBergeBasis_of_isJoinShape₂ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₂ low n) : HasBergeBasis σ := by
  obtain ⟨rfl, l1, l2, l3, l4⟩ := hS
  let l : List (Fin (4 + 1) → ℤ) :=
    [-(seg 0 1 - unit 1), -(seg 1 4 - unit 4), seg 0 3 - unit 3, -(seg 0 2 - unit 2)]
  have hl : IsVertexChain l [(2, -1), (4, 0), (4, 1), (3, -1)] := isVertexChain 9 9 9 (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, neg_mem_iff] at hg
    rw [hR.stdVec_eq h1 h2]
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · rw [l1]
      exact hg.1
    · rw [l2]
      exact hg.2.2.2.1
    · rw [l3]
      exact hg.2.2.1
    · rw [l4]
      exact hg.2.1
  · simpa [weightSum_cons, sub_eq_add_neg, add_assoc] using isBergeParameter_justRight_path_snd

/-- **Proposition 6.3(3): a Berge basis.** -/
theorem hasBergeBasis_of_isJoinShape₃ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₃ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  let l : List (Fin (a + 5 + 1) → ℤ) := stepVec 1 :: (stepRun 2 a ++
    [seg (a + 1) (a + 5) - unit (a + 5), -(seg (a + 2) (a + 4) - unit (a + 4)),
      -(seg 0 (a + 2) - unit (a + 2)), -(seg (a + 2) (a + 3) - unit (a + 3))])
  let d : List (ℤ × ℤ) :=
    (2, 1) :: (List.replicate a (2, 0) ++ [(5, 0), (3, 0), ((a : ℤ) + 3, -1), (2, 0)])
  have hl : IsVertexChain l d := isVertexChain a a a (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by
      omega) with rfl | e | rfl | rfl | rfl | rfl
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hbelow j h1 (by omega))]
      exact m2 j e.1 (by omega)
    · rwa [hR.stdVec_eq h1 h2, l0]
    · rwa [hR.stdVec_eq h1 h2, l1]
    · rwa [hR.stdVec_eq h1 h2, l2]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 5) = a + 1 by omega]
  · convert isBergeParameter_justRight_path_thd a using 2
    · simp [d, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

/-- **Proposition 6.3(4): a Berge basis.** -/
theorem hasBergeBasis_of_isJoinShape₄ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₄ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  let l : List (Fin (a + 5 + 1) → ℤ) := stepVec 1 :: (stepRun 2 a ++
    [seg (a + 1) (a + 4) - unit (a + 4), -(seg (a + 2) (a + 5) - unit (a + 5)),
      -(seg 0 (a + 2) - unit (a + 2)), -(seg (a + 2) (a + 3) - unit (a + 3))])
  let d : List (ℤ × ℤ) :=
    (2, 1) :: (List.replicate a (2, 0) ++ [(4, 0), (4, 0), ((a : ℤ) + 3, -1), (2, 0)])
  have hl : IsVertexChain l d := isVertexChain a a a (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      neg_mem_iff] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by
      omega) with rfl | e | rfl | rfl | rfl | rfl
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hbelow j h1 (by omega))]
      exact m2 j e.1 (by omega)
    · rwa [hR.stdVec_eq h1 h2, l0]
    · rwa [hR.stdVec_eq h1 h2, l1]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 4) = a + 1 by omega]
    · rwa [hR.stdVec_eq h1 h2, l3]
  · convert isBergeParameter_justRight_path_fourth a using 2
    · simp [d, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      ring

/-- **Proposition 6.3(5): a Berge basis.** -/
theorem hasBergeBasis_of_isJoinShape₅ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsJoinShape₅ low n) : HasBergeBasis σ := by
  obtain ⟨m, hm, hmn, hbelow, l3, lm, hmid, hnext, hlast⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 4 + b := ⟨n - (a + 4), by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hnext
  let l : List (Fin (a + 4 + b + 1) → ℤ) :=
    -stepVec 2 :: -stepVec 1 :: -(seg 1 (a + 4) - unit (a + 4)) :: (seg 0 3 - unit 3) ::
      (stepRun 4 a ++ tailList (seg (a + 3) (a + 5) - unit (a + 5)) (a + 5) b)
  let d : List (ℤ × ℤ) := (2, 0) :: (2, -1) :: ((a : ℤ) + 4, 0) :: (4, 1) ::
    (List.replicate a (2, 0) ++ (tailTwos 3 b).map fun y => (y, (0 : ℤ)))
  have hl : IsVertexChain l d := by
    clear hR h
    cases b with
    | zero => exact isVertexChain a a a (by rfl)
    | succ b => exact isVertexChain a b b (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff, forall_mem_stepRun,
      forall_mem_tailList] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < a + 4) ∨ j = a + 4 ∨ j = a + 5 ∨
      a + 5 < j by omega) with rfl | rfl | rfl | e | rfl | rfl | e
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 2 h1 (by omega))]
    · rwa [hR.stdVec_eq h1 h2, l3]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hmid j (by omega) e.2)]
      exact m5 j e.1 (by omega)
    · rwa [hR.stdVec_eq h1 h2, lm]
    · rw [hR.stdVec_eq h1 h2, show low (a + 5) = a + 3 by have := hnext (by omega); omega]
      exact m6 (by omega)
    · rw [hR.stdVec_eq_stepVec h1 h2 (hlast j (by omega) h2)]
      exact m7 j e (by omega)
  · convert isBergeParameter_justRight_path_fifth a b using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 6.4(1): a Berge basis.** -/
theorem hasBergeBasis_of_forall_small (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : ∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) :
    HasBergeBasis σ := by
  cases n with
  | zero =>
    have hl : IsVertexChain ([] : List (Fin (0 + 1) → ℤ)) [] := ⟨trivial, rfl, by simp, rfl⟩
    exact hl.hasBergeBasis h (fun j h1 h2 => by omega)
      (Or.inr (IsBergeVII.isBergeParameter (by simp [IsBergeVII])))
  | succ a =>
    have hl : IsVertexChain (stepVec 1 :: stepRun 2 a : List (Fin (a + 1 + 1) → ℤ))
        ((2, 1) :: List.replicate a (2, 0)) := isVertexChain a a a (by rfl)
    refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
    · rw [hR.stdVec_eq_stepVec h1 h2 (hS j h1 h2)]
      refine Submodule.subset_span ?_
      rcases h1.eq_or_lt with rfl | e
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_stepRun.2 ⟨j, ⟨e, by omega⟩, rfl⟩)
    · simpa [weightSum_cons, weightSum_eq_zero, List.replicate_succ] using
        isBergeParameter_justRight_path_twos a

/-- **Proposition 6.4(2): a Berge basis.** -/
theorem hasBergeBasis_of_isTailShape (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTailShape low n) : HasBergeBasis σ := by
  obtain ⟨hn, hbelow, l3, l4, hrest⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 4 := ⟨n - 4, by omega⟩
  let l : List (Fin (a + 4 + 1) → ℤ) :=
    -stepVec 2 :: -stepVec 1 :: -(seg 1 3 - unit 3) :: (seg 0 4 - unit 4) :: stepRun 5 a
  let d : List (ℤ × ℤ) := (2, 0) :: (2, -1) :: (3, 0) :: (5, 1) :: List.replicate a (2, 0)
  have hl : IsVertexChain l d := isVertexChain a a a (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, neg_mem_iff, forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j by omega) with rfl | rfl | rfl | rfl | e
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 2 h1 (by omega))]
    · rwa [hR.stdVec_eq h1 h2, l3]
    · rwa [hR.stdVec_eq h1 h2, l4]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hrest j (by omega) h2)]
      exact m5 j e (by omega)
  · convert isBergeParameter_justRight_path_short a using 2
    · simp [d]
    · simp [d, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 6.2(1): a Berge basis.** -/
theorem hasBergeBasis_of_isTriangleShape₁ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTriangleShape₁ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  let l : List (Fin (a + 5 + 1) → ℤ) :=
    -(seg 0 (a + 2) - unit (a + 2)) :: -(seg (a + 2) (a + 4) - unit (a + 4)) ::
      (seg (a + 1) (a + 5) - unit (a + 5)) :: ((stepRun 2 a).reverse ++
        [stepVec 1, unit (a + 3) - unit (a + 2) - unit 0])
  let d : List (ℤ × ℤ) :=
    ((a : ℤ) + 3, -1) :: (3, 0) :: (5, 0) :: (List.replicate a (2, 0) ++ [(2, 1), (3, -1)])
  have hl : IsVertexChain l d := isVertexChain a a a (by rfl)
  have hm : seg (a + 1) (a + 3) - unit (a + 3) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a a a [0, 0, 0, -1, -1, -1] (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, -⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by
      omega) with rfl | e | rfl | rfl | rfl | rfl
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hbelow j h1 (by omega))]
      exact m4 j e.1 (by omega)
    · rwa [hR.stdVec_eq h1 h2, l0]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 3) = a + 1 by omega]
    · rwa [hR.stdVec_eq h1 h2, l2]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 5) = a + 1 by omega]
  · convert isBergeParameter_justRight_triangle_fst a using 2
    · simp [d, List.replicate_succ', List.append_assoc]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring

/-- **Proposition 6.2(2): a Berge basis.** -/
theorem hasBergeBasis_of_isTriangleShape₂ (h : IsChangemaker σ)
    (hR : IsJustRightUpTo σ low n) (hS : JustRight.IsTriangleShape₂ low n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hn, hbelow, l0, l1, l2, l3⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at hn l1 l2 l3
  subst hn
  let l : List (Fin (a + 5 + 1) → ℤ) :=
    -(seg 0 (a + 2) - unit (a + 2)) :: -(seg (a + 2) (a + 5) - unit (a + 5)) ::
      (seg (a + 1) (a + 4) - unit (a + 4)) :: ((stepRun 2 a).reverse ++
        [stepVec 1, unit (a + 3) - unit (a + 2) - unit 0])
  let d : List (ℤ × ℤ) :=
    ((a : ℤ) + 3, -1) :: (4, 0) :: (4, 0) :: (List.replicate a (2, 0) ++ [(2, 1), (3, -1)])
  have hl : IsVertexChain l d := isVertexChain a a a (by rfl)
  have hm : seg (a + 1) (a + 3) - unit (a + 3) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a a a [0, 0, 0, -1, -1, -1] (by rfl)
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, -⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 by
      omega) with rfl | e | rfl | rfl | rfl | rfl
    · rwa [hR.stdVec_eq_stepVec h1 h2 (hbelow 1 h1 (by omega))]
    · rw [hR.stdVec_eq_stepVec h1 h2 (hbelow j h1 (by omega))]
      exact m4 j e.1 (by omega)
    · rwa [hR.stdVec_eq h1 h2, l0]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 3) = a + 1 by omega]
    · rwa [hR.stdVec_eq h1 h2, show low (a + 4) = a + 1 by omega]
    · rwa [hR.stdVec_eq h1 h2, l3]
  · convert isBergeParameter_justRight_triangle_snd a using 2
    · simp [d, List.replicate_succ', List.append_assoc]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring

end FurtherProofs.VertexBasis
