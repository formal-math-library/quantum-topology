/-
Vertex bases for the gappy families.
-/
import Canon.Lemmas.Greene.BergeList.SmallFamilies
import Canon.Lemmas.Greene.VertexBasis.GappyVectors
import Canon.Lemmas.FurtherProofs.VertexBasis.Basis

/-!
# The gappy families

Vertex bases and parameters for the standard bases with one gappy and no tight vector of
Lemmas 7.2 and 7.3 and of Proposition 7.5(3), and for the two families missing there.  The family of
Lemma 7.2(2) is not here.

## Main statements

* `FurtherProofs.VertexBasis.hasBergeBasis_of_isNothingShape₁`, `₃`, `₄`, `₅`.
* `FurtherProofs.VertexBasis.hasBergeBasis_of_isBaseShape₁`, `₂`, `₃`.
* `FurtherProofs.VertexBasis.hasBergeBasis_of_isTriangleShape`.
* `FurtherProofs.VertexBasis.hasBergeBasis_of_isExtraShape₁`, `₂`.
-/

namespace FurtherProofs.VertexBasis

open Finset Greene Greene.Gappy Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- **Lemma 7.2(1): a Berge basis.** -/
theorem hasBergeBasis_of_isNothingShape₁ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₁ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hbelow, l0, l1, l2, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    (seg 0 (a + 2) - unit (a + 2)) :: stepVec (a + 3) ::
      -(unit 0 + unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5)) :: stepVec 1 ::
        (stepRun 2 a ++ (seg (a + 1) (a + 4) - unit (a + 4)) :: (stepRun (a + 5) b ++
          tailList (seg (a + b + 4) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 3, 1) :: (2, 0) :: ((b : ℤ) + 4, -1) :: (2, 1) ::
    (List.replicate a (2, 0) ++ (4, 0) :: (List.replicate b (2, 0) ++
      (tailTwos 3 c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, hgap⟩ : IsVertexChain l d ∧ unit (a + 1) + seg (a + 3) (a + b + 5) -
      unit (a + b + 5) ∈ Submodule.span ℤ {x | x ∈ l} := by
    clear hT hnt hG h
    cases c with
    | zero =>
      exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, -1, -1, -1, -1] (by rfl)⟩
    | succ c =>
      exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, -1, -1, -1, -1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m0, m1, -, m3, m4, m5, m6, m7⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | e | rfl | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m4 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 4) = a + 1 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m6 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m7 e h2
  · convert isBergeParameter_gappy_nothing_fst a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **Lemma 7.2(3): a Berge basis.** -/
theorem hasBergeBasis_of_isNothingShape₃ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₃ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hbelow, l0, l1, l2, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by have := hG.2.2.2.1; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  obtain rfl : k = a + 2 := by omega
  obtain rfl : j = a + 4 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    -stepVec 1 :: ((stepRun 2 a).map (-·) ++ -(seg (a + 1) (a + 3) - unit (a + 3)) ::
      (unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5)) ::
        (seg 0 (a + 2) - unit (a + 2)) :: (seg (a + 2) (a + 4) - unit (a + 4)) ::
          (stepRun (a + 5) b ++
            tailList (seg (a + b + 4) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := (2, -1) :: (List.replicate a (2, 0) ++ (3, 0) :: ((b : ℤ) + 3, 0) ::
    ((a : ℤ) + 3, 1) :: (3, 0) :: (List.replicate b (2, 0) ++
      (tailTwos 3 c).map fun y => (y, (0 : ℤ))))
  have hl : IsVertexChain l d := by
    clear hT hnt hG h
    cases c with
    | zero => exact isVertexChain a b b (by rfl)
    | succ c => exact isVertexChain a b c (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | e | rfl | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m2 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 3) = a + 1 by omega]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m7 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m8 e h2
  · convert isBergeParameter_gappy_nothing_thd a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      try ring

/-- **Lemma 7.2(4): a Berge basis.** -/
theorem hasBergeBasis_of_isNothingShape₄ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₄ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨hk, hjg, l1, l2, hlow, l3, l4, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by have := hG.2.2.1; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  subst hk
  simp only [Nat.add_assoc, Nat.reduceAdd] at l3 l4
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    -(seg 1 (a + 3) - unit (a + 3)) :: -stepVec 1 ::
      -(unit 1 + seg (a + 3) (a + b + 5) - unit (a + b + 5)) :: (seg 0 2 - unit 2) ::
        (stepRun 3 a ++ (seg (a + 2) (a + 4) - unit (a + 4)) :: (stepRun (a + 5) b ++
          tailList (seg (a + b + 4) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 3, 0) :: (2, -1) :: ((b : ℤ) + 4, 0) :: (3, 1) ::
    (List.replicate a (2, 0) ++ (3, 0) :: (List.replicate b (2, 0) ++
      (tailTwos 3 c).map fun y => (y, (0 : ℤ))))
  have hl : IsVertexChain l d := by
    clear hT hnt hG h
    cases c with
    | zero => exact isVertexChain a b b (by rfl)
    | succ c => exact isVertexChain a b c (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hg
    rcases (show i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ a + 2) ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | rfl | e | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hlow i e.1 (by omega))]
      exact m5 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l3]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 4) = a + 2 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m7 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m8 e h2
  · convert isBergeParameter_gappy_nothing_fourth a b c using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **Lemma 7.2(5): a Berge basis.** -/
theorem hasBergeBasis_of_isNothingShape₅ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsNothingShape₅ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨hk, l1, l2, hlow, l3, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by have := hG.2.2.1; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 4 := ⟨g - (a + 4), by have := hG.2.2.2.1; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 4 + c := ⟨n - (a + b + 4), by have := hG.1; omega⟩
  subst hk
  let l : List (Fin (a + b + 4 + c + 1) → ℤ) :=
    (stepRun 3 a).reverse.map (-·) ++ -(seg 0 2 - unit 2) ::
      (unit 1 + seg (a + 3) (a + b + 4) - unit (a + b + 4)) :: stepVec 1 ::
        (seg 1 (a + 3) - unit (a + 3)) :: (stepRun (a + 4) b ++
          tailList (seg (a + b + 3) (a + b + 5) - unit (a + b + 5)) (a + b + 5) c)
  let d : List (ℤ × ℤ) := List.replicate a (2, 0) ++ (3, -1) :: ((b : ℤ) + 3, 0) :: (2, 1) ::
    ((a : ℤ) + 3, 0) :: (List.replicate b (2, 0) ++ (tailTwos 3 c).map fun y => (y, (0 : ℤ)))
  have hl : IsVertexChain l d := by
    clear hT hnt hG h
    cases c with
    | zero => exact isVertexChain a b b (by rfl)
    | succ c => exact isVertexChain a b c (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hg
    rcases (show i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ a + 2) ∨ i = a + 3 ∨
      (a + 4 ≤ i ∧ i < a + b + 4) ∨ i = a + b + 4 ∨ a + b + 4 < i by omega) with
      rfl | rfl | e | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hlow i e.1 (by omega))]
      exact m1 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l3]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m6 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m7 e h2
  · convert isBergeParameter_gappy_nothing_fifth a b c using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **Lemma 7.3(1): a Berge basis.** -/
theorem hasBergeBasis_of_isBaseShape₁ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsBaseShape₁ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hbelow, l0, l1, l2, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by have := hG.2.2.2.1; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  obtain rfl : k = a + 2 := by omega
  obtain rfl : j = a + 4 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    (seg 0 (a + 2) - unit (a + 2)) :: (unit (a + 2) + seg (a + 4) (a + b + 5) - unit (a + b + 5)) ::
      -(seg (a + 1) (a + 3) - unit (a + 3)) :: ((stepRun 2 a).reverse.map (-·) ++ -stepVec 1 ::
        (unit 0 + seg (a + 2) (a + 4) - unit (a + 4)) :: (stepRun (a + 5) b ++
          tailList (seg (a + b + 4) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 3, 1) :: ((b : ℤ) + 3, 0) :: (3, 0) ::
    (List.replicate a (2, 0) ++ (2, -1) :: (4, 1) :: (List.replicate b (2, 0) ++
      (tailTwos 3 c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, hm⟩ : IsVertexChain l d ∧
      seg (a + 1) (a + 4) - unit (a + 4) ∈ Submodule.span ℤ {x | x ∈ l} := by
    clear hT hnt hG h
    cases c with
    | zero =>
      exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, 0, 0, 1, 1, 1] (by rfl)⟩
    | succ c =>
      exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, 0, 0, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.mem_reverse, neg_mem_iff, forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, -, m7, m8⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | e | rfl | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m4 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 3) = a + 1 by omega]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 4) = a + 1 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m7 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m8 e h2
  · convert isBergeParameter_gappy_expanded_fst a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ', List.append_assoc]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ']
      try ring

/-- **Lemma 7.3(2): a Berge basis.** -/
theorem hasBergeBasis_of_isBaseShape₂ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsBaseShape₂ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨hk, hj, l1, l2, l3, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, g = a + 4 := ⟨g - 4, by have := hG.2.2.2.1; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 4 + c := ⟨n - (a + 4), by have := hG.1; omega⟩
  subst hk hj
  let l : List (Fin (a + 4 + c + 1) → ℤ) :=
    stepVec 1 :: (unit 1 + seg 3 (a + 4) - unit (a + 4)) :: -(seg 0 2 - unit 2) ::
      (seg 0 3 - unit 3) :: (stepRun 4 a ++
        tailList (seg (a + 3) (a + 5) - unit (a + 5)) (a + 5) c)
  let d : List (ℤ × ℤ) := (2, 1) :: ((a : ℤ) + 3, 0) :: (3, -1) :: (4, 1) ::
    (List.replicate a (2, 0) ++ (tailTwos 3 c).map fun y => (y, (0 : ℤ)))
  have hl : IsVertexChain l d := by
    clear hT hnt hG h
    cases c with
    | zero => exact isVertexChain a a a (by rfl)
    | succ c => exact isVertexChain a c c (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hg
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < a + 4) ∨ i = a + 4 ∨ a + 4 < i by omega)
      with rfl | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l3]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i e.1 e.2)]
      exact m5 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m6 e h2
  · convert isBergeParameter_gappy_expanded_snd a c using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **Lemma 7.3(3): a Berge basis.** -/
theorem hasBergeBasis_of_isBaseShape₃ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsBaseShape₃ low g k j) (hT : HasShortTail low g n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hbelow, l0, l1, l2, hmid⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, g = a + b + 5 := ⟨g - (a + 5), by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = a + b + 5 + c := ⟨n - (a + b + 5), by have := hG.1; omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    -stepVec 1 :: ((stepRun 2 a).map (-·) ++
      -(unit (a + 1) + seg (a + 3) (a + b + 5) - unit (a + b + 5)) :: -stepVec (a + 3) ::
        (seg 0 (a + 2) - unit (a + 3)) :: (seg (a + 2) (a + 4) - unit (a + 4)) ::
          (stepRun (a + 5) b ++
            tailList (seg (a + b + 4) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := (2, -1) :: (List.replicate a (2, 0) ++ ((b : ℤ) + 4, 0) :: (2, 0) ::
    ((a : ℤ) + 3, 1) :: (3, 0) :: (List.replicate b (2, 0) ++
      (tailTwos 3 c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, hm⟩ : IsVertexChain l d ∧
      seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} := by
    clear hT hnt hG h
    cases c with
    | zero => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, 0, 0, 1, 1] (by rfl)⟩
    | succ c => exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, 0, 0, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, -, m6, m7, m8⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨
      (a + 5 ≤ i ∧ i < a + b + 5) ∨ i = a + b + 5 ∨ a + b + 5 < i by omega) with
      rfl | e | rfl | rfl | rfl | e | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m2 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hmid i (by omega) e.2)]
      exact m7 i e.1 (by omega)
    · rwa [hG.stdVec_gap hnt]
    · exact hG.stdVec_mem_of_shortTail hnt hT rfl m8 e h2
  · convert isBergeParameter_gappy_expanded_thd a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      try ring

/-- **Proposition 7.5(3): a Berge basis.** -/
theorem hasBergeBasis_of_isTriangleShape (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsTriangleShape low g k j n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hgn, hbelow, l0, l1, l2, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 5 + c := ⟨n - (a + 5), by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + 5 + c + 1) → ℤ) :=
    (seg 0 (a + 2) - unit (a + 2)) :: stepVec (a + 3) :: -(unit 0 + unit (a + 2) - unit (a + 4)) ::
      stepVec 1 :: (stepRun 2 a ++ (seg (a + 1) (a + 5) - unit (a + 5)) :: stepRun (a + 6) c)
  let d : List (ℤ × ℤ) := ((a : ℤ) + 3, 1) :: (2, 0) :: (3, -1) :: (2, 1) ::
    (List.replicate a (2, 0) ++ (5, 0) :: List.replicate c (2, 0))
  have hl : IsVertexChain l d := isVertexChain a c c (by rfl)
  have hm : unit (a + 1) + seg (a + 3) (a + 4) - unit (a + 4) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a c c [0, -1, -1, -1, -1] (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, -, m4, m5, m6, m7⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ i = a + 5 ∨
      a + 6 ≤ i by omega) with rfl | e | rfl | rfl | rfl | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m5 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_gap hnt]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 5) = a + 1 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hsmall i (by omega) (by omega))]
      exact m7 i e (by omega)
  · convert isBergeParameter_gappy_triangle a (c + 1) using 2
    · simp [d, tailTwos, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **The family extending Lemma 7.2(5): a Berge basis.** -/
theorem hasBergeBasis_of_isExtraShape₁ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsExtraShape₁ low g k j n) : HasBergeBasis σ := by
  obtain ⟨hk, hg, hgn, l1, l2, hlow, l3, l5, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by have := hG.2.2.1; omega⟩
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 5 + c := ⟨n - (a + 5), by omega⟩
  subst hk
  simp only [Nat.add_assoc, Nat.reduceAdd] at l5
  let l : List (Fin (a + 5 + c + 1) → ℤ) :=
    -(unit 0 + seg 2 (a + 3) - unit (a + 3)) :: stepVec 1 ::
      -(unit 0 + unit (a + 3) - unit (a + 4)) :: (seg 0 2 - unit 2) ::
        (stepRun 3 a ++ (seg (a + 2) (a + 5) - unit (a + 5)) :: stepRun (a + 6) c)
  let d : List (ℤ × ℤ) := ((a : ℤ) + 3, -1) :: (2, 1) :: (3, -1) :: (3, 1) ::
    (List.replicate a (2, 0) ++ (4, 0) :: List.replicate c (2, 0))
  have hl : IsVertexChain l d := isVertexChain a c c (by rfl)
  have hm : seg 1 (a + 3) - unit (a + 3) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a c c [-1, -1] (by rfl)
  have hm' : unit 1 + seg (a + 3) (a + 4) - unit (a + 4) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a c c [0, -1, -1] (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨-, m2, -, m4, m5, m6, m7⟩ := hg
    rcases (show i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ a + 2) ∨ i = a + 3 ∨ i = a + 4 ∨ i = a + 5 ∨
      a + 6 ≤ i by omega) with rfl | rfl | e | rfl | rfl | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l2]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hlow i e.1 (by omega))]
      exact m5 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l3]
    · rwa [hG.stdVec_gap hnt]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 5) = a + 2 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hsmall i (by omega) (by omega))]
      exact m7 i e (by omega)
  · convert isBergeParameter_gappy_extra_fst a c using 2
    · simp [d, tailTwos]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      try ring

/-- **The family extending Lemma 7.2(2): a Berge basis.** -/
theorem hasBergeBasis_of_isExtraShape₂ (h : IsChangemaker σ)
    (hG : HasOneGap (supports σ) low g k j n) (hnt : ∀ i : Idx n, ¬ IsTightAt σ i)
    (hS : IsExtraShape₂ low g k j n) : HasBergeBasis σ := by
  obtain ⟨s, hs, hk, hj, hg, hgn, hbelow, l0, l1, l2, hsmall⟩ := hS
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  obtain rfl : k = a + 1 := by omega
  obtain rfl : j = a + 3 := by omega
  obtain rfl : g = a + 4 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, n = a + 5 + c := ⟨n - (a + 5), by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at l1 l2
  let l : List (Fin (a + 5 + c + 1) → ℤ) :=
    -stepVec 1 :: ((stepRun 2 a).map (-·) ++ -(unit (a + 1) + seg (a + 3) (a + 4) - unit (a + 4)) ::
      -stepVec (a + 3) :: (seg 0 (a + 2) - unit (a + 3)) ::
        (seg (a + 2) (a + 5) - unit (a + 5)) :: stepRun (a + 6) c)
  let d : List (ℤ × ℤ) := (2, -1) :: (List.replicate a (2, 0) ++ (3, 0) :: (2, 0) ::
    ((a : ℤ) + 3, 1) :: (4, 0) :: List.replicate c (2, 0))
  have hl : IsVertexChain l d := isVertexChain a c c (by rfl)
  have hm : seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} :=
    mem_span_of_sum a c c [0, 0, 0, 1, 1] (by rfl)
  refine hl.hasBergeBasis h (fun i h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      forall_mem_stepRun] at hg
    obtain ⟨m1, m2, m3, m4, -, m6, m7⟩ := hg
    rcases (show i = 1 ∨ (2 ≤ i ∧ i ≤ a + 1) ∨ i = a + 2 ∨ i = a + 3 ∨ i = a + 4 ∨ i = a + 5 ∨
      a + 6 ≤ i by omega) with rfl | e | rfl | rfl | rfl | rfl | e
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow 1 h1 (by omega))]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hbelow i h1 (by omega))]
      exact m2 i e.1 (by omega)
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), l0]
    · rwa [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (by omega)]
    · rwa [hG.stdVec_gap hnt]
    · rwa [hG.stdVec_eq hnt h1 h2 (by omega), show low (a + 5) = a + 2 by omega]
    · rw [hG.stdVec_eq_stepVec hnt h1 h2 (by omega) (hsmall i (by omega) (by omega))]
      exact m7 i e (by omega)
  · convert isBergeParameter_gappy_extra_snd a c using 2
    · simp [d, tailTwos, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]
      try ring

end FurtherProofs.VertexBasis
