/-
Parameters of the expansions above a tight index.
-/
import Canon.Lemmas.Greene.BergeList.LargeFamilies
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Basis
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# Parameters of the expansions above a tight index

The strings to which the three starts of Proposition 8.4 lead are of types I and II.

## Main statements

* `Greene.Tight.parameter_tightRun`, `parameter_tightFive`, `parameter_tightGap`.
-/

namespace Greene.Tight

open Finset Matrix

variable {n : ℕ}

/-- Above a tight index `a + 2`: type I. -/
theorem parameter_tightRun {a : ℕ} (han : a + 2 ≤ n) {k : ℕ} {ε δ : ℤ}
    {P Q E F : List (Fin (n + 1) → ℤ)} {α β : List ℤ}
    (hA : IsAugmented n k ε δ P Q E F α β)
    (hends : (E = [-(unit 0 + seg 0 (a + 2) - unit (a + 2))] ∧ F = [stepVec 1] ∧
        α = [(a : ℤ) + 4] ∧ β = [2, 2]) ∨
      (E = [stepVec 1] ∧ F = [-(unit 0 + seg 0 (a + 2) - unit (a + 2))] ∧ α = [2, 2] ∧
        β = [(a : ℤ) + 4])) :
    (∀ x ∈ norms (P ++ E ++ (Q ++ F).reverse), 2 ≤ x) ∧
      ∃ ys, (ys = P ++ E ++ (Q ++ F).reverse ∨ ys = (P ++ E ++ (Q ++ F).reverse).reverse) ∧
        (IsBergeParameter (num (norms ys)) (weightSum [] (decoration ys)) ∨
          IsBergeParameter (num (norms ys)) (-weightSum [] (decoration ys))) := by
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration Q.reverse) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => hA.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx =>
        hA.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
  have d1 : (-(unit 0 + seg 0 (a + 2) - unit (a + 2)) : Fin (n + 1) → ℤ) ⬝ᵥ (-(unit 0 + seg 0 (a +
    2) - unit (a + 2))) = (a : ℤ) + 6 ∧
      (-(unit 0 + seg 0 (a + 2) - unit (a + 2)) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = -2 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have d2 : (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ (stepVec 1) = 2 ∧
      (stepVec 1 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 1 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have hc := hA.compl
  rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨fun x hx => ?_, ?_⟩
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    obtain ⟨hg, -⟩ := IsComplementary.isBergeI_glue (init := norms P) (bs₀ := norms Q ++ [2])
      (x := (a : ℤ) + 4) (y := 2) (by simpa using hc)
    refine ⟨_, Or.inl rfl, Or.inl ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    obtain ⟨hg, -⟩ := IsComplementary.isBergeI_glue (init := norms P ++ [2]) (bs₀ := norms Q)
      (x := 2) (y := (a : ℤ) + 4) (by simpa using hc)
    refine ⟨_, Or.inl rfl, Or.inr ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring

/-- Above a tight index `1` without a gap: type II, or I with `k = 2`. -/
theorem parameter_tightFive (hn : 2 ≤ n) {k : ℕ} {ε δ : ℤ} {P Q E F : List (Fin (n + 1) → ℤ)}
    {α β : List ℤ}
    (hA : IsAugmented n k ε δ P Q E F α β)
    (hends : (E = [stepVec 2] ∧ F = [unit 0 + seg 0 1 - unit 1] ∧ α = [(2 : ℤ)] ∧
        β = ([] : List ℤ)) ∨
      (E = [unit 0 + seg 0 1 - unit 1] ∧ F = [stepVec 2] ∧ α = ([] : List ℤ) ∧ β = [(2 : ℤ)])) :
    (∀ x ∈ norms (P ++ E ++ (Q ++ F).reverse), 2 ≤ x) ∧
      ∃ ys, (ys = P ++ E ++ (Q ++ F).reverse ∨ ys = (P ++ E ++ (Q ++ F).reverse).reverse) ∧
        (IsBergeParameter (num (norms ys)) (weightSum [] (decoration ys)) ∨
          IsBergeParameter (num (norms ys)) (-weightSum [] (decoration ys))) := by
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration Q.reverse) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => hA.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx =>
        hA.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
  have d1 : (stepVec 2 : Fin (n + 1) → ℤ) ⬝ᵥ (stepVec 2) = 2 ∧
      (stepVec 2 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have d2 : (unit 0 + seg 0 1 - unit 1 : Fin (n + 1) → ℤ) ⬝ᵥ (unit 0 + seg 0 1 - unit 1) = 5 ∧
      (unit 0 + seg 0 1 - unit 1 : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 2 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have hc := hA.compl
  rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨fun x hx => ?_, ?_⟩
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    rw [List.append_nil] at hc
    rcases eq_or_ne Q [] with rfl | hQ
    · refine ⟨_, Or.inr rfl, Or.inl ?_⟩
      have hp : ∀ pre, weightSum pre (decoration P.reverse) = 0 := fun pre =>
        weightSum_decoration_eq_zero fun x hx =>
          hA.unit_zero x (List.mem_append_left _ (List.mem_reverse.1 hx))
      rw [norms_reverse, num_reverse]
      convert (IsComplementary.isBergeI_join_five hc).isBergeParameter using 2
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
          d1.1, d2.1]
      · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
          weightSum_cons, hp, d1.1, d1.2, d2.1, d2.2]
    obtain ⟨hg, -⟩ := hc.isBergeII_join (by simpa [norms] using hQ)
    refine ⟨_, Or.inl rfl, Or.inl ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    rw [List.append_nil] at hc
    obtain ⟨hg, -⟩ := hc.isBergeII_join (by simp)
    refine ⟨_, Or.inl rfl, Or.inl ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring

/-- Above a tight index `1` with a gap: type I. -/
theorem parameter_tightGap {a : ℕ} (han : a + 2 ≤ n) {k : ℕ} {ε δ : ℤ}
    {P Q E F : List (Fin (n + 1) → ℤ)} {α β : List ℤ}
    (hA : IsAugmented n k ε δ P Q E F α β)
    (hends : (E = [seg 0 (a + 2) - unit (a + 2)] ∧ F = [-(unit 0 + seg 0 1 - unit 1)] ∧
        α = [(a : ℤ) + 3, 2] ∧ β = [(3 : ℤ)]) ∨
      (E = [-(unit 0 + seg 0 1 - unit 1)] ∧ F = [seg 0 (a + 2) - unit (a + 2)] ∧ α = [(3 : ℤ)] ∧
        β = [(a : ℤ) + 3, 2])) :
    (∀ x ∈ norms (P ++ E ++ (Q ++ F).reverse), 2 ≤ x) ∧
      ∃ ys, (ys = P ++ E ++ (Q ++ F).reverse ∨ ys = (P ++ E ++ (Q ++ F).reverse).reverse) ∧
        (IsBergeParameter (num (norms ys)) (weightSum [] (decoration ys)) ∨
          IsBergeParameter (num (norms ys)) (-weightSum [] (decoration ys))) := by
  have hzero : ∀ pre, weightSum pre (decoration P) = 0 ∧
      weightSum pre (decoration Q.reverse) = 0 := fun pre =>
    ⟨weightSum_decoration_eq_zero fun x hx => hA.unit_zero x (List.mem_append_left _ hx),
      weightSum_decoration_eq_zero fun x hx =>
        hA.unit_zero x (List.mem_append_right _ (List.mem_reverse.1 hx))⟩
  have d1 : (seg 0 (a + 2) - unit (a + 2) : Fin (n + 1) → ℤ) ⬝ᵥ (seg 0 (a + 2) - unit (a + 2)) =
    (a : ℤ) + 3 ∧
      (seg 0 (a + 2) - unit (a + 2) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 1 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have d2 : (-(unit 0 + seg 0 1 - unit 1) : Fin (n + 1) → ℤ) ⬝ᵥ (-(unit 0 + seg 0 1 - unit 1)) = 5 ∧
      (-(unit 0 + seg 0 1 - unit 1) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = -2 := by
    constructor <;> (simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
  have hc := hA.compl
  rcases hends with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨fun x hx => ?_, ?_⟩
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    obtain ⟨hg, -⟩ := IsComplementary.isBergeI_glue (init := norms P ++ [(a : ℤ) + 3])
      (bs₀ := norms Q) (x := 2) (y := 3) (by simpa using hc)
    refine ⟨_, Or.inl rfl, Or.inr ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring
  · have h2 := hc.two_le_and_ne_nil
    simp only [List.forall_mem_append, List.forall_mem_cons] at h2
    simp only [norms_append, norms_reverse, List.mem_append, List.mem_reverse, norms_cons,
      norms_nil, List.mem_singleton, d1.1, d2.1] at hx
    rcases hx with (hx | rfl) | hx | rfl
    all_goals first | omega | exact h2.1.1.1 _ hx | exact h2.2.1.1.2 _ hx
  · rw [List.cons_append] at hc
    obtain ⟨hg,
      -⟩ := IsComplementary.isBergeI_glue (init := norms P) (bs₀ := norms Q ++ [(a : ℤ) + 3])
      (x := 3) (y := 2) (by simpa using hc)
    refine ⟨_, Or.inl rfl, Or.inl ?_⟩
    convert hg.isBergeParameter using 2
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, d1.1, d1.2, d2.1, d2.2]
      try ring_nf
    · simp [-neg_sub, -sub_dotProduct, -dotProduct_sub, -add_dotProduct, -dotProduct_add,
        -neg_dotProduct, -dotProduct_neg, weightSum_append, weightSum_cons, hzero, num_append,
        num_cons, den_cons, d1.1, d1.2, d2.1, d2.2]
      try ring

end Greene.Tight
