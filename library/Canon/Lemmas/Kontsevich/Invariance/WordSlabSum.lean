/-
Chen's splitting of the iterated integral of a word at two levels.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSlab
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture

/-!
# Splitting the iterated integral of a word at two levels

Almost every strictly decreasing sequence of heights has, for two levels `a < b`, its first `i`
heights above `b`, its next `k - i` heights between `a` and `b` and its other heights below `a`,
for exactly one pair `i ≤ k`.  On these sequences the integrand of a word is the product of the
integrands of the three parts of the word, in the three parts of the picture.  So the iterated
integral of a word with integrable integrand is the sum of the products of the iterated integrals
of the three parts.

## Main results

* `Kontsevich.Invariance.splitSet_inter_splitSet`: the sequences cut by two levels.
* `Kontsevich.Invariance.Picture.wordIntegral_eq_sum_slab`: the splitting at two levels.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The strictly decreasing sequences of heights with exactly the first `i` heights above a level
`b` and exactly the first `k` heights above a lower level `a`, where `i ≤ k`, are those whose
first `i` heights are above `b`, whose next `k - i` heights are between `a` and `b` and whose
other heights are below `a`. -/
theorem splitSet_inter_splitSet (m : ℕ) {a b : ℝ} (hab : a < b) (i k : Fin (m + 1)) :
    splitSet m b i ∩ splitSet m a k = {τ : Fin m → ℝ | StrictAnti τ ∧
      (∀ j : Fin m, (j : ℕ) < i → b < τ j) ∧
      (∀ j : Fin m, (i : ℕ) ≤ j → (j : ℕ) < k → a < τ j ∧ τ j < b) ∧
      (∀ j : Fin m, (k : ℕ) ≤ j → τ j < a)} := by
  ext τ
  simp only [splitSet, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hτ, h1⟩, -, h2⟩
    refine ⟨hτ, fun j hj => ?_, fun j hij hjk => ?_, fun j hj => ?_⟩
    · have := h1 j
      rwa [if_pos hj] at this
    · have h3 := h1 j
      have h4 := h2 j
      rw [if_neg (not_lt.2 hij)] at h3
      rw [if_pos hjk] at h4
      exact ⟨h4, h3⟩
    · have := h2 j
      rwa [if_neg (not_lt.2 hj)] at this
  · rintro ⟨hτ, h1, h2, h3⟩
    refine ⟨⟨hτ, fun j => ?_⟩, hτ, fun j => ?_⟩
    · by_cases hj : (j : ℕ) < i
      · rw [if_pos hj]
        exact h1 j hj
      · rw [if_neg hj]
        by_cases hjk : (j : ℕ) < k
        · exact (h2 j (not_lt.1 hj) hjk).2
        · exact (h3 j (not_lt.1 hjk)).trans hab
    · by_cases hjk : (j : ℕ) < k
      · rw [if_pos hjk]
        by_cases hj : (j : ℕ) < i
        · exact hab.trans (h1 j hj)
        · exact (h2 j (not_lt.1 hj) hjk).1
      · rw [if_neg hjk]
        exact h3 j (not_lt.1 hjk)

/-- No strictly decreasing sequence of heights has more heights above a level than above a lower
level. -/
theorem splitSet_inter_splitSet_of_lt (m : ℕ) {a b : ℝ} (hab : a < b) (i k : Fin (m + 1))
    (hki : (k : ℕ) < i) : splitSet m b i ∩ splitSet m a k = ∅ := by
  ext τ
  simp only [splitSet, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨⟨-, h1⟩, -, h2⟩
  have hkm : (k : ℕ) < m := lt_of_lt_of_le hki (Nat.lt_succ_iff.mp i.is_lt)
  have h3 := h1 ⟨k, hkm⟩
  have h4 := h2 ⟨k, hkm⟩
  rw [if_pos (show ((⟨k, hkm⟩ : Fin m) : ℕ) < i from hki)] at h3
  rw [if_neg (lt_irrefl _)] at h4
  exact lt_asymm (h4.trans hab) h3

/-- The product formula for a word cut into three parts, for a word given as the concatenation
of the three parts and the numbers of letters of the first part and of the first two parts. -/
theorem Picture.setIntegral_wordIntegrand_of_eq_append (P : Picture)
    {l u z v : List (Fin P.c × Fin P.c)} (h : l = u ++ z ++ v) {i k : ℕ} (hi : u.length = i)
    (hk : u.length + z.length = k) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in {τ : Fin l.length → ℝ | StrictAnti τ ∧
        (∀ j : Fin l.length, (j : ℕ) < i → b < τ j) ∧
        (∀ j : Fin l.length, i ≤ (j : ℕ) → (j : ℕ) < k → a < τ j ∧ τ j < b) ∧
        (∀ j : Fin l.length, k ≤ (j : ℕ) → τ j < a)},
      P.wordIntegrand l.get τ =
    (P.clipBelow b).wordIntegral u.get * ((P.clipBelow a).clipAbove b).wordIntegral z.get *
      (P.clipAbove a).wordIntegral v.get := by
  subst h hi hk
  exact P.setIntegral_wordIntegrand_append u z v hab

/-- **Splitting at two levels.**  If the integrand of a word is integrable over the strictly
decreasing sequences of heights, then the iterated integral of the word is the sum, over the ways
to cut the word into three parts, of the products of the iterated integrals of the first part in
the part of the picture above a level `b`, of the second part in the part between a lower level
`a` and `b`, and of the third part in the part below `a`. -/
theorem Picture.wordIntegral_eq_sum_slab (P : Picture) (l : List (Fin P.c × Fin P.c)) {a b : ℝ}
    (hab : a < b)
    (hint : IntegrableOn (P.wordIntegrand l.get) {τ : Fin l.length → ℝ | StrictAnti τ} volume) :
    P.wordIntegral l.get = ∑ ik ∈ slabIndex l.length,
      (P.clipBelow b).wordIntegral (l.take ik.1).get *
        ((P.clipBelow a).clipAbove b).wordIntegral ((l.drop ik.1).take (ik.2 - ik.1)).get *
        (P.clipAbove a).wordIntegral (l.drop ik.2).get := by
  classical
  have h1 : P.wordIntegral l.get =
      ∑ i : Fin (l.length + 1), ∫ τ in splitSet l.length b i, P.wordIntegrand l.get τ :=
    calc P.wordIntegral l.get
        = ∫ τ in ⋃ i : Fin (l.length + 1), splitSet l.length b i, P.wordIntegrand l.get τ :=
          setIntegral_congr_set (ae_eq_iUnion_splitSet l.length b)
      _ = _ := integral_iUnion_fintype (fun i => measurableSet_splitSet l.length b i)
          (pairwise_disjoint_splitSet l.length b) fun _ => hint.mono_set fun _ hτ => hτ.1
  have h2 : ∀ i : Fin (l.length + 1), ∫ τ in splitSet l.length b i, P.wordIntegrand l.get τ =
      ∑ k : Fin (l.length + 1),
        ∫ τ in splitSet l.length b i ∩ splitSet l.length a k, P.wordIntegrand l.get τ := by
    intro i
    have hae : splitSet l.length b i =ᵐ[volume]
        ⋃ k : Fin (l.length + 1), splitSet l.length b i ∩ splitSet l.length a k := by
      rw [← inter_iUnion]
      have h5 := (ae_eq_refl (splitSet l.length b i)).inter (ae_eq_iUnion_splitSet l.length a)
      rwa [inter_eq_left.2 fun _ hτ => hτ.1] at h5
    calc ∫ τ in splitSet l.length b i, P.wordIntegrand l.get τ
        = ∫ τ in ⋃ k : Fin (l.length + 1), splitSet l.length b i ∩ splitSet l.length a k,
            P.wordIntegrand l.get τ := setIntegral_congr_set hae
      _ = _ := integral_iUnion_fintype
          (fun k => (measurableSet_splitSet l.length b i).inter
            (measurableSet_splitSet l.length a k))
          (fun k k' hkk' => (pairwise_disjoint_splitSet l.length a hkk').mono
            inter_subset_right inter_subset_right)
          fun _ => hint.mono_set fun _ hτ => hτ.1.1
  have h3 : ∀ i k : Fin (l.length + 1),
      ∫ τ in splitSet l.length b i ∩ splitSet l.length a k, P.wordIntegrand l.get τ =
        if (i : ℕ) ≤ k then
          (P.clipBelow b).wordIntegral (l.take i).get *
            ((P.clipBelow a).clipAbove b).wordIntegral ((l.drop i).take (k - i)).get *
            (P.clipAbove a).wordIntegral (l.drop k).get
        else 0 := by
    intro i k
    by_cases hik : (i : ℕ) ≤ k
    · rw [if_pos hik, splitSet_inter_splitSet l.length hab i k]
      have hi : (i : ℕ) ≤ l.length := Nat.lt_succ_iff.mp i.is_lt
      have hk : (k : ℕ) ≤ l.length := Nat.lt_succ_iff.mp k.is_lt
      have hl : l = l.take i ++ (l.drop i).take (k - i) ++ l.drop k := by
        have h4 : (l.drop i).drop (k - i) = l.drop k := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [List.append_assoc, ← h4, List.take_append_drop, List.take_append_drop]
      have hu : (l.take i).length = i := by
        rw [List.length_take]
        exact min_eq_left hi
      have hz : (l.take i).length + ((l.drop i).take (k - i)).length = k := by
        rw [hu, List.length_take, List.length_drop]
        omega
      exact P.setIntegral_wordIntegrand_of_eq_append hl hu hz hab.le
    · rw [if_neg hik, splitSet_inter_splitSet_of_lt l.length hab i k (not_le.1 hik)]
      exact setIntegral_empty
  rw [h1]
  simp_rw [h2, h3]
  unfold slabIndex
  rw [Finset.sum_filter, Finset.sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range (l.length + 1),
    if i ≤ k then (P.clipBelow b).wordIntegral (l.take i).get *
        ((P.clipBelow a).clipAbove b).wordIntegral ((l.drop i).take (k - i)).get *
        (P.clipAbove a).wordIntegral (l.drop k).get else 0) (l.length + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k =>
    if (i : ℕ) ≤ k then (P.clipBelow b).wordIntegral (l.take i).get *
        ((P.clipBelow a).clipAbove b).wordIntegral ((l.drop i).take (k - i)).get *
        (P.clipAbove a).wordIntegral (l.drop k).get else 0) (l.length + 1)]

end Invariance

end Kontsevich

end
