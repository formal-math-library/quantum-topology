/-
Fubini for the iterated integral of a word cut into three parts by two levels.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSplit

/-!
# The iterated integral of a word over the sequences sorted by two levels

Two levels `a ≤ b` sort a strictly decreasing sequence of heights into the heights above `b`,
the heights between `a` and `b` and the heights below `a`.  The integral of the integrand of a
word over the sequences with given numbers of heights of the three kinds is the product of the
iterated integrals of the three parts of the word in the parts of the picture above `b`, between
`a` and `b` and below `a`.

## Main results

* `Kontsevich.Invariance.ofFn_wordTake`, `ofFn_wordDrop`: the lists of letters of the first
  letters of a word and of the others.
* `Picture.wordIntegral_congr_ofFn`: the iterated integral of a word depends only on its list of
  letters.
* `Picture.setIntegral_slabSet`: the product formula for a word that is a function on `Fin m`.
* `Picture.setIntegral_wordIntegrand_append`: the product formula for a word `u ++ z ++ v` that
  is a list.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The list of the first `k` letters of a word is the list of the first `k` letters of its
list of letters. -/
theorem ofFn_wordTake {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin (m + 1)) :
    List.ofFn (wordTake w k) = (List.ofFn w).take k := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · have := k.is_lt
    simp
    omega
  · simp [wordTake]

/-- The list of the letters of a word from its letter number `k` on is the list of its letters
without the first `k`. -/
theorem ofFn_wordDrop {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin (m + 1)) :
    List.ofFn (wordDrop w k) = (List.ofFn w).drop k := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp
  · simp [wordDrop]

/-- The sequences of `m` heights that are strictly decreasing, with the first `k` heights above
the level `b`, the next `l` heights between the levels `a` and `b` and the others below `a`. -/
def slabSet (m : ℕ) (a b : ℝ) (k l : ℕ) : Set (Fin m → ℝ) :=
  {τ | StrictAnti τ ∧ (∀ j : Fin m, (j : ℕ) < k → b < τ j) ∧
    (∀ j : Fin m, k ≤ (j : ℕ) → (j : ℕ) < k + l → a < τ j ∧ τ j < b) ∧
    ∀ j : Fin m, k + l ≤ (j : ℕ) → τ j < a}

/-- The sequences with given numbers of heights above, between and below two levels form a
measurable set. -/
theorem measurableSet_slabSet (m : ℕ) (a b : ℝ) (k l : ℕ) : MeasurableSet (slabSet m a b k l) := by
  have h : slabSet m a b k l = {τ : Fin m → ℝ | StrictAnti τ} ∩
      ((⋂ j : Fin m, {τ | (j : ℕ) < k → b < τ j}) ∩
      ((⋂ j : Fin m, {τ | k ≤ (j : ℕ) → (j : ℕ) < k + l → a < τ j ∧ τ j < b}) ∩
      ⋂ j : Fin m, {τ | k + l ≤ (j : ℕ) → τ j < a})) := by
    ext τ
    simp only [slabSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  have hlt : ∀ (j : Fin m) (c : ℝ), MeasurableSet {τ : Fin m → ℝ | c < τ j} := fun j c =>
    measurableSet_lt measurable_const (measurable_pi_apply j)
  have hgt : ∀ (j : Fin m) (c : ℝ), MeasurableSet {τ : Fin m → ℝ | τ j < c} := fun j c =>
    measurableSet_lt (measurable_pi_apply j) measurable_const
  refine (measurableSet_strictAnti m).inter ((MeasurableSet.iInter fun j => ?_).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_)))
  · by_cases hj : (j : ℕ) < k
    · have h1 : {τ : Fin m → ℝ | (j : ℕ) < k → b < τ j} = {τ | b < τ j} :=
        Set.ext fun τ => ⟨fun h => h hj, fun h _ => h⟩
      rw [h1]
      exact hlt j b
    · have h1 : {τ : Fin m → ℝ | (j : ℕ) < k → b < τ j} = univ :=
        eq_univ_of_forall fun τ h => absurd h hj
      rw [h1]
      exact MeasurableSet.univ
  · by_cases hj : k ≤ (j : ℕ) ∧ (j : ℕ) < k + l
    · have h1 : {τ : Fin m → ℝ | k ≤ (j : ℕ) → (j : ℕ) < k + l → a < τ j ∧ τ j < b} =
          {τ | a < τ j} ∩ {τ | τ j < b} :=
        Set.ext fun τ => ⟨fun h => h hj.1 hj.2, fun h _ _ => h⟩
      rw [h1]
      exact (hlt j a).inter (hgt j b)
    · have h1 : {τ : Fin m → ℝ | k ≤ (j : ℕ) → (j : ℕ) < k + l → a < τ j ∧ τ j < b} = univ :=
        eq_univ_of_forall fun τ h1 h2 => absurd ⟨h1, h2⟩ hj
      rw [h1]
      exact MeasurableSet.univ
  · by_cases hj : k + l ≤ (j : ℕ)
    · have h1 : {τ : Fin m → ℝ | k + l ≤ (j : ℕ) → τ j < a} = {τ | τ j < a} :=
        Set.ext fun τ => ⟨fun h => h hj, fun h _ => h⟩
      rw [h1]
      exact hgt j a
    · have h1 : {τ : Fin m → ℝ | k + l ≤ (j : ℕ) → τ j < a} = univ :=
        eq_univ_of_forall fun τ h => absurd h hj
      rw [h1]
      exact MeasurableSet.univ

/-- A glued sequence is strictly decreasing with its first `k` heights above `b`, the next `l`
between `a` and `b` and the others below `a`, exactly if its first part is strictly decreasing
and above `b` and its second part is below `b`, strictly decreasing, with its first `l` heights
above `a` and the others below `a`. -/
theorem cutGlue_mem_slabSet_iff (m : ℕ) {a b : ℝ} (hab : a ≤ b) (k : Fin (m + 1))
    (l : Fin (m - k + 1)) (p : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    cutGlue m k p ∈ slabSet m a b k l ↔
      (StrictAnti p.1 ∧ ∀ i, b < p.1 i) ∧ (p.2 ∈ splitSet (m - k) a l ∧ ∀ i, p.2 i < b) := by
  have hsplit := cutGlue_mem_splitSet_iff m b k p
  have hval : ∀ i : Fin (m - k), cutGlue m k p ⟨k + i, by omega⟩ = p.2 i := fun i => by
    rw [← cutEquiv_inr]
    exact cutGlue_apply_cutEquiv m k p _
  constructor
  · rintro ⟨hanti, h1, h2, h3⟩
    have hmem : cutGlue m k p ∈ splitSet m b k := by
      refine ⟨hanti, fun j => ?_⟩
      by_cases hj : (j : ℕ) < k
      · rw [if_pos hj]
        exact h1 j hj
      · rw [if_neg hj]
        by_cases hj' : (j : ℕ) < k + l
        · exact (h2 j (not_lt.1 hj) hj').2
        · exact lt_of_lt_of_le (h3 j (not_lt.1 hj')) hab
    obtain ⟨hp1, hp2, hp2b⟩ := hsplit.1 hmem
    refine ⟨hp1, ⟨hp2, fun i => ?_⟩, hp2b⟩
    by_cases hi : (i : ℕ) < l
    · rw [if_pos hi, ← hval i]
      exact (h2 _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)).1
    · rw [if_neg hi, ← hval i]
      exact h3 _ (Nat.add_le_add_left (not_lt.1 hi) _)
  · rintro ⟨hp1, ⟨hp2, hside⟩, hp2b⟩
    obtain ⟨hanti, hb⟩ := hsplit.2 ⟨hp1, hp2, hp2b⟩
    refine ⟨hanti, fun j hj => ?_, fun j hj hj' => ?_, fun j hj => ?_⟩
    · have := hb j
      rwa [if_pos hj] at this
    · have hk : ¬ (j : ℕ) < k := not_lt.2 hj
      have h1 := hside ⟨j - k, by omega⟩
      rw [if_pos (show (j : ℕ) - k < l by omega)] at h1
      rw [cutGlue_apply_of_not_lt m k p j hk]
      exact ⟨h1, hp2b _⟩
    · have hk : ¬ (j : ℕ) < k := by omega
      have h1 := hside ⟨j - k, by omega⟩
      rw [if_neg (show ¬ (j : ℕ) - k < l by omega)] at h1
      rw [cutGlue_apply_of_not_lt m k p j hk]
      exact h1

namespace Picture

variable (M : Picture)

/-- The iterated integral of a word depends only on the list of its letters. -/
theorem wordIntegral_congr_ofFn {m m' : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (w' : Fin m' → Fin M.c × Fin M.c) (h : List.ofFn w = List.ofFn w') :
    M.wordIntegral w = M.wordIntegral w' := by
  have hm : m = m' := by simpa using congrArg List.length h
  subst hm
  rw [List.ofFn_injective h]

/-- Below a level `a ≤ b`, the part of the picture below `b` is the picture: the integrand of a
word in the part below `a` of the part below `b` is its integrand in the part below `a`. -/
theorem wordIntegrand_clipAbove_clipAbove {a b : ℝ} (hab : a ≤ b) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ) :
    ((M.clipAbove b).clipAbove a).wordIntegrand w τ = (M.clipAbove a).wordIntegrand w τ := by
  classical
  rw [(M.clipAbove b).wordIntegrand_clipAbove a w τ, M.wordIntegrand_clipAbove a w τ]
  by_cases h : ∀ j, τ j < a
  · rw [if_pos h, if_pos h, M.wordIntegrand_clipAbove b w τ,
      if_pos fun j => lt_of_lt_of_le (h j) hab]
  · rw [if_neg h, if_neg h]

/-- The integral of the integrand of a word over the strictly decreasing sequences with the first
`k` heights above a level `b`, the next `l` heights between the levels `a ≤ b` and the others
below `a` is the product of the iterated integrals of the first `k` letters in the part of the
picture above `b`, of the next `l` letters in the part between `a` and `b` and of the other
letters in the part below `a`. -/
theorem setIntegral_slabSet {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) {a b : ℝ} (hab : a ≤ b)
    (k : Fin (m + 1)) (l : Fin (m - k + 1)) :
    ∫ τ in slabSet m a b k l, M.wordIntegrand w τ =
      (M.clipBelow b).wordIntegral (wordTake w k) *
        ((M.clipBelow a).clipAbove b).wordIntegral (wordTake (wordDrop w k) l) *
        (M.clipAbove a).wordIntegral (wordDrop (wordDrop w k) l) := by
  classical
  have hpt : ∀ p : (Fin k → ℝ) × (Fin (m - k) → ℝ),
      (slabSet m a b k l).indicator (M.wordIntegrand w) (cutGlue m k p) =
        ({τ : Fin k → ℝ | StrictAnti τ}.indicator
          ((M.clipBelow b).wordIntegrand (wordTake w k)) p.1) *
        ((splitSet (m - k) a l).indicator
          ((M.clipAbove b).wordIntegrand (wordDrop w k)) p.2) := by
    intro p
    have hiff := cutGlue_mem_slabSet_iff m hab k l p
    by_cases h1 : StrictAnti p.1
    · by_cases h2 : p.2 ∈ splitSet (m - k) a l
      · rw [indicator_of_mem (show p.1 ∈ {τ : Fin k → ℝ | StrictAnti τ} from h1),
          indicator_of_mem h2,
          M.wordIntegrand_clipBelow b (wordTake w k), M.wordIntegrand_clipAbove b (wordDrop w k)]
        by_cases h3 : ∀ i, b < p.1 i
        · by_cases h4 : ∀ i, p.2 i < b
          · rw [indicator_of_mem (hiff.2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩), if_pos h3, if_pos h4,
              wordIntegrand_cutGlue]
          · rw [indicator_of_notMem (fun h => h4 (hiff.1 h).2.2), if_neg h4, mul_zero]
        · rw [indicator_of_notMem (fun h => h3 (hiff.1 h).1.2), if_neg h3, zero_mul]
      · rw [indicator_of_notMem (fun h => h2 (hiff.1 h).2.1), indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem (fun h => h1 (hiff.1 h).1.1),
        indicator_of_notMem (show p.1 ∉ {τ : Fin k → ℝ | StrictAnti τ} from h1), zero_mul]
  have hL : (M.clipBelow b).wordIntegral (wordTake w k) = ∫ x : Fin k → ℝ,
      {τ : Fin k → ℝ | StrictAnti τ}.indicator
        ((M.clipBelow b).wordIntegrand (wordTake w k)) x :=
    (integral_indicator (measurableSet_strictAnti _)).symm
  have hR : ((M.clipBelow a).clipAbove b).wordIntegral (wordTake (wordDrop w k) l) *
      (M.clipAbove a).wordIntegral (wordDrop (wordDrop w k) l) = ∫ y : Fin (m - k) → ℝ,
      (splitSet (m - k) a l).indicator ((M.clipAbove b).wordIntegrand (wordDrop w k)) y := by
    rw [integral_indicator (measurableSet_splitSet _ a l),
      (M.clipAbove b).setIntegral_splitSet (wordDrop w k) a l]
    congr 1
    unfold wordIntegral
    exact setIntegral_congr_fun (measurableSet_strictAnti _) fun τ _ =>
      (M.wordIntegrand_clipAbove_clipAbove hab _ τ).symm
  rw [mul_assoc, hL, hR, ← integral_prod_mul,
    ← integral_indicator (measurableSet_slabSet m a b k l),
    ← (measurePreserving_cutGlue m k).integral_comp'
      ((slabSet m a b k l).indicator (M.wordIntegrand w))]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- The integral of the integrand of a word `u ++ z ++ v` over the strictly decreasing sequences
of heights whose first part is above a level `b`, whose second part is between the levels
`a ≤ b` and whose third part is below `a` is the product of the iterated integrals of `u` in
the part of the picture above `b`, of `z` in the part between `a` and `b` and of `v` in the part
below `a`. -/
theorem setIntegral_wordIntegrand_append (P : Picture)
    (u z v : List (Fin P.c × Fin P.c)) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in {τ : Fin (u ++ z ++ v).length → ℝ | StrictAnti τ ∧
        (∀ j : Fin (u ++ z ++ v).length, (j : ℕ) < u.length → b < τ j) ∧
        (∀ j : Fin (u ++ z ++ v).length, u.length ≤ (j : ℕ) → (j : ℕ) < u.length + z.length →
          a < τ j ∧ τ j < b) ∧
        (∀ j : Fin (u ++ z ++ v).length, u.length + z.length ≤ (j : ℕ) → τ j < a)},
      P.wordIntegrand (u ++ z ++ v).get τ =
    (P.clipBelow b).wordIntegral u.get * ((P.clipBelow a).clipAbove b).wordIntegral z.get *
      (P.clipAbove a).wordIntegral v.get := by
  have hk : u.length < (u ++ z ++ v).length + 1 := by
    simp only [List.length_append]
    omega
  have hl : z.length < (u ++ z ++ v).length - u.length + 1 := by
    simp only [List.length_append]
    omega
  have key := P.setIntegral_slabSet (u ++ z ++ v).get hab ⟨u.length, hk⟩ ⟨z.length, hl⟩
  have hu : List.ofFn (wordTake (u ++ z ++ v).get ⟨u.length, hk⟩) = List.ofFn u.get := by
    rw [ofFn_wordTake, List.ofFn_get, List.ofFn_get]
    show List.take u.length (u ++ z ++ v) = u
    rw [List.append_assoc, List.take_left]
  have hz : List.ofFn (wordTake (wordDrop (u ++ z ++ v).get ⟨u.length, hk⟩) ⟨z.length, hl⟩) =
      List.ofFn z.get := by
    rw [ofFn_wordTake, ofFn_wordDrop, List.ofFn_get, List.ofFn_get]
    show List.take z.length (List.drop u.length (u ++ z ++ v)) = z
    rw [List.append_assoc, List.drop_left, List.take_left]
  have hv : List.ofFn (wordDrop (wordDrop (u ++ z ++ v).get ⟨u.length, hk⟩) ⟨z.length, hl⟩) =
      List.ofFn v.get := by
    rw [ofFn_wordDrop, ofFn_wordDrop, List.ofFn_get, List.ofFn_get]
    show List.drop z.length (List.drop u.length (u ++ z ++ v)) = v
    rw [List.append_assoc, List.drop_left, List.drop_left]
  rw [← (P.clipBelow b).wordIntegral_congr_ofFn _ _ hu,
    ← ((P.clipBelow a).clipAbove b).wordIntegral_congr_ofFn _ _ hz,
    ← (P.clipAbove a).wordIntegral_congr_ofFn _ _ hv]
  exact key

end Picture

end Invariance

end Kontsevich

end
