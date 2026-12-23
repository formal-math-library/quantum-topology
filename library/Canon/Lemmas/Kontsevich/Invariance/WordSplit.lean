/-
Fubini for the iterated integral of a word: peeling off the highest letter, splitting at a level.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Peeling and splitting the iterated integral of a word

The iterated integral of a word of pairs of edges of a picture is an integral over the strictly
decreasing sequences of heights.  Two forms of Fubini's theorem:

* the highest height is integrated last: the integral of the word is the integral, over the
  height `t` of the first letter, of the form of that letter times the integral of the other
  letters in the part of the picture below `t`;
* the heights are sorted by a level `a`: the integral of the word is the sum, over the number `k`
  of heights above `a`, of the integral of the first `k` letters in the part of the picture above
  `a` times the integral of the other letters in the part below `a`.

## Main definitions and results

* `Kontsevich.Invariance.wordTake`, `wordDrop`: the first `k` letters of a word, and the others.
* `Kontsevich.Invariance.cutGlue`: sequences of `m` numbers as pairs of a sequence of `k` and a
  sequence of `m - k` numbers, a measure preserving equivalence.
* `Kontsevich.Invariance.splitSet`: the strictly decreasing sequences with exactly the first `k`
  heights above a level.
* `Picture.wordIntegral_succ`: peeling off the highest letter.
* `Picture.wordIntegral_eq_sum_clip`: splitting at a level.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The first `k` letters of a word. -/
def wordTake {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin (m + 1)) : Fin k → α :=
  fun i => w (Fin.castLE (Nat.lt_succ_iff.mp k.is_lt) i)

/-- The letters of a word from its letter number `k` on. -/
def wordDrop {α : Type*} {m : ℕ} (w : Fin m → α) (k : Fin (m + 1)) : Fin (m - k) → α :=
  fun i => w ⟨k + i, by omega⟩

/-- A sequence of heights with a new first height is strictly decreasing exactly if the sequence
is, and all its heights are below the new one. -/
theorem strictAnti_cons_iff {m : ℕ} (t : ℝ) (τ : Fin m → ℝ) :
    StrictAnti (Fin.cons t τ : Fin (m + 1) → ℝ) ↔ StrictAnti τ ∧ ∀ j, τ j < t := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · have := h (Fin.succ_lt_succ_iff.2 hij)
      simpa using this
    · have := h (Fin.succ_pos j)
      simpa using this
  · rintro ⟨h1, h2⟩ a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ j => simpa using h2 j
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j => simpa using h1 (Fin.succ_lt_succ_iff.1 hab)

/-- The cut of the indices `0, …, m - 1` after the first `k`. -/
def cutEquiv (m : ℕ) (k : Fin (m + 1)) : Fin k ⊕ Fin (m - k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)))

/-- The cut sends the `i`-th index of the first part to the index `i`. -/
theorem cutEquiv_inl (m : ℕ) (k : Fin (m + 1)) (i : Fin k) :
    cutEquiv m k (Sum.inl i) = Fin.castLE (Nat.lt_succ_iff.mp k.is_lt) i := by
  ext
  simp [cutEquiv]

/-- The cut sends the `i`-th index of the second part to the index `k + i`. -/
theorem cutEquiv_inr (m : ℕ) (k : Fin (m + 1)) (i : Fin (m - k)) :
    cutEquiv m k (Sum.inr i) = ⟨k + i, by omega⟩ := by
  ext
  simp [cutEquiv]

/-- Gluing a sequence of `k` numbers and a sequence of `m - k` numbers to a sequence of `m`
numbers, as a measurable equivalence. -/
def cutGlue (m : ℕ) (k : Fin (m + 1)) : ((Fin k → ℝ) × (Fin (m - k) → ℝ)) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (m - k) => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) (cutEquiv m k))

/-- Gluing two sequences preserves the volume. -/
theorem measurePreserving_cutGlue (m : ℕ) (k : Fin (m + 1)) :
    MeasurePreserving (cutGlue m k) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin (m - k) => ℝ)).trans
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) (cutEquiv m k))

/-- The entries of a glued sequence are the entries of its two parts. -/
theorem cutGlue_apply_cutEquiv (m : ℕ) (k : Fin (m + 1)) (p : (Fin k → ℝ) × (Fin (m - k) → ℝ))
    (s : Fin k ⊕ Fin (m - k)) :
    cutGlue m k p (cutEquiv m k s) = Sum.elim p.1 p.2 s := by
  unfold cutGlue
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases s <;> rfl

/-- The entries of a glued sequence at the indices below `k` are those of its first part. -/
theorem cutGlue_apply_of_lt (m : ℕ) (k : Fin (m + 1)) (p : (Fin k → ℝ) × (Fin (m - k) → ℝ))
    (j : Fin m) (h : (j : ℕ) < k) : cutGlue m k p j = p.1 ⟨j, h⟩ := by
  have hj : j = cutEquiv m k (Sum.inl ⟨j, h⟩) := by
    rw [cutEquiv_inl]
    exact Fin.ext (by simp)
  exact (congrArg (cutGlue m k p) hj).trans (cutGlue_apply_cutEquiv m k p _)

/-- The entries of a glued sequence at the indices from `k` on are those of its second part. -/
theorem cutGlue_apply_of_not_lt (m : ℕ) (k : Fin (m + 1)) (p : (Fin k → ℝ) × (Fin (m - k) → ℝ))
    (j : Fin m) (h : ¬ (j : ℕ) < k) : cutGlue m k p j = p.2 ⟨j - k, by omega⟩ := by
  have hj : j = cutEquiv m k (Sum.inr ⟨j - k, by omega⟩) := by
    rw [cutEquiv_inr]
    exact Fin.ext (by simp; omega)
  exact (congrArg (cutGlue m k p) hj).trans (cutGlue_apply_cutEquiv m k p _)

/-- The strictly decreasing sequences of `m` heights whose first `k` heights are above the level
`a` and whose other heights are below it. -/
def splitSet (m : ℕ) (a : ℝ) (k : Fin (m + 1)) : Set (Fin m → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j : Fin m, if (j : ℕ) < k then a < τ j else τ j < a}

/-- The sequences with exactly the first `k` heights above a level form a measurable set. -/
theorem measurableSet_splitSet (m : ℕ) (a : ℝ) (k : Fin (m + 1)) :
    MeasurableSet (splitSet m a k) := by
  have h : splitSet m a k = {τ : Fin m → ℝ | StrictAnti τ} ∩
      ⋂ j : Fin m, {τ | if (j : ℕ) < k then a < τ j else τ j < a} := by
    ext τ
    simp only [splitSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine (measurableSet_strictAnti m).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : (j : ℕ) < k
  · simp only [hj, if_true]
    exact measurableSet_lt measurable_const (measurable_pi_apply j)
  · simp only [hj, if_false]
    exact measurableSet_lt (measurable_pi_apply j) measurable_const

/-- Sequences with different numbers of heights above a level are different. -/
theorem pairwise_disjoint_splitSet (m : ℕ) (a : ℝ) :
    Pairwise (Function.onFun Disjoint (splitSet m a)) := by
  have key : ∀ k k' : Fin (m + 1), k < k' → Disjoint (splitSet m a k) (splitSet m a k') := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    rintro τ ⟨-, h1⟩ ⟨-, h2⟩
    have hkm : (k : ℕ) < m := lt_of_lt_of_le hkk' (Nat.lt_succ_iff.mp k'.is_lt)
    have h3 := h1 ⟨k, hkm⟩
    have h4 := h2 ⟨k, hkm⟩
    rw [if_neg (lt_irrefl _)] at h3
    rw [if_pos (show ((⟨k, hkm⟩ : Fin m) : ℕ) < k' from hkk')] at h4
    exact lt_asymm h3 h4
  intro k k' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k k' h
  · exact (key k' k h).symm

/-- Almost every strictly decreasing sequence of heights has, for some `k`, its first `k`
heights above the level `a` and the others below it. -/
theorem ae_eq_iUnion_splitSet (m : ℕ) (a : ℝ) :
    {τ : Fin m → ℝ | StrictAnti τ} =ᵐ[volume] ⋃ k : Fin (m + 1), splitSet m a k := by
  have hnull : (volume : Measure (Fin m → ℝ)) (⋃ j : Fin m, {τ : Fin m → ℝ | τ j = a}) = 0 :=
    (measure_iUnion_null_iff).2 fun j =>
      Measure.pi_hyperplane (fun _ : Fin m => (volume : Measure ℝ)) j a
  have hsub : (⋃ k : Fin (m + 1), splitSet m a k) ⊆ {τ : Fin m → ℝ | StrictAnti τ} :=
    iUnion_subset fun k τ hτ => hτ.1
  have hdiff : {τ : Fin m → ℝ | StrictAnti τ} \ (⋃ k : Fin (m + 1), splitSet m a k) ⊆
      ⋃ j : Fin m, {τ : Fin m → ℝ | τ j = a} := by
    rintro τ ⟨hτ, hnot⟩
    by_contra hne
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hne
    apply hnot
    have hex : ∃ n : ℕ, ∀ j : Fin m, n ≤ (j : ℕ) → τ j < a :=
      ⟨m, fun j hj => absurd j.is_lt (not_lt.2 hj)⟩
    classical
    have hle : Nat.find hex ≤ m := Nat.find_min' hex fun j hj => absurd j.is_lt (not_lt.2 hj)
    refine mem_iUnion.2 ⟨⟨Nat.find hex, Nat.lt_succ_iff.2 hle⟩, hτ, fun j => ?_⟩
    by_cases hj : (j : ℕ) < Nat.find hex
    · rw [if_pos hj]
      have h1 := Nat.find_min hex hj
      push Not at h1
      obtain ⟨j', hjj', hj'⟩ := h1
      have h2 : a < τ j' := lt_of_le_of_ne hj' (Ne.symm (hne j'))
      exact lt_of_lt_of_le h2 (hτ.antitone hjj')
    · rw [if_neg hj]
      exact Nat.find_spec hex j (not_lt.1 hj)
  exact ae_eq_set.2 ⟨measure_mono_null hdiff hnull, by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩

/-- A glued sequence is strictly decreasing with its first `k` heights above the level `a` and
the others below, exactly if its two parts are strictly decreasing, the first above `a` and the
second below. -/
theorem cutGlue_mem_splitSet_iff (m : ℕ) (a : ℝ) (k : Fin (m + 1))
    (p : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    cutGlue m k p ∈ splitSet m a k ↔
      (StrictAnti p.1 ∧ ∀ i, a < p.1 i) ∧ (StrictAnti p.2 ∧ ∀ i, p.2 i < a) := by
  constructor
  · rintro ⟨hanti, hside⟩
    have hx : ∀ i : Fin k, cutGlue m k p (cutEquiv m k (Sum.inl i)) = p.1 i := fun i =>
      cutGlue_apply_cutEquiv m k p _
    have hy : ∀ i : Fin (m - k), cutGlue m k p (cutEquiv m k (Sum.inr i)) = p.2 i := fun i =>
      cutGlue_apply_cutEquiv m k p _
    refine ⟨⟨fun i i' hii' => ?_, fun i => ?_⟩, ⟨fun i i' hii' => ?_, fun i => ?_⟩⟩
    · rw [← hx i, ← hx i']
      refine hanti ?_
      rw [cutEquiv_inl, cutEquiv_inl]
      exact hii'
    · have h1 := hside (cutEquiv m k (Sum.inl i))
      rw [if_pos (by rw [cutEquiv_inl]; exact i.is_lt), hx] at h1
      exact h1
    · rw [← hy i, ← hy i']
      refine hanti ?_
      rw [cutEquiv_inr, cutEquiv_inr]
      exact Fin.mk_lt_mk.2 (Nat.add_lt_add_left hii' _)
    · have h1 := hside (cutEquiv m k (Sum.inr i))
      rw [if_neg (by rw [cutEquiv_inr]; exact not_lt.2 (Nat.le_add_right _ _)), hy] at h1
      exact h1
  · rintro ⟨⟨hx, hxa⟩, ⟨hy, hya⟩⟩
    refine ⟨fun j j' hjj' => ?_, fun j => ?_⟩
    · have hlt : (j : ℕ) < j' := hjj'
      by_cases h' : (j' : ℕ) < k
      · have h : (j : ℕ) < k := hlt.trans h'
        rw [cutGlue_apply_of_lt m k p j h, cutGlue_apply_of_lt m k p j' h']
        exact hx (Fin.mk_lt_mk.2 hlt)
      · by_cases h : (j : ℕ) < k
        · rw [cutGlue_apply_of_lt m k p j h, cutGlue_apply_of_not_lt m k p j' h']
          exact (hya _).trans (hxa _)
        · rw [cutGlue_apply_of_not_lt m k p j h, cutGlue_apply_of_not_lt m k p j' h']
          exact hy (Fin.mk_lt_mk.2 (by omega))
    · by_cases h : (j : ℕ) < k
      · rw [if_pos h, cutGlue_apply_of_lt m k p j h]
        exact hxa _
      · rw [if_neg h, cutGlue_apply_of_not_lt m k p j h]
        exact hya _

namespace Picture

variable (M : Picture)

open Classical in
/-- The integrand of a word in the part of a picture below a height `t` is its integrand in the
picture at the sequences of heights below `t`, and zero at the others. -/
theorem wordIntegrand_clipAbove (t : ℝ) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) :
    (M.clipAbove t).wordIntegrand w τ = if ∀ j, τ j < t then M.wordIntegrand w τ else 0 := by
  have hiff : ∀ (e : Fin M.c) (s : ℝ), s < t → ((M.clipAbove t).Alive e s ↔ M.Alive e s) := by
    intro e s hs
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, lt_min h2 hs⟩
  by_cases h : ∀ j, τ j < t
  · rw [if_pos h]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    exact if_congr (and_congr (hiff _ _ (h j)) (hiff _ _ (h j))) rfl rfl
  · rw [if_neg h]
    rw [not_forall] at h
    obtain ⟨j, hj⟩ := h
    unfold wordIntegrand
    refine Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun hal => hj ?_)
    exact lt_of_lt_of_le hal.1.2 (min_le_right _ _)

open Classical in
/-- The integrand of a word in the part of a picture above a height `a` is its integrand in the
picture at the sequences of heights above `a`, and zero at the others. -/
theorem wordIntegrand_clipBelow (a : ℝ) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) :
    (M.clipBelow a).wordIntegrand w τ = if ∀ j, a < τ j then M.wordIntegrand w τ else 0 := by
  have hiff : ∀ (e : Fin M.c) (s : ℝ), a < s → ((M.clipBelow a).Alive e s ↔ M.Alive e s) := by
    intro e s hs
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨max_lt h1 hs, h2⟩
  by_cases h : ∀ j, a < τ j
  · rw [if_pos h]
    unfold wordIntegrand
    refine Finset.prod_congr rfl fun j _ => ?_
    exact if_congr (and_congr (hiff _ _ (h j)) (hiff _ _ (h j))) rfl rfl
  · rw [if_neg h]
    rw [not_forall] at h
    obtain ⟨j, hj⟩ := h
    unfold wordIntegrand
    refine Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun hal => hj ?_)
    exact lt_of_le_of_lt (le_max_right _ _) hal.1.1

open Classical in
/-- The iterated integral of a word in the part of a picture below a height `t` is the integral
of its integrand in the picture over the strictly decreasing sequences of heights below `t`. -/
theorem wordIntegral_clipAbove (t : ℝ) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) :
    (M.clipAbove t).wordIntegral w = ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
      if ∀ j, τ j < t then M.wordIntegrand w τ else 0 := by
  unfold wordIntegral
  exact setIntegral_congr_fun (measurableSet_strictAnti m) fun τ _ =>
    M.wordIntegrand_clipAbove t w τ

open Classical in
/-- **Peeling off the highest letter.**  If the integrand of a word of `m + 1` letters is
integrable over the strictly decreasing sequences of heights, then the iterated integral of the
word is the integral, over the common heights `t` of the two edges of the first letter, of the
form of that letter times the iterated integral of the other letters in the part of the picture
below `t`. -/
theorem wordIntegral_succ {m : ℕ} (w : Fin (m + 1) → Fin M.c × Fin M.c)
    (hint : IntegrableOn (M.wordIntegrand w) {τ : Fin (m + 1) → ℝ | StrictAnti τ} volume) :
    M.wordIntegral w =
      ∫ t in {t | M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t},
        M.form (w 0) t * (M.clipAbove t).wordIntegral (Fin.tail w) := by
  have hSm : MeasurableSet {τ : Fin (m + 1) → ℝ | StrictAnti τ} := measurableSet_strictAnti (m + 1)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm e
  have hsymm : ∀ (t : ℝ) (τ : Fin m → ℝ), e.symm (t, τ) = Fin.cons t τ := fun t τ =>
    Fin.insertNth_zero' t τ
  -- change of variables and Fubini
  have h1 : M.wordIntegral w = ∫ p : ℝ × (Fin m → ℝ),
      ({τ : Fin (m + 1) → ℝ | StrictAnti τ}.indicator (M.wordIntegrand w)) (e.symm p) := by
    unfold wordIntegral
    rw [← integral_indicator hSm]
    exact (hmp.integral_comp' _).symm
  have hI : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      ({τ : Fin (m + 1) → ℝ | StrictAnti τ}.indicator (M.wordIntegrand w)) (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 (hint.integrable_indicator hSm)
  rw [h1, ← integral_indicator (M.isOpen_alive (w 0).1 (w 0).2).measurableSet]
  refine (integral_prod _ hI).trans (integral_congr_ae (Eventually.of_forall fun t => ?_))
  -- the inner integral
  have hW : ∀ τ : Fin m → ℝ, M.wordIntegrand w (Fin.cons t τ) =
      (if M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t then M.form (w 0) t else 0) *
        M.wordIntegrand (Fin.tail w) τ := by
    intro τ
    unfold wordIntegrand
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rfl
  have key : ∫ τ : Fin m → ℝ, ({τ : Fin (m + 1) → ℝ | StrictAnti τ}.indicator
      (M.wordIntegrand w)) (e.symm (t, τ)) =
      (if M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t then M.form (w 0) t else 0) *
        (M.clipAbove t).wordIntegral (Fin.tail w) := by
    rw [M.wordIntegral_clipAbove t (Fin.tail w),
      ← integral_indicator (measurableSet_strictAnti m), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    show ({τ : Fin (m + 1) → ℝ | StrictAnti τ}.indicator (M.wordIntegrand w)) (e.symm (t, τ)) =
      (if M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t then M.form (w 0) t else 0) *
        ({τ : Fin m → ℝ | StrictAnti τ}.indicator
          (fun τ => if ∀ j, τ j < t then M.wordIntegrand (Fin.tail w) τ else 0)) τ
    rw [hsymm]
    by_cases h2 : StrictAnti τ
    · by_cases h3 : ∀ j, τ j < t
      · rw [indicator_of_mem (show Fin.cons t τ ∈ {τ : Fin (m + 1) → ℝ | StrictAnti τ} from
          (strictAnti_cons_iff t τ).2 ⟨h2, h3⟩),
          indicator_of_mem (show τ ∈ {τ : Fin m → ℝ | StrictAnti τ} from h2), if_pos h3, hW]
      · rw [indicator_of_notMem (show Fin.cons t τ ∉ {τ : Fin (m + 1) → ℝ | StrictAnti τ} from
          fun h => h3 ((strictAnti_cons_iff t τ).1 h).2),
          indicator_of_mem (show τ ∈ {τ : Fin m → ℝ | StrictAnti τ} from h2), if_neg h3,
          mul_zero]
    · rw [indicator_of_notMem (show Fin.cons t τ ∉ {τ : Fin (m + 1) → ℝ | StrictAnti τ} from
        fun h => h2 ((strictAnti_cons_iff t τ).1 h).1),
        indicator_of_notMem (show τ ∉ {τ : Fin m → ℝ | StrictAnti τ} from h2), mul_zero]
  show ∫ τ : Fin m → ℝ, ({τ : Fin (m + 1) → ℝ | StrictAnti τ}.indicator (M.wordIntegrand w))
      (e.symm (t, τ)) =
    {t | M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t}.indicator
      (fun t => M.form (w 0) t * (M.clipAbove t).wordIntegral (Fin.tail w)) t
  rw [key]
  by_cases ht : M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t
  · rw [if_pos ht, indicator_of_mem (show t ∈ {t | M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t} from ht)]
  · rw [if_neg ht,
      indicator_of_notMem (show t ∉ {t | M.Alive (w 0).1 t ∧ M.Alive (w 0).2 t} from ht), zero_mul]

/-- The integrand of a word at a glued sequence of heights is the product of the integrands of
the first `k` letters and of the other letters at the two parts of the sequence. -/
theorem wordIntegrand_cutGlue {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (k : Fin (m + 1))
    (p : (Fin k → ℝ) × (Fin (m - k) → ℝ)) :
    M.wordIntegrand w (cutGlue m k p) =
      M.wordIntegrand (wordTake w k) p.1 * M.wordIntegrand (wordDrop w k) p.2 := by
  classical
  unfold wordIntegrand
  rw [← Equiv.prod_comp (cutEquiv m k), Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [cutGlue_apply_cutEquiv, cutEquiv_inl]
    rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [cutGlue_apply_cutEquiv, cutEquiv_inr]
    rfl

/-- The integral of the integrand of a word over the strictly decreasing sequences with the first
`k` heights above a level `a` and the others below is the product of the iterated integral of
the first `k` letters in the part of the picture above `a` and of the iterated integral of the
other letters in the part below `a`. -/
theorem setIntegral_splitSet {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ)
    (k : Fin (m + 1)) :
    ∫ τ in splitSet m a k, M.wordIntegrand w τ =
      (M.clipBelow a).wordIntegral (wordTake w k) *
        (M.clipAbove a).wordIntegral (wordDrop w k) := by
  classical
  have hpt : ∀ p : (Fin k → ℝ) × (Fin (m - k) → ℝ),
      (splitSet m a k).indicator (M.wordIntegrand w) (cutGlue m k p) =
        ({τ : Fin k → ℝ | StrictAnti τ}.indicator
          ((M.clipBelow a).wordIntegrand (wordTake w k)) p.1) *
        ({τ : Fin (m - k) → ℝ | StrictAnti τ}.indicator
          ((M.clipAbove a).wordIntegrand (wordDrop w k)) p.2) := by
    intro p
    have hiff := cutGlue_mem_splitSet_iff m a k p
    by_cases h1 : StrictAnti p.1
    · by_cases h2 : StrictAnti p.2
      · rw [indicator_of_mem (show p.1 ∈ {τ : Fin k → ℝ | StrictAnti τ} from h1),
          indicator_of_mem (show p.2 ∈ {τ : Fin (m - k) → ℝ | StrictAnti τ} from h2),
          M.wordIntegrand_clipBelow a (wordTake w k), M.wordIntegrand_clipAbove a (wordDrop w k)]
        by_cases h3 : ∀ i, a < p.1 i
        · by_cases h4 : ∀ i, p.2 i < a
          · rw [indicator_of_mem (hiff.2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩), if_pos h3, if_pos h4,
              wordIntegrand_cutGlue]
          · rw [indicator_of_notMem (fun h => h4 (hiff.1 h).2.2), if_neg h4, mul_zero]
        · rw [indicator_of_notMem (fun h => h3 (hiff.1 h).1.2), if_neg h3, zero_mul]
      · rw [indicator_of_notMem (fun h => h2 (hiff.1 h).2.1),
          indicator_of_notMem (show p.2 ∉ {τ : Fin (m - k) → ℝ | StrictAnti τ} from h2), mul_zero]
    · rw [indicator_of_notMem (fun h => h1 (hiff.1 h).1.1),
        indicator_of_notMem (show p.1 ∉ {τ : Fin k → ℝ | StrictAnti τ} from h1), zero_mul]
  have hL : (M.clipBelow a).wordIntegral (wordTake w k) = ∫ x : Fin k → ℝ,
      {τ : Fin k → ℝ | StrictAnti τ}.indicator
        ((M.clipBelow a).wordIntegrand (wordTake w k)) x :=
    (integral_indicator (measurableSet_strictAnti _)).symm
  have hR : (M.clipAbove a).wordIntegral (wordDrop w k) = ∫ y : Fin (m - k) → ℝ,
      {τ : Fin (m - k) → ℝ | StrictAnti τ}.indicator
        ((M.clipAbove a).wordIntegrand (wordDrop w k)) y :=
    (integral_indicator (measurableSet_strictAnti _)).symm
  rw [hL, hR, ← integral_prod_mul, ← integral_indicator (measurableSet_splitSet m a k),
    ← (measurePreserving_cutGlue m k).integral_comp'
      ((splitSet m a k).indicator (M.wordIntegrand w))]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- **Splitting at a level.**  If the integrand of a word is integrable over the strictly
decreasing sequences of heights, then the iterated integral of the word is the sum, over the
number `k` of letters above a level `a`, of the iterated integral of the first `k` letters in the
part of the picture above `a` times the iterated integral of the other letters in the part
below `a`. -/
theorem wordIntegral_eq_sum_clip {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (a : ℝ)
    (hint : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume) :
    M.wordIntegral w =
      ∑ k : Fin (m + 1), (M.clipBelow a).wordIntegral (wordTake w k) *
        (M.clipAbove a).wordIntegral (wordDrop w k) :=
  calc M.wordIntegral w = ∫ τ in ⋃ k : Fin (m + 1), splitSet m a k, M.wordIntegrand w τ :=
        setIntegral_congr_set (ae_eq_iUnion_splitSet m a)
    _ = ∑ k : Fin (m + 1), ∫ τ in splitSet m a k, M.wordIntegrand w τ :=
        integral_iUnion_fintype (fun k => measurableSet_splitSet m a k)
          (pairwise_disjoint_splitSet m a) fun _ => hint.mono_set fun _ hτ => hτ.1
    _ = _ := Finset.sum_congr rfl fun k _ => M.setIntegral_splitSet w a k

end Picture

end Invariance

end Kontsevich

end
