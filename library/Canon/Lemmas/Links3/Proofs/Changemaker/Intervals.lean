import Canon.Lemmas.Greene.Interval
import Canon.Lemmas.Links3.Proofs.Changemaker.LinearLattice
import Canon.Published3.Changemaker.Intervals

/-!
# Intervals of sums of linear lattices

Some proofs present a sum of linear lattices on the positions `0, …, N`, some of which are gaps, and
give an interval by its first position and the one after its last. A numbering of the generators of
the sum by the positions between gaps turns these into the official intervals, which are sets of
generators, with the same vectors and the same relations. Only `SharesEnd` of the proofs does not
ask for distinct intervals.

## Main results

* `Published3.Links.LinearIntervals.exists_isNumbering`: there is a numbering.
* `Published3.Links.LinearIntervals.intervalEquiv`: the intervals.
* `Published3.Links.LinearIntervals.coordEquiv_vertexSum`: their vectors.
* `Published3.Links.LinearIntervals.consecutive_iff`, `sharesEnd_iff`, `abuts_iff`, `distant_iff`:
  the relations of two intervals.
-/

open Function

namespace Published3.Links.LinearIntervals

open Greene Greene.LinearLatticeData

variable {D : LinearLatticeData} {m : ℕ} {n : Fin m → ℕ} {p : (Σ k, Fin (n k)) → ℕ}

/-- The generators of a sum of linear lattices are numbered by the positions that are not gaps, and
neighbours are next to each other. -/
structure IsNumbering (D : LinearLatticeData) (p : (Σ k, Fin (n k)) → ℕ) : Prop where
  injective : Injective p
  mem_range_iff (j : ℕ) : j ∈ Set.range p ↔ ¬ D.gap j ∧ j < D.length
  succ_eq_iff (s t : Σ k, Fin (n k)) : p s + 1 = p t ↔ s.1 = t.1 ∧ (s.2 : ℕ) + 1 = t.2

/-- **The numbering.** The generators of the run after the gap `k` are numbered by the positions
`k + 1, k + 2, …` up to the next gap. -/
theorem exists_isNumbering (D : LinearLatticeData) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (p : (Σ k, Fin (n k)) → ℕ), IsNumbering D p := by
  classical
  have hex (k : Fin D.length) : ∃ j, (k : ℕ) < j ∧ D.gap j := ⟨D.length, k.2, D.gap_length⟩
  let n (k : Fin D.length) : ℕ := if D.gap k then Nat.find (hex k) - k - 1 else 0
  let p (s : Σ k, Fin (n k)) : ℕ := s.1 + 1 + s.2
  have hn (s : Σ k, Fin (n k)) : D.gap s.1 ∧ p s < Nat.find (hex s.1) := by
    have h := s.2.2
    by_cases hs : D.gap s.1
    · simp only [n, if_pos hs] at h
      exact ⟨hs, by simp only [p]; omega⟩
    · simp [n, if_neg hs] at h
  have hlt {s t : Σ k, Fin (n k)} (h : s.1 < t.1) : p s + 1 < p t := by
    have h₁ := (hn s).2
    have h₂ := Nat.find_min' (hex s.1) ⟨h, (hn t).1⟩
    simp only [p] at h₁ ⊢
    omega
  have hsucc (s t : Σ k, Fin (n k)) (r : ℕ) (hr : r ≤ 1) :
      p s + r = p t ↔ s.1 = t.1 ∧ (s.2 : ℕ) + r = t.2 := by
    rcases lt_trichotomy s.1 t.1 with h | h | h
    · have := hlt h
      exact iff_of_false (by omega) fun h' => h.ne h'.1
    · simp only [p, h, true_and]
      omega
    · have := hlt h
      exact iff_of_false (by omega) fun h' => h.ne' h'.1
  refine ⟨D.length, n, p, fun ⟨k, i⟩ ⟨l, j⟩ h => ?_, fun j => ⟨?_, fun h => ?_⟩,
    fun s t => hsucc s t 1 le_rfl⟩
  · obtain ⟨rfl, h⟩ := (hsucc _ _ 0 zero_le_one).1 h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
  · rintro ⟨s, rfl⟩
    refine ⟨fun hg => Nat.find_min (hex s.1) (hn s).2 ⟨?_, hg⟩,
      (hn s).2.trans_le (Nat.find_min' (hex s.1) ⟨s.1.2, D.gap_length⟩)⟩
    simp only [p]
    omega
  · have h₁ : D.gap (Nat.findGreatest D.gap j) := Nat.findGreatest_spec (Nat.zero_le j) D.gap_zero
    have h₂ : Nat.findGreatest D.gap j < j :=
      (Nat.findGreatest_le j).lt_of_ne fun h' => h.1 (h' ▸ h₁)
    let k : Fin D.length := ⟨Nat.findGreatest D.gap j, h₂.trans h.2⟩
    have h₃ : j < Nat.find (hex k) := (Nat.lt_find_iff _ _).2 fun i hi h' =>
      (Nat.le_findGreatest hi h'.2).not_gt h'.1
    refine ⟨⟨k, ⟨j - k - 1, ?_⟩⟩, ?_⟩
    · simp only [n, k, if_pos h₁]
      omega
    · simp only [p, k]
      omega

/-- The generators of an interval. -/
def generators (p : (Σ k, Fin (n k)) → ℕ) (I : D.Interval) : Finset (Σ k, Fin (n k)) :=
  {s | I.left ≤ p s ∧ p s < I.right}

theorem mem_generators {I : D.Interval} {s : Σ k, Fin (n k)} :
    s ∈ generators p I ↔ I.left ≤ p s ∧ p s < I.right := by
  simp [generators]

namespace IsNumbering

variable (hp : IsNumbering D p)
include hp

/-- The generators of a summand follow one another. -/
theorem apply_add {k : Fin m} (i j : Fin (n k)) : p ⟨k, i⟩ + j = p ⟨k, j⟩ + i := by
  have key : ∀ (j : ℕ) (hj : j < n k), p ⟨k, ⟨j, hj⟩⟩ = p ⟨k, ⟨0, by omega⟩⟩ + j := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← (hp.succ_eq_iff ⟨k, ⟨j, by omega⟩⟩ ⟨k, ⟨j + 1, hj⟩⟩).2 ⟨rfl, rfl⟩, ih, add_assoc]
  have h₁ := key i i.2
  have h₂ := key j j.2
  simp only [Fin.eta] at h₁ h₂
  omega

/-- An interval begins and ends with a generator of the same summand. -/
theorem exists_ends (I : D.Interval) : ∃ (k : Fin m) (i j : Fin (n k)),
    I.left = p ⟨k, i⟩ ∧ I.right = p ⟨k, j⟩ + 1 := by
  have hI := I.isInterval
  have hr : ∀ r, I.left + r < I.right → I.left + r ∈ Set.range p := fun r h =>
    (hp.mem_range_iff _).2 ⟨hI.2.2 _ (Nat.le_add_right _ _) h, h.trans_le hI.2.1⟩
  obtain ⟨⟨k, i⟩, hi⟩ := hr 0 hI.1
  have key : ∀ r, I.left + r < I.right → ∃ j : Fin (n k), (j : ℕ) = i + r ∧ p ⟨k, j⟩ = I.left + r :=
    fun r => by
      induction r with
      | zero => exact fun _ => ⟨i, rfl, hi⟩
      | succ r ih =>
        intro h
        obtain ⟨j, hj, e⟩ := ih (by omega)
        obtain ⟨⟨l, t⟩, ht⟩ := hr (r + 1) h
        obtain ⟨rfl, h'⟩ := (hp.succ_eq_iff ⟨k, j⟩ ⟨l, t⟩).1 (by omega)
        exact ⟨t, by simp only at h'; omega, ht⟩
  have := hI.1
  obtain ⟨j, hj, e⟩ := key (I.right - 1 - I.left) (by omega)
  exact ⟨k, i, j, hi.symm, by omega⟩

/-- The generators between two generators of a summand. -/
theorem mem_map_Icc_iff {k : Fin m} {i j : Fin (n k)} {s : Σ k, Fin (n k)} :
    s ∈ (Finset.Icc i j).map (Embedding.sigmaMk k) ↔ p ⟨k, i⟩ ≤ p s ∧ p s ≤ p ⟨k, j⟩ := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := Finset.mem_Icc.1 ht
    have h₁ := hp.apply_add i t
    have h₂ := hp.apply_add t j
    simp only [Fin.le_def] at h
    simp only [Embedding.sigmaMk_apply]
    omega
  · intro h
    have h₁ := hp.apply_add i j
    have ht : i + (p s - p ⟨k, i⟩) < n k := by omega
    have h₂ := hp.apply_add i ⟨_, ht⟩
    have e : p ⟨k, ⟨_, ht⟩⟩ = p s := by
      simp only at h₂
      omega
    refine ⟨⟨_, ht⟩, Finset.mem_Icc.2 ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩, hp.injective e⟩
    all_goals simp only; omega

/-- The ends of an interval as a set of generators. -/
theorem isIntervalFromTo_iff {I : D.Interval} {k : Fin m} {i j : Fin (n k)} :
    IsIntervalFromTo (generators p I) k i j ↔
      I.left = p ⟨k, i⟩ ∧ I.right = p ⟨k, j⟩ + 1 := by
  have key : ∀ {k : Fin m} {i j : Fin (n k)}, I.left = p ⟨k, i⟩ → I.right = p ⟨k, j⟩ + 1 →
      IsIntervalFromTo (generators p I) k i j := fun {k i j} h₁ h₂ => by
    have h := I.left_lt_right
    have h₃ := hp.apply_add i j
    refine ⟨Fin.le_def.2 (by omega), Finset.ext fun s => ?_⟩
    rw [mem_generators, hp.mem_map_Icc_iff, h₁, h₂, Nat.lt_succ_iff]
  refine ⟨fun ⟨hij, h⟩ => ?_, fun h => key h.1 h.2⟩
  obtain ⟨l, a, b, h₁, h₂⟩ := hp.exists_ends I
  obtain ⟨hab, h'⟩ := key h₁ h₂
  have e : ∀ s : Σ k, Fin (n k), p ⟨k, i⟩ ≤ p s ∧ p s ≤ p ⟨k, j⟩ ↔
      p ⟨l, a⟩ ≤ p s ∧ p s ≤ p ⟨l, b⟩ := fun s => by
    rw [← hp.mem_map_Icc_iff, ← hp.mem_map_Icc_iff, ← h, ← h']
  have h₃ := hp.apply_add i j
  have h₄ := hp.apply_add a b
  rw [Fin.le_def] at hij hab
  have h₅ := (e ⟨k, i⟩).1 ⟨le_rfl, by omega⟩
  have h₆ := (e ⟨k, j⟩).1 ⟨by omega, le_rfl⟩
  have h₇ := (e ⟨l, a⟩).2 ⟨le_rfl, by omega⟩
  have h₈ := (e ⟨l, b⟩).2 ⟨by omega, le_rfl⟩
  omega

/-- The generators of an interval are an official interval. -/
theorem isLinearInterval (I : D.Interval) : IsLinearInterval (generators p I) := by
  obtain ⟨k, i, j, h⟩ := hp.exists_ends I
  exact ⟨k, i, j, hp.isIntervalFromTo_iff.2 h⟩

theorem generators_injective : Injective (generators p : D.Interval → _) := fun I J h => by
  obtain ⟨k, i, j, h'⟩ := hp.exists_ends I
  obtain ⟨h₁, h₂⟩ := hp.isIntervalFromTo_iff.1 (h ▸ hp.isIntervalFromTo_iff.2 h')
  exact Interval.ext (h'.1.trans h₁.symm) (h'.2.trans h₂.symm)

/-- Every official interval consists of the generators of an interval. -/
theorem exists_generators_eq {T : Finset (Σ k, Fin (n k))} (hT : IsLinearInterval T) :
    ∃ I : D.Interval, generators p I = T := by
  obtain ⟨k, i, j, hij, rfl⟩ := hT
  rw [Fin.le_def] at hij
  have h := hp.apply_add i j
  refine ⟨⟨p ⟨k, i⟩, p ⟨k, j⟩ + 1, by omega, ((hp.mem_range_iff _).1 ⟨⟨k, j⟩, rfl⟩).2,
    fun r h₁ h₂ => ?_⟩, (hp.isIntervalFromTo_iff.2 ⟨rfl, rfl⟩).2⟩
  have ht : i + (r - p ⟨k, i⟩) < n k := by omega
  have h₃ := hp.apply_add i ⟨_, ht⟩
  exact ((hp.mem_range_iff r).1 ⟨⟨k, ⟨_, ht⟩⟩, by simp only at h₃; omega⟩).1

end IsNumbering

/-- **The intervals.** The intervals of the proofs are the official intervals. -/
noncomputable def intervalEquiv (hp : IsNumbering D p) :
    D.Interval ≃ {T : Finset (Σ k, Fin (n k)) // IsLinearInterval T} :=
  Equiv.ofBijective (fun I => ⟨generators p I, hp.isLinearInterval I⟩)
    ⟨fun _ _ h => hp.generators_injective (congrArg Subtype.val h), fun T =>
      (hp.exists_generators_eq T.2).imp fun _ h => Subtype.ext h⟩

/-- **The vector of an interval** is the sum of its generators. -/
theorem coordEquiv_vertexSum (hp : IsNumbering D p) (I : D.Interval) :
    LinearLattice.coordEquiv D hp.injective hp.mem_range_iff (vertexSum (generators p I)) =
      I.vec := by
  refine Subtype.ext (funext fun j => ?_)
  change extend p (vertexSum (generators p I)) 0 j = if I.left ≤ j ∧ j < I.right then 1 else 0
  by_cases h : j ∈ Set.range p
  · obtain ⟨s, rfl⟩ := h
    rw [hp.injective.extend_apply, vertexSum, Finset.sum_apply]
    simp [Pi.single_apply, mem_generators]
  · rw [extend_apply' _ _ _ h, if_neg fun h' => h ((hp.mem_range_iff j).2
      ⟨I.isInterval.2.2 j h'.1 h'.2, h'.2.trans_le I.isInterval.2.1⟩)]
    rfl

variable (hp : IsNumbering D p) (I J : D.Interval)
include hp

/-- **Consecutive intervals.** -/
theorem consecutive_iff :
    I.Consecutive J ↔ ConsecutiveIntervals (generators p I) (generators p J) := by
  constructor
  · intro h
    obtain ⟨k, i, j, hI⟩ := hp.exists_ends I
    obtain ⟨l, a, b, hJ⟩ := hp.exists_ends J
    rcases h with h | h
    · obtain ⟨rfl, h'⟩ := (hp.succ_eq_iff ⟨k, j⟩ ⟨l, a⟩).1 (by omega)
      exact ⟨k, i, j, a, b, hp.isIntervalFromTo_iff.2 hI, hp.isIntervalFromTo_iff.2 hJ,
        Or.inr h'.symm⟩
    · obtain ⟨rfl, h'⟩ := (hp.succ_eq_iff ⟨l, b⟩ ⟨k, i⟩).1 (by omega)
      exact ⟨l, i, j, a, b, hp.isIntervalFromTo_iff.2 hI, hp.isIntervalFromTo_iff.2 hJ,
        Or.inl h'.symm⟩
  · rintro ⟨s, i, j, k, l, hI, hJ, h | h⟩
    · have := (hp.succ_eq_iff ⟨s, l⟩ ⟨s, i⟩).2 ⟨rfl, h.symm⟩
      exact Or.inr ((hp.isIntervalFromTo_iff.1 hJ).2.trans
        (this.trans (hp.isIntervalFromTo_iff.1 hI).1.symm))
    · have := (hp.succ_eq_iff ⟨s, j⟩ ⟨s, k⟩).2 ⟨rfl, h.symm⟩
      exact Or.inl ((hp.isIntervalFromTo_iff.1 hI).2.trans
        (this.trans (hp.isIntervalFromTo_iff.1 hJ).1.symm))

/-- **Intervals with a common end.** The proofs do not ask for distinct intervals. -/
theorem sharesEnd_iff :
    I.SharesEnd J ↔ I = J ∨ IntervalsShareEndpoint (generators p I) (generators p J) := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hne => ⟨hp.generators_injective.ne hne, ?_⟩
    obtain ⟨k, i, j, hI⟩ := hp.exists_ends I
    obtain ⟨l, a, b, hJ⟩ := hp.exists_ends J
    rcases h with h | h
    · have e := hp.injective (hI.1.symm.trans (h.trans hJ.1))
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      exact ⟨k, i, j, a, b, hp.isIntervalFromTo_iff.2 hI, hp.isIntervalFromTo_iff.2 hJ,
        Or.inl (eq_of_heq e)⟩
    · have e : (⟨k, j⟩ : Σ k, Fin (n k)) = ⟨l, b⟩ := hp.injective (by omega)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      exact ⟨k, i, j, a, b, hp.isIntervalFromTo_iff.2 hI, hp.isIntervalFromTo_iff.2 hJ,
        Or.inr (eq_of_heq e)⟩
  · rintro (rfl | ⟨-, s, i, j, k, l, hI, hJ, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl ((hp.isIntervalFromTo_iff.1 hI).1.trans (hp.isIntervalFromTo_iff.1 hJ).1.symm)
    · exact Or.inr ((hp.isIntervalFromTo_iff.1 hI).2.trans (hp.isIntervalFromTo_iff.1 hJ).2.symm)

/-- **Abutting intervals.** -/
theorem abuts_iff : I.Abuts J ↔ AbuttingIntervals (generators p I) (generators p J) := by
  rw [AbuttingIntervals, ← consecutive_iff hp, Interval.Abuts, sharesEnd_iff hp]
  have h₁ : I.Consecutive J → I ≠ J := by
    rintro h rfl
    have := I.left_lt_right
    rcases h with h | h <;> omega
  have h₂ : IntervalsShareEndpoint (generators p I) (generators p J) → I ≠ J := fun h e =>
    h.1 (congrArg _ e)
  tauto

/-- **Distant intervals.** -/
theorem distant_iff : I.Distant J ↔ DistantIntervals (generators p I) (generators p J) := by
  constructor
  · intro h
    obtain ⟨k, i, j, hI⟩ := hp.exists_ends I
    obtain ⟨l, a, b, hJ⟩ := hp.exists_ends J
    refine ⟨k, l, i, j, a, b, hp.isIntervalFromTo_iff.2 hI, hp.isIntervalFromTo_iff.2 hJ, ?_⟩
    rintro rfl
    have h₁ := hp.apply_add j a
    have h₂ := hp.apply_add b i
    exact h.imp (by omega) (by omega)
  · rintro ⟨s, t, i, j, k, l, hI, hJ, h⟩
    have h₁ := hp.isIntervalFromTo_iff.1 hI
    have h₂ := hp.isIntervalFromTo_iff.1 hJ
    by_cases hst : s = t
    · subst hst
      have h₃ := hp.apply_add j k
      have h₄ := hp.apply_add l i
      exact (h rfl).imp (by omega) (by omega)
    · by_contra hd
      rw [Interval.Distant] at hd
      have h₃ : p ⟨s, j⟩ + 1 ≠ p ⟨t, k⟩ := fun e => hst ((hp.succ_eq_iff _ _).1 e).1
      have h₄ : p ⟨t, l⟩ + 1 ≠ p ⟨s, i⟩ := fun e => hst ((hp.succ_eq_iff _ _).1 e).1.symm
      rcases le_total I.left J.left with h' | h'
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 ((hp.mem_map_Icc_iff (i := i) (j := j)).2
          (show p ⟨s, i⟩ ≤ p ⟨t, k⟩ ∧ p ⟨t, k⟩ ≤ p ⟨s, j⟩ by omega))
        exact hst (congrArg Sigma.fst ha)
      · obtain ⟨a, -, ha⟩ := Finset.mem_map.1 ((hp.mem_map_Icc_iff (i := k) (j := l)).2
          (show p ⟨t, k⟩ ≤ p ⟨s, i⟩ ∧ p ⟨s, i⟩ ≤ p ⟨t, l⟩ by omega))
        exact hst (congrArg Sigma.fst ha).symm

end Published3.Links.LinearIntervals
