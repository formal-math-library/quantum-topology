/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SquareIntegrable.Unitary
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.PartitionOfUnity

/-!
# Indices from the intervals of a partition of unity

A finite partition of unity cuts the unit interval over each point into intervals of the lengths
of its values.  The index of the interval of a point is measurable, names a member of the cover
that contains the point of the base, and is locally constant in the base at almost every point of
the interval.  Families given on the members of the cover glue by it to measurable families.

## Main results

* `MeasureTheory.exists_intervalIndex`: the index.
* `MeasureTheory.isMeasurableFamily_piecewise`: measurability of glued families.
-/

open Filter MeasureTheory KTheory
open scoped Topology unitInterval

noncomputable section

namespace MeasureTheory

variable {ι X : Type*} [TopologicalSpace X]

/-- The partial sums of a family indexed by the natural numbers. -/
def partialSum (r : ℕ → X → ℝ) (k : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), r i x

/-- **The index of the interval.** For a finite open cover of a normal space there is a
measurable choice of a member that contains the point, locally constant in the point at almost
every point of the unit interval. -/
theorem exists_intervalIndex [NormalSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    [MeasurableSpace ι] {U : ι → Set X} (hU : ∀ a, IsOpen (U a)) (hcov : ∀ x, ∃ a, x ∈ U a) :
    ∃ c : X × I → ι, Measurable c ∧ (∀ q, q.1 ∈ U (c q)) ∧
      ∃ T : Set (X × I), MeasurableSet T ∧ (∀ x, ∀ᵐ t : I, (x, t) ∈ T) ∧
        ∀ q ∈ T, ∀ᶠ y in 𝓝 q.1, c (y, q.2) = c q := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU
    (locallyFinite_of_finite U) fun x _ => Set.mem_iUnion.2 (hcov x)
  let N := Fintype.card ι
  let e := Fintype.equivFin ι
  let r : ℕ → X → ℝ := fun i x => if h : i < N then ρ (e.symm ⟨i, h⟩) x else 0
  have hr0 : ∀ i x, 0 ≤ r i x := fun i x => by
    simp only [r]
    split_ifs
    exacts [ρ.nonneg _ _, le_rfl]
  have hrc : ∀ i, Continuous (r i) := fun i => by
    by_cases h : i < N
    · simp only [r, dif_pos h]
      exact (ρ _).continuous
    · simp only [r, dif_neg h]
      exact continuous_const
  have hSc : ∀ k, Continuous (partialSum r k) := fun k => continuous_finsetSum _ fun i _ => hrc i
  have hS1 : ∀ x, ∑ i ∈ Finset.range N, r i x = 1 := fun x => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => r i x)]
    simp only [r, Fin.is_lt, dite_true, Fin.eta]
    rw [e.symm.sum_comp (fun a => ρ a x), ← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ x)
  have hex : ∀ q : X × I, ∃ k, 0 < r k q.1 ∧ (q.2 : ℝ) ≤ partialSum r k q.1 := fun q => by
    set T := (Finset.range N).filter fun i => 0 < r i q.1
    have hT : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      refine one_ne_zero ((hS1 q.1).symm.trans (Finset.sum_eq_zero fun i hi => ?_))
      exact le_antisymm (not_lt.1 (h hi)) (hr0 i q.1)
    obtain ⟨hk, hk0⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    refine ⟨T.max' hT, hk0, q.2.2.2.trans (le_of_eq ?_)⟩
    rw [partialSum, ← hS1 q.1]
    refine (Finset.sum_subset (fun i hi => Finset.mem_range.2 ?_) fun i hi hi' => ?_).symm
    · exact lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (Finset.mem_range.1 hk)
    · refine le_antisymm (not_lt.1 fun h => hi' (Finset.mem_range.2 (Nat.lt_succ_of_le ?_)))
        (hr0 i q.1)
      exact T.le_max' i (Finset.mem_filter.2 ⟨hi, h⟩)
  let n : X × I → ℕ := fun q => Nat.find (hex q)
  have hn : ∀ q, n q < N := fun q => by
    by_contra h
    have h0 := (Nat.find_spec (hex q)).1
    simp only [n] at h
    simp [r, h] at h0
  refine ⟨fun q => e.symm ⟨n q, hn q⟩, ?_, fun q => ?_,
    {q | q.2 ≠ 0} ∩ ⋂ k, {q | (q.2 : ℝ) ≠ partialSum r k q.1}, ?_, fun x => ?_,
    fun q hq => ?_⟩
  · have hnm : Measurable n := measurable_find hex fun k => (measurableSet_lt measurable_const
      ((hrc k).measurable.comp measurable_fst)).inter (measurableSet_le
        (measurable_subtype_coe.comp measurable_snd) ((hSc k).measurable.comp measurable_fst))
    have hf : Measurable fun q => (⟨n q, hn q⟩ : Fin N) :=
      measurable_to_countable' fun i => by
        have h : (fun q => (⟨n q, hn q⟩ : Fin N)) ⁻¹' {i} = n ⁻¹' {(i : ℕ)} := by
          ext q
          simp [Fin.ext_iff]
        rw [h]
        exact hnm (measurableSet_singleton _)
    exact (measurable_from_top (f := e.symm)).comp hf
  · have h0 := (Nat.find_spec (hex q)).1
    simp only [r] at h0
    rw [dif_pos (hn q)] at h0
    exact hρ _ (subset_tsupport _ h0.ne')
  · exact ((measurableSet_singleton (0 : I)).compl.preimage measurable_snd).inter
      (MeasurableSet.iInter fun k => (measurableSet_eq_fun
        (measurable_subtype_coe.comp measurable_snd) ((hSc k).measurable.comp measurable_fst)).compl)
  · have hnull : ∀ᵐ t : I, t ∉ insert 0 (⋃ k, {t : I | (t : ℝ) = partialSum r k x}) := by
      refine measure_eq_zero_iff_ae_notMem.1 (measure_mono_null (Set.insert_eq 0 _).le ?_)
      refine measure_union_null (measure_singleton _) (measure_iUnion_null fun k => ?_)
      refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
      simp only [Set.mem_ofPred_eq] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    filter_upwards [hnull] with t ht
    simp only [Set.mem_insert_iff, Set.mem_iUnion, not_or, not_exists] at ht
    exact ⟨ht.1, Set.mem_iInter.2 ht.2⟩
  · obtain ⟨x, t⟩ := q
    obtain ⟨ht0, htS⟩ := hq
    have ht : t ≠ 0 ∧ ∀ k, (t : ℝ) ≠ partialSum r k x := ⟨ht0, Set.mem_iInter.1 htS⟩
    have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht.1 (Subtype.ext h.symm)
    have hbelow : ∀ k < n (x, t), partialSum r k x < t := by
      intro k
      induction k with
      | zero =>
        intro hk
        by_contra h
        refine Nat.find_min (hex (x, t)) hk ⟨?_, not_lt.1 h⟩
        have h' := hpos.trans_le (not_lt.1 h)
        simpa [partialSum] using h'
      | succ k ih =>
        intro hk
        by_contra h
        have h' : partialSum r (k + 1) x = partialSum r k x + r (k + 1) x := Finset.sum_range_succ _ _
        refine Nat.find_min (hex (x, t)) hk ⟨?_, not_lt.1 h⟩
        linarith [ih (by omega), not_lt.1 h]
    obtain ⟨h1, h2⟩ := Nat.find_spec (hex (x, t))
    have h2' : (t : ℝ) < partialSum r (n (x, t)) x := lt_of_le_of_ne h2 (ht.2 _)
    have hev : ∀ᶠ y in 𝓝 x, 0 < r (n (x, t)) y ∧ (t : ℝ) < partialSum r (n (x, t)) y ∧
        ∀ k ∈ Finset.range (n (x, t)), partialSum r k y < t :=
      (((hrc _).tendsto x).eventually_const_lt h1).and ((((hSc _).tendsto x).eventually_const_lt
        h2').and ((Finset.range (n (x, t))).eventually_all.2 fun k hk =>
          ((hSc k).tendsto x).eventually_lt_const (hbelow k (Finset.mem_range.1 hk))))
    filter_upwards [hev] with y hy
    refine congrArg e.symm (Fin.ext ?_)
    exact (Nat.find_eq_iff (hex (y, t))).2 ⟨⟨hy.1, hy.2.1.le⟩, fun k hk h =>
      absurd h.2 (not_le.2 (hy.2.2 k (Finset.mem_range.2 hk)))⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- **Glued families are measurable.** A family that is, on each level set of a measurable index,
a strongly continuous one on a set containing the level is measurable. -/
theorem isMeasurableFamily_piecewise {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {c : Ω → ι} (hc : Measurable c) {S : ι → Set Ω} (hS : ∀ ω, ω ∈ S (c ω))
    {F : ι → Ω → unitary (H →L[ℂ] H)} (hF : ∀ a, IsStrongOn (F a) (S a)) :
    IsMeasurableFamily fun ω => F (c ω) ω := by
  borelize H
  have key : ∀ g : ι → Ω → H, (∀ a, ContinuousOn (g a) (S a)) →
      StronglyMeasurable fun ω => g (c ω) ω := fun g hg => by
    refine Measurable.stronglyMeasurable (measurable_of_isOpen fun O hO => ?_)
    have h : (fun ω => g (c ω) ω) ⁻¹' O = ⋃ a, (g a ⁻¹' O ∩ c ⁻¹' {a}) := by
      ext ω
      simp
    rw [h]
    refine MeasurableSet.iUnion fun a => ?_
    obtain ⟨O', hO', he⟩ := continuousOn_iff'.1 (hg a) O hO
    have h' : g a ⁻¹' O ∩ c ⁻¹' {a} = O' ∩ c ⁻¹' {a} := by
      ext ω
      refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      · have hω : ω ∈ S a := by rw [← (h.2 : c ω = a)]; exact hS ω
        exact (he ▸ ⟨h.1, hω⟩ : ω ∈ O' ∩ S a).1
      · have hω : ω ∈ S a := by rw [← (h.2 : c ω = a)]; exact hS ω
        exact (he.symm ▸ ⟨h.1, hω⟩ : ω ∈ g a ⁻¹' O ∩ S a).1
    rw [h']
    exact hO'.measurableSet.inter (hc (measurableSet_singleton a))
  exact ⟨fun v => key (fun a ω => (F a ω : H →L[ℂ] H) v) fun a => hF a v,
    fun v => key (fun a ω => (star (F a ω) : H →L[ℂ] H) v) fun a => (hF a).star v⟩

end MeasureTheory
