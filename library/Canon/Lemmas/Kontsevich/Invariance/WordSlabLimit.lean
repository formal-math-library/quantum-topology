/-
The splitting of the iterated integral of a word at a level, as a limit of splittings with a gap.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSlab

/-!
# Splitting the iterated integral of a word at a level, in the limit

The iterated integral of a word in a picture is the sum, over the ways to cut the word into two
parts, of the integral of the first part above a level `h` times the integral of the second part
below `h`.  This file proves that the same holds in the limit when the first part is integrated
above `h + ε` and the second below `h - ε`, as `ε` tends to `0`: the sequences of heights with a
height in the slab between the two levels form a set whose measure tends to `0`, and the
integrals converge by dominated convergence.

## Main definitions and results

* `Kontsevich.Invariance.gapSet`: the strictly decreasing sequences of heights whose first `i`
  heights are above a level `b` and whose other heights are below a level `a`.
* `Kontsevich.Invariance.Picture.setIntegral_gapSet`: the integral of the integrand of a word
  over such a set is a product of two iterated integrals in clipped pictures.
* `Kontsevich.Invariance.tendsto_setIntegral_gapSet`: the integral over such a set is continuous
  from the right when the gap between the two levels closes.
* `Kontsevich.Invariance.Picture.tendsto_sum_clip_wordIntegral`: the splitting at a level, in the
  limit.
-/

open scoped Topology
open MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The strictly decreasing sequences of `m` heights whose first `i` heights are above the level
`b` and whose other heights are below the level `a`. -/
def gapSet (m : ℕ) (a b : ℝ) (i : ℕ) : Set (Fin m → ℝ) :=
  {τ | StrictAnti τ ∧ (∀ j : Fin m, (j : ℕ) < i → b < τ j) ∧ ∀ j : Fin m, i ≤ (j : ℕ) → τ j < a}

/-- The sequences with the first `i` heights above a level and the others below another level
form a measurable set. -/
theorem measurableSet_gapSet (m : ℕ) (a b : ℝ) (i : ℕ) : MeasurableSet (gapSet m a b i) := by
  have h : gapSet m a b i = {τ : Fin m → ℝ | StrictAnti τ} ∩
      ((⋂ j : Fin m, {τ | (j : ℕ) < i → b < τ j}) ∩ ⋂ j : Fin m, {τ | i ≤ (j : ℕ) → τ j < a}) := by
    ext τ
    simp only [gapSet, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine (measurableSet_strictAnti m).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_))
  · by_cases hj : (j : ℕ) < i
    · simp only [hj, forall_true_left]
      exact measurableSet_lt measurable_const (measurable_pi_apply j)
    · simp only [hj, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]
  · by_cases hj : i ≤ (j : ℕ)
    · simp only [hj, forall_true_left]
      exact measurableSet_lt (measurable_pi_apply j) measurable_const
    · simp only [hj, IsEmpty.forall_iff, ofPred_true, MeasurableSet.univ]

/-- Moving the two levels apart makes the set of sequences smaller. -/
theorem gapSet_subset_gapSet (m : ℕ) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (i : ℕ) :
    gapSet m a b i ⊆ gapSet m a' b' i :=
  fun _ hτ => ⟨hτ.1, fun j hj => hb.trans_lt (hτ.2.1 j hj), fun j hj => (hτ.2.2 j hj).trans_le ha⟩

/-- With the two levels equal, the sequences are those with exactly the first `k` heights above
the level. -/
theorem gapSet_self_eq_splitSet (m : ℕ) (a : ℝ) (k : Fin (m + 1)) :
    gapSet m a a k = splitSet m a k := by
  ext τ
  simp only [gapSet, splitSet, mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun hτ j => ?_, fun hτ => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · split_ifs with hj
    · exact hτ.1 j hj
    · exact hτ.2 j (not_lt.1 hj)
  · have h1 := hτ j
    rwa [if_pos hj] at h1
  · have h1 := hτ j
    rwa [if_neg (not_lt.2 hj)] at h1

namespace Picture

variable (P : Picture)

/-- The iterated integral of the empty word is `1`. -/
theorem wordIntegral_of_eq_zero {m : ℕ} (hm : m = 0) (w : Fin m → Fin P.c × Fin P.c) :
    P.wordIntegral w = 1 := by
  subst hm
  have hS : {τ : Fin 0 → ℝ | StrictAnti τ} = univ := eq_univ_of_forall fun τ i => i.elim0
  unfold wordIntegral
  rw [hS, Measure.restrict_univ, volume_pi, Measure.pi_of_empty, integral_dirac]
  simp [wordIntegrand]

/-- The integral of the integrand of a word `u ++ v` over the strictly decreasing sequences of
heights whose first part is above `b` and whose second part is below `a` is the product of the
integral of `u` in the part of the picture above `b` and the integral of `v` in the part below
`a`. -/
theorem setIntegral_gapSet_append (u v : List (Fin P.c × Fin P.c)) {a b : ℝ} (hab : a ≤ b) :
    ∫ τ in gapSet (u ++ v).length a b u.length, P.wordIntegrand (u ++ v).get τ =
      (P.clipBelow b).wordIntegral u.get * (P.clipAbove a).wordIntegral v.get := by
  have h := P.setIntegral_wordIntegrand_append u [] v hab
  have h1 : ((P.clipBelow a).clipAbove b).wordIntegral ([] : List (Fin P.c × Fin P.c)).get = 1 :=
    wordIntegral_of_eq_zero _ List.length_nil _
  rw [h1, mul_one, List.append_nil] at h
  have hset : gapSet (u ++ v).length a b u.length =
      {τ : Fin (u ++ v).length → ℝ | StrictAnti τ ∧
        (∀ j : Fin (u ++ v).length, (j : ℕ) < u.length → b < τ j) ∧
        (∀ j : Fin (u ++ v).length, u.length ≤ (j : ℕ) →
          (j : ℕ) < u.length + ([] : List (Fin P.c × Fin P.c)).length → a < τ j ∧ τ j < b) ∧
        (∀ j : Fin (u ++ v).length,
          u.length + ([] : List (Fin P.c × Fin P.c)).length ≤ (j : ℕ) → τ j < a)} := by
    ext τ
    simp only [gapSet, mem_ofPred_eq, List.length_nil, add_zero]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj hj' => absurd hj' (not_lt.2 hj), h3⟩,
      fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [hset, h]

/-- The integral of the integrand of a word over the strictly decreasing sequences of heights
whose first `i` heights are above `b` and whose other heights are below `a` is the product of
the integral of the first `i` letters in the part of the picture above `b` and the integral of
the other letters in the part below `a`. -/
theorem setIntegral_gapSet (l : List (Fin P.c × Fin P.c)) {a b : ℝ} (hab : a ≤ b) {i : ℕ}
    (hi : i ≤ l.length) :
    ∫ τ in gapSet l.length a b i, P.wordIntegrand l.get τ =
      (P.clipBelow b).wordIntegral (l.take i).get *
        (P.clipAbove a).wordIntegral (l.drop i).get := by
  have key : ∀ (l' : List (Fin P.c × Fin P.c)) (k : ℕ), l' = l → k = i →
      ∫ τ in gapSet l'.length a b k, P.wordIntegrand l'.get τ =
        ∫ τ in gapSet l.length a b i, P.wordIntegrand l.get τ := by
    rintro l' k rfl rfl
    rfl
  rw [← key (l.take i ++ l.drop i) (l.take i).length (List.take_append_drop i l)
    (List.length_take_of_le hi)]
  exact P.setIntegral_gapSet_append (l.take i) (l.drop i) hab

end Picture

/-- **Closing the gap.**  For a function integrable over the strictly decreasing sequences of
heights, its integral over the sequences whose first `i` heights are above `h + ε` and whose
other heights are below `h - ε` tends, as `ε` tends to `0` from above, to its integral over the
sequences whose first `i` heights are above `h` and whose other heights are below `h`. -/
theorem tendsto_setIntegral_gapSet {m : ℕ} {f : (Fin m → ℝ) → ℂ}
    (hint : IntegrableOn f {τ : Fin m → ℝ | StrictAnti τ} volume) (h : ℝ) (i : ℕ) :
    Tendsto (fun ε : ℝ => ∫ τ in gapSet m (h - ε) (h + ε) i, f τ) (𝓝[>] 0)
      (𝓝 (∫ τ in gapSet m h h i, f τ)) := by
  have hsub : ∀ a b, gapSet m a b i ⊆ {τ : Fin m → ℝ | StrictAnti τ} := fun a b τ hτ => hτ.1
  have hrw : ∀ a b, ∫ τ in gapSet m a b i, f τ = ∫ τ, (gapSet m a b i).indicator f τ :=
    fun a b => (integral_indicator (measurableSet_gapSet m a b i)).symm
  simp only [hrw]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => ‖({τ : Fin m → ℝ | StrictAnti τ}.indicator f) τ‖)
    (Eventually.of_forall fun ε => ?_)
    (Eventually.of_forall fun ε => Eventually.of_forall fun τ => ?_) ?_
    (Eventually.of_forall fun τ => ?_)
  · exact ((hint.mono_set (hsub _ _)).integrable_indicator
      (measurableSet_gapSet m _ _ i)).aestronglyMeasurable
  · by_cases hτ : τ ∈ gapSet m (h - ε) (h + ε) i
    · rw [indicator_of_mem hτ, indicator_of_mem (hsub _ _ hτ)]
    · rw [indicator_of_notMem hτ, norm_zero]
      exact norm_nonneg _
  · exact (hint.integrable_indicator (measurableSet_strictAnti m)).norm
  · by_cases hτ : τ ∈ gapSet m h h i
    · -- the sequence keeps a distance from the level
      have h1 : ∀ j : Fin m, ∀ᶠ ε in 𝓝 (0 : ℝ),
          ((j : ℕ) < i → h + ε < τ j) ∧ (i ≤ (j : ℕ) → τ j < h - ε) := by
        intro j
        by_cases hj : (j : ℕ) < i
        · have hc : ContinuousAt (fun ε : ℝ => h + ε) 0 := by fun_prop
          filter_upwards [hc.eventually_lt continuousAt_const
            (by simpa using hτ.2.1 j hj)] with ε hε
          exact ⟨fun _ => hε, fun hj' => absurd hj (not_lt.2 hj')⟩
        · have hc : ContinuousAt (fun ε : ℝ => h - ε) 0 := by fun_prop
          filter_upwards [(continuousAt_const (y := τ j)).eventually_lt hc
            (by simpa using hτ.2.2 j (not_lt.1 hj))] with ε hε
          exact ⟨fun hj' => absurd hj' hj, fun _ => hε⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (eventually_all.2 h1)] with ε hε
      rw [indicator_of_mem hτ, indicator_of_mem (show τ ∈ gapSet m (h - ε) (h + ε) i from
        ⟨hτ.1, fun j hj => (hε j).1 hj, fun j hj => (hε j).2 hj⟩)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      rw [indicator_of_notMem hτ, indicator_of_notMem fun hmem =>
        hτ (gapSet_subset_gapSet m (by linarith) (by linarith) i hmem)]

/-- For a word with integrable integrand, the sum over the ways to cut the word into two
parts of the products of the integrals of the part above `h + ε` and the part below `h - ε`
tends to the integral of the word as `ε` tends to `0`. -/
theorem Picture.tendsto_sum_clip_wordIntegral (P : Picture) (l : List (Fin P.c × Fin P.c))
    (h : ℝ)
    (hint : IntegrableOn (P.wordIntegrand l.get) {τ : Fin l.length → ℝ | StrictAnti τ} volume) :
    Tendsto (fun ε : ℝ => ∑ i ∈ Finset.range (l.length + 1),
        (P.clipBelow (h + ε)).wordIntegral (l.take i).get *
          (P.clipAbove (h - ε)).wordIntegral (l.drop i).get)
      (𝓝[>] 0) (𝓝 (P.wordIntegral l.get)) := by
  have hsum : P.wordIntegral l.get = ∑ i ∈ Finset.range (l.length + 1),
      ∫ τ in gapSet l.length h h i, P.wordIntegrand l.get τ := by
    rw [P.wordIntegral_eq_sum_clip l.get h hint, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gapSet_self_eq_splitSet, P.setIntegral_splitSet]
  rw [hsum]
  refine tendsto_finsetSum _ fun i hi => ?_
  have hi' : i ≤ l.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine (tendsto_setIntegral_gapSet hint h i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  exact P.setIntegral_gapSet l (by linarith) hi'

end Invariance

end Kontsevich

end
