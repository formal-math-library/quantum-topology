/-
The numbers of monopoles on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.NumberSum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NearSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.PairSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Patching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SequenceLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.WithinGauge

/-!
# Monopoles on four-manifolds with long necks

If the monopoles on both halves are regular, then on four-manifolds with long necks the monopoles of
dimension zero correspond to the pairs of monopoles on the halves with the same limits on the neck.
So their number is a sum over these pairs.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_isRegular_mem`: monopoles of small dimension
  are regular.
* `FurtherProofs.MonopoleKnot.IsStretching.exists_solutions`: the monopoles near the pairs, and
  the number of all monopoles.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Solutions of dimension zero** are regular. -/
theorem SpincBundle.Family.IsRegularOver.isRegular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
    {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ}
    {C : Λ → (M → PairSpace) → Φ} {U : Set Λ} (h : P.IsRegularOver W C U 0)
    {z : Λ × (M → PairSpace)} (hz : (P.problem C).IsSolution z)
    (hx : ∃ x, z.2 ∈ withLimits W.toEnd x)
    (hd : (P.problem C).HasDimension z 0) (hU : z.1 ∈ U) : (P.problem C).IsRegular z := by
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  obtain ⟨x, hx⟩ := hx
  exact (h.isRegularTo x).isRegular ⟨hz, hx, subset_closure hU⟩ hd le_rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {U' : Set Λ} {U'' : Set Λ'}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass}

/-- **Limits of solutions** of dimension at most zero on longer and longer necks. -/
private theorem exists_isZeroPair (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : P''.IsRegularOver W'' C'' U'' 0) {d : ℤ} (hd : d ≤ 0)
    {z : ∀ n, (Λ × Λ') × (M n → PairSpace)}
    (hz : ∀ n, z n ∈ ((P n).problem (C n)).solutions ((W n).ofDimension ((P n).problem (C n))
      (fun | .inl k => c k | .inr k => c' k) d))
    (hzU : ∀ n, (z n).1 ∈ closure U' ×ˢ closure U'') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, IsZeroPair W' W'' (P'.problem C') (P''.problem C'') U' U'' c c'
      w ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 (w.1.1, w.2.1)) ∧ ∀ e > 0, ∀ᶠ n in atTop,
        ∃ v, IsGaugeEquivalent (T (φ n)) (z (φ n)).2 v ∧
          (S (φ n)).IsWithin e v ((X (φ n)).glue w.1.2 w.2.2) := by
  have hN₁ (k) : (N₁ k).IsRegular := hX.hasRegularEnds_left.isRegular (.inr k)
  have hN₂ (k) : (N₂ k).IsRegular := hX.hasRegularEnds_right.isRegular (.inr k)
  have hQ := h'.isCompact_closure.prod h''.isCompact_closure
  obtain ⟨l, hlU, φ₁, hφ₁, hl⟩ := hQ.tendsto_subseq hzU
  obtain ⟨φ₂, w, t₀, a, b, j, j₁, j₂, hφ₂, hzw, hws, hlim, hw⟩ :=
    (hX.comp hφ₁.tendsto_atTop).exists_isStretchedLimit_of_mem (fun n => hz (φ₁ n)) hl
  have hX₂ := hX.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hl₂ := hl.comp hφ₂.tendsto_atTop
  -- nothing is lost
  obtain ⟨⟨rfl, rfl, rfl⟩, ha, hb, hab⟩ := hlim.isMatched hX₂ hl₂ hd hw
    (fun x => (h'.isRegularTo x).mono fun z hz => ⟨hz.1, hz.2 ▸ hlU.1⟩)
    fun x => (h''.isRegularTo x).mono fun z hz => ⟨hz.1, hz.2 ▸ hlU.2⟩
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ((l.1, a), (l.2, b)), ⟨hab, ha, hb, ?_, ?_⟩, hl₂, fun e he => ?_⟩
  · obtain ⟨x, hx⟩ := hab.exists_mem_withLimits.1
    exact not_not.1 fun h1 => h'.notMem_frontier x _ ⟨hab.left, hx, ha⟩
      ⟨hlU.1, by rwa [h'.isOpen.interior_eq]⟩
  · obtain ⟨x, hx⟩ := hab.exists_mem_withLimits.2
    exact not_not.1 fun h1 => h''.notMem_frontier x _ ⟨hab.right, hx, hb⟩
      ⟨hlU.2, by rwa [h''.isOpen.interior_eq]⟩
  · filter_upwards [hlim.eventually_exists_isWithin hX₂.isNeckOf hX₂.tendsto
      (fun k => hX.hasRegularEnds_left.isRegular (.inl k)) hN₁ hN₂ hws hab.exists_mem_withLimits.1
      hab.exists_mem_withLimits.2 he] with n ⟨v, hv, hvw⟩
    exact ⟨v, (equivalence_isGaugeEquivalent _).trans (hzw n) hv, hvw⟩

/-- On long necks the solutions of dimension at most zero have a property if those near to glued
pairs have it. -/
private theorem eventually_forall_mem (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : P''.IsRegularOver W'' C'' U'' 0)
    {q : ∀ n, (Λ × Λ') × (M n → PairSpace) → Prop}
    (hq : ∀ z, IsZeroPair W' W'' (P'.problem C') (P''.problem C'') U' U'' c c' z → ∃ δ > 0,
      ∀ᶠ n in atTop, ∀ w v, ((P n).problem (C n)).IsSolution w → IsGaugeEquivalent (T n) w.2 v →
        ‖w.1 - (z.1.1, z.2.1)‖ ≤ δ → (S n).IsWithin δ v ((X n).glue z.1.2 z.2.2) → q n w) (D : ℤ) :
    ∀ᶠ n in atTop, ∀ d ∈ Icc D 0, ∀ w ∈ ((P n).problem (C n)).solutions ((W n).ofDimension
      ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d),
        w.1 ∈ closure U' ×ˢ closure U'' → q n w := by
  refine (eventually_all_finite (finite_Icc D 0)).2 fun d hd => ?_
  by_contra hcon
  simp only [not_eventually, not_forall] at hcon
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hcon
  choose w hw hwU hqw using h
  obtain ⟨ψ, hψ, z, hz, hzt, hzw⟩ := exists_isZeroPair (hX.comp hφ.tendsto_atTop) h' h'' hd.2 hw hwU
  obtain ⟨δ, hδ, h1⟩ := hq z hz
  obtain ⟨n, h1, h2, v, hv, hvz⟩ := (((hφ.comp hψ).tendsto_atTop.eventually h1).and
    (((tendsto_iff_norm_sub_tendsto_zero.1 hzt).eventually_le_const hδ).and (hzw δ hδ))).exists
  exact hqw _ (h1 _ v (hw _).1 hv h2 hvz)

/-- **Solutions on long necks** whose dimension is from `D` to zero are regular, and their
parameters do not come near the boundary. -/
theorem IsStretching.eventually_isRegular_mem (hE : finrank ℝ E = 4)
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : P''.IsRegularOver W'' C'' U'' 0) (D : ℤ) :
    ∀ᶠ n in atTop, ∀ (c : ∀ k, (N₁ k).CriticalClass) (c' : ∀ k, (N₂ k).CriticalClass),
      ∀ d ∈ Icc D 0, ∀ w ∈ ((P n).problem (C n)).solutions ((W n).ofDimension
        ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d),
          w.1 ∈ closure U' ×ˢ closure U'' →
            ((P n).problem (C n)).IsRegular w ∧ w.1 ∈ U' ×ˢ U'' := by
  have (k : κ) : Finite (N₁ k).CriticalClass :=
    (hX.hasRegularEnds_left.isRegular (.inr k)).finite_criticalClass
  have (k : κ') : Finite (N₂ k).CriticalClass :=
    (hX.hasRegularEnds_right.isRegular (.inr k)).finite_criticalClass
  refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
  refine eventually_forall_mem hX h' h'' (fun z hz => ?_) D
  obtain ⟨y, hy, -, δ, hδ, hyu⟩ := hX.exists_solution_near hE hz.toIsMatched
    (h'.isRegular hz.left hz.exists_mem_withLimits.1 hz.hasDimension_left hz.mem_left)
    (h''.isRegular hz.right hz.exists_mem_withLimits.2 hz.hasDimension_right hz.mem_right)
  obtain ⟨η, hη, hU⟩ := Metric.mem_nhds_iff.1 ((h'.isOpen.prod h''.isOpen).mem_nhds
    (⟨hz.mem_left, hz.mem_right⟩ : (z.1.1, z.2.1) ∈ U' ×ˢ U''))
  refine ⟨min δ (η / 2), by positivity, ?_⟩
  filter_upwards [hy, hyu] with n hn hyn w v hw hwv h1 h2
  obtain ⟨h3, h4⟩ := hyn w hw v hwv (h1.trans (min_le_left _ _)) (h2.mono (min_le_left _ _))
  refine ⟨?_, hU ?_⟩
  · have h5 := ((P n).isGaugeInvariant_problem (hX.hasRegularEnds n).isCondition).isRegular
      hn.1.isField hw.isField h4 hn.2.1
    rwa [← h3] at h5
  · rw [mem_ball_iff_norm]
    exact h1.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη))

variable {γ : Type*} {z : γ → (Λ × (L → PairSpace)) × (Λ' × (R → PairSpace))}

/-- **The number of solutions on long necks.** -/
theorem IsStretching.exists_solutions [Fintype γ] (hE : finrank ℝ E = 4)
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : P''.IsRegularOver W'' C'' U'' 0)
    (hz : IsPairSystem W' W'' (P'.problem C') (P''.problem C'') U' U'' c c' z) :
    ∃ y : γ → ∀ n, (Λ × Λ') × (M n → PairSpace),
      (∀ j, ∀ e > 0, ∀ᶠ n in atTop, ‖(y j n).1 - ((z j).1.1, (z j).2.1)‖ ≤ e ∧
        (S n).IsWithin e (y j n).2 ((X n).glue (z j).1.2 (z j).2.2)) ∧
      (∀ᶠ n in atTop, ∀ j, y j n ∈ ((P n).problem (C n)).solutions {w | w.2 ∈ withLimits (W n).toEnd
        (fun | .inl k => c k | .inr k => c' k) ∧ w.1 ∈ U' ×ˢ U''} ∧
          ((P n).problem (C n)).IsRegular (y j n) ∧ (S n).pairs.IsBounded (y j n).2) ∧
      ∀ σ : ∀ n, (Λ × Λ') × (M n → PairSpace) → ℤ, (∀ᶠ n in atTop,
        ∀ w ∈ ((P n).problem (C n)).solutions {w | w.2 ∈ withLimits (W n).toEnd
          (fun | .inl k => c k | .inr k => c' k) ∧ w.1 ∈ U' ×ˢ U''},
        ∀ w' ∈ ((P n).problem (C n)).solutions {w | w.2 ∈ withLimits (W n).toEnd
          (fun | .inl k => c k | .inr k => c' k) ∧ w.1 ∈ U' ×ˢ U''}, w.1 = w'.1 →
          IsGaugeEquivalent (T n) w.2 w'.2 → ((P n).problem (C n)).IsRegular w →
            ((P n).problem (C n)).IsRegular w' ∧ σ n w = σ n w') →
        ∀ᶠ n in atTop, ((P n).problem (C n)).count {w | w.2 ∈ withLimits (W n).toEnd
          (fun | .inl k => c k | .inr k => c' k) ∧ w.1 ∈ U' ×ˢ U''} (σ n) = ∑ j, σ n (y j n) := by
  choose y hy hyz δ hδ hyu using fun j => hX.exists_solution_near hE (hz.isZeroPair j).toIsMatched
    (h'.isRegular (hz.isZeroPair j).left (hz.isZeroPair j).exists_mem_withLimits.1
      (hz.isZeroPair j).hasDimension_left (hz.isZeroPair j).mem_left)
    (h''.isRegular (hz.isZeroPair j).right (hz.isZeroPair j).exists_mem_withLimits.2
      (hz.isZeroPair j).hasDimension_right (hz.isZeroPair j).mem_right)
  have hyt (j : γ) : Tendsto (fun n => (y j n).1) atTop (𝓝 ((z j).1.1, (z j).2.1)) :=
    Metric.tendsto_nhds.2 fun e he => (hyz j _ (half_pos he)).mono fun n hn => by
      rw [dist_eq_norm]
      exact hn.1.trans_lt (half_lt_self he)
  have hy' : ∀ᶠ n in atTop, ∀ j, y j n ∈ ((P n).problem (C n)).solutions {w | w.2 ∈
      withLimits (W n).toEnd (fun | .inl k => c k | .inr k => c' k) ∧ w.1 ∈ U' ×ˢ U''} ∧
        ((P n).problem (C n)).IsRegular (y j n) ∧ (S n).pairs.IsBounded (y j n).2 := by
    refine eventually_all.2 fun j => ?_
    filter_upwards [hy j, (hyt j).eventually ((h'.isOpen.prod h''.isOpen).mem_nhds
      (⟨(hz.isZeroPair j).mem_left, (hz.isZeroPair j).mem_right⟩ :
        ((z j).1.1, (z j).2.1) ∈ U' ×ˢ U''))] with n h1 h2
    exact ⟨⟨h1.1, h1.2.2.2, h2⟩, h1.2.1, h1.2.2.1⟩
  refine ⟨y, hyz, hy', fun σ hσ => ?_⟩
  refine Problem.eventually_count_eq_sum hσ
    (fun j => hy'.mono fun n hn => ⟨(hn j).1, (hn j).2.1⟩) (fun j k hjk => ?_) ?_
  · -- different pairs
    have h1 := tendsto_nhds_unique_of_frequently_eq (hyt j) (hyt k) (hjk.mono fun n hn => hn.1)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h1
    have h3 : ∀ δ : ℝ≥0, 0 < δ → ∃ᶠ n in atTop, ∃ v w : M n → PairSpace, (S n).pairs.IsSmooth v ∧
        (S n).pairs.IsSmooth w ∧ IsGaugeEquivalent (T n) v w ∧
        eLpNorm (fun p => v p - (X n).glue (z j).1.2 (z j).2.2 p) 2 (T n).volume ≤ δ ∧
        eLpNorm (fun p => w p - (X n).glue (z k).1.2 (z k).2.2 p) 2 (T n).volume ≤ δ :=
      fun δ hδ => (hjk.and_eventually (hy'.and ((hyz j δ hδ).and (hyz k δ hδ)))).mono
        fun n ⟨⟨_, h4⟩, h5, ⟨_, J, hJ, hJδ⟩, _, J', hJ', hJδ'⟩ => ⟨_, _, (h5 j).1.1.isField.1,
          (h5 k).1.1.isField.1, h4, hJ.eLpNorm_two_le.1.trans (enorm_le_coe.2 hJδ),
            hJ'.eLpNorm_two_le.1.trans (enorm_le_coe.2 hJδ')⟩
    have hj := hz.isZeroPair j
    have hk := hz.isZeroPair k
    obtain ⟨i, -, hi⟩ := hz.existsUnique (z k) hk
    have h4 := isGaugeEquivalent_of_frequently hX.tendsto
      (fun n => (hX.isNeckOf n).isIdentification_plus_left)
      (fun n => (hX.isNeckOf n).isIdentification_plus_right) hj.left.isField.1 hj.right.isField.1
      hk.left.isField.1 hk.right.isField.1 h3
    have h5 := isGaugeEquivalent_of_frequently (X := fun n => (X n).swap) hX.tendsto
      (fun n => (hX.isNeckOf n).isIdentification_plus_right)
      (fun n => (hX.isNeckOf n).isIdentification_plus_left) hj.right.isField.1 hj.left.isField.1
      hk.right.isField.1 hk.left.isField.1 (by simpa only [LongNeck.swap_glue] using h3)
    exact (hi j ⟨⟨h1, h4⟩, h2, h5⟩).trans (hi k ⟨⟨rfl, (equivalence_isGaugeEquivalent _).refl _⟩,
      rfl, (equivalence_isGaugeEquivalent _).refl _⟩).symm
  · -- there are no other solutions
    have h1 := eventually_forall_mem (c := c) (c' := c') hX h' h''
      (q := fun n w => ∃ j, (y j n).1 = w.1 ∧ IsGaugeEquivalent (T n) (y j n).2 w.2)
      (fun w hw => ?_) 0
    · filter_upwards [h1] with n hn w hw hr
      exact hn 0 ⟨le_rfl, le_rfl⟩ w ⟨hw.1, hw.2.1, hr.hasDimension⟩
        ⟨subset_closure hw.2.2.1, subset_closure hw.2.2.2⟩
    obtain ⟨j, ⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz.existsUnique w hw
    obtain ⟨A, hA, h5⟩ := hw.exists_isWithin_glue (hz.isZeroPair j).toIsMatched hX.isNeckOf
      hX.tendsto ((equivalence_isGaugeEquivalent T').symm h2)
      ((equivalence_isGaugeEquivalent T'').symm h4)
    refine ⟨min (δ j) (δ j / A), lt_min (hδ j) (div_pos (hδ j) hA), ?_⟩
    filter_upwards [h5, hyu j] with n h5 h6 u v hu huv h7 h8
    obtain ⟨v', hv, hv'⟩ := h5 _ v (h8.mono (min_le_right _ _))
    obtain ⟨h9, h10⟩ := h6 u hu v' ((equivalence_isGaugeEquivalent _).trans huv hv)
      (by rw [h1, h3]; exact h7.trans (min_le_left _ _)) (by rwa [mul_div_cancel₀ _ hA.ne'] at hv')
    exact ⟨j, h9.symm, h10⟩

end FurtherProofs.MonopoleKnot
