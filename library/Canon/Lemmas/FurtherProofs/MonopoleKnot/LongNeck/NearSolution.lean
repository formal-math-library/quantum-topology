/-
Monopoles near pairs which are glued from monopoles on the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NearZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckFixing

/-!
# Monopoles near glued pairs

Let monopoles on the halves of longer and longer necks be regular and have the same limits on the
neck.  Near the glued pairs there is exactly one monopole up to gauge transformations, and it is
regular.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_isRegular`: monopoles near glued pairs are
  regular.
* `FurtherProofs.MonopoleKnot.IsStretching.exists_solution_near`: the monopole near a glued pair.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ}
  {z y w : Λ × (M → PairSpace)} {δ η : ℝ}

/-- The solution `y` is the sum of `z` and the only zero of a slice map in the ball of radius `δ`.
The norm of this zero is at most `η`. -/
private def IsOnlyZero (P : Problem S.theory Λ Φ) (z : Λ × (M → PairSpace)) (δ η : ℝ)
    (y : Λ × (M → PairSpace)) : Prop :=
  P.IsSolution y ∧ ∃ (G : Λ × S.pairs.secondJets → S.targets.jets × Φ)
    (v : Λ × S.pairs.secondJets) (w : M → PairSpace), P.IsSecondSliceMap S.targets z G ∧
      (∀ v', ‖v'‖ ≤ δ → G v' = 0 → v' = v) ∧ ‖v‖ ≤ η ∧ S.pairs.IsSecondJet v.2.1 w ∧
        S.pairs.IsBounded w ∧ y = z + (v.1, w)

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
private theorem IsOnlyZero.isWithin (h : IsOnlyZero P z δ η y) :
    ‖y.1 - z.1‖ ≤ η ∧ S.IsWithin η y.2 z.2 := by
  obtain ⟨-, G, v, w, -, -, hv, hw, -, rfl⟩ := h
  exact ⟨(congrArg norm (add_sub_cancel_left z.1 v.1)).trans_le ((norm_fst_le v).trans hv), v.2,
    (congrArg (S.pairs.IsSecondJet v.2.1) (add_sub_cancel_left z.2 w)).mpr hw,
      (norm_snd_le v).trans hv⟩

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
private theorem IsOnlyZero.isBounded (h : IsOnlyZero P z δ η y) (hz : S.pairs.IsBounded z.2) :
    S.pairs.IsBounded y.2 := by
  obtain ⟨-, G, v, w, -, -, -, -, hw, rfl⟩ := h
  exact hz.add hw

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
private theorem IsOnlyZero.mem_withLimits (h : IsOnlyZero P z δ η y) (hz : S.pairs.IsSmooth z.2)
    {κ : Type*} {e : κ → S.End} {a : ∀ k, (e k).datum.CriticalClass} (ha : z.2 ∈ withLimits e a) :
    y.2 ∈ withLimits e a := by
  obtain ⟨-, G, v, w, -, -, -, hw, hwb, rfl⟩ := h
  exact add_mem_withLimits ha hz hwb.isSmooth ((Lp.memLp _).ae_eq hw.fst.fst_ae_eq)
    (hwb.exists_bound.imp fun C hC x => (hC x).1)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Near solutions are gauge transforms** of the one which is given by the only zero. -/
private theorem IsOnlyZero.eq_and_isGaugeEquivalent (h : IsOnlyZero P z δ η y)
    (hP : IsGaugeInvariant P) (hw : P.IsSolution w) {v v' : M → PairSpace}
    (hv : IsGaugeEquivalent T w.2 v) {g : M → ℂ}
    (hg : IsGaugeBetween T z.2 (fun x => v x - z.2 x) v' g)
    (h0 : S.theory.fixing (P.metric w.1) z.2 v' = 0) {J : S.pairs.secondJets}
    (hJ : S.pairs.IsSecondJet J.1 v') (hJδ : ‖J‖ ≤ δ) (hl : ‖w.1 - z.1‖ ≤ δ) :
    w.1 = y.1 ∧ IsGaugeEquivalent T y.2 w.2 := by
  obtain ⟨-, G, u, w', hG, h1, -, hu, -, rfl⟩ := h
  have h2 : z.1 + (w.1 - z.1) = w.1 := add_sub_cancel _ _
  have h3 : IsGaugeEquivalent T w.2 (z.2 + v') := (equivalence_isGaugeEquivalent T).trans hv
    ⟨g, hg.contMDiff, hg.norm_eq_one, hg.gauge_eq ▸ congrArg _ (add_sub_cancel z.2 v).symm⟩
  have h4 : (w.1 - z.1, J) = u := by
    refine h1 _ (max_le hl hJδ) (eq_zero_of_isSolution hG hJ ?_ (h2.symm ▸ h0) ?_)
    · exact (congrArg (fun l => P.equation (l, _)) h2).trans (hP.equation_eq_zero hw h3)
    · rw [h2]
      exact (hP.isCondition.eq_of_isGaugeEquivalent _ hw.isField h3).symm.trans
        hw.condition_eq_zero
  subst h4
  obtain rfl := hJ.fst.section_eq hu.fst
  exact ⟨h2.symm, (equivalence_isGaugeEquivalent T).symm h3⟩

end One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}

/-- **Monopoles near glued pairs are regular.** -/
theorem IsStretching.eventually_isRegular (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z')
    {y : ∀ i, (Λ × Λ') × (M i → PairSpace)} (hy : ∀ᶠ i in l, ((P i).problem (C i)).IsSolution (y i))
    (hym : Tendsto (fun i => (y i).1) l (𝓝 (z.1, z'.1)))
    (hyd : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (y i).2 ((X i).glue z.2 z'.2)) :
    ∀ᶠ i in l, ((P i).problem (C i)).IsRegular (y i) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ := l.nonempty_of_neBot.some
  obtain ⟨D', hD', hI'⟩ := hr
  obtain ⟨D'', hD'', hI''⟩ := hr'
  have h1 : ∀ᶠ i in l, ((P i).problem (C i)).IsLinearization (y i)
      (((P i).problem (C i)).linearization (y i)) := hy.mono fun i hi => by
    have hP := h.hasRegularEnds i
    obtain ⟨D, hD⟩ := (W i).exists_isLinearization hP.isRegular hP.hasEnds hi hP.isCondition
    rwa [hD.linearization_eq]
  have h2 := h.isSplitting hz (hy.mono fun _ hi => hi.isField) hym hyd
    (D := fun i => ((P i).problem (C i)).linearization (y i)) h1 hD' hD''
  have h3 := (LongNeck.isExhausting_pieces PairSpace X h.tendsto
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable
    (fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
    fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right).extend
      (U := Λ × Λ') (W := Φ × Φ')
  have h4 := isInvertible_beside (hI'.comp (ContinuousLinearMap.isInvertible_equiv
    (f := ContinuousLinearEquiv.prodComm ℝ S'.pairs.jets Λ)))
      (hI''.comp (ContinuousLinearMap.isInvertible_equiv
        (f := ContinuousLinearEquiv.prodComm ℝ S''.pairs.jets Λ')))
  filter_upwards [h1, h3.eventually_isInvertible h2 h4] with i h5 h6
  exact ⟨_, h5, ContinuousLinearMap.isInvertible_comp_equiv.1 h6⟩

/-- Monopoles near glued pairs by the zeros of slice maps, if all necks are long. -/
private theorem exists_isOnlyZero_of_le (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z') {R₀ : ℝ}
    (hR : ∀ i, (P i).IsHalf P' (X i).left s (r i) R₀ Prod.fst ∧
      (P i).IsHalf P'' (X i).right s' (r i) R₀ Prod.snd ∧ R₀ ≤ r i / 2) :
    ∃ δ > 0, ∃ y : ∀ i, (Λ × Λ') × (M i → PairSpace), ∀ η > 0, ∀ᶠ i in l,
      IsOnlyZero ((P i).problem (C i)) ((z.1, z'.1), (X i).glue z.2 z'.2) δ η (y i) := by
  have hx := hz.exists_limits
  obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, ha, hb⟩ := hx
  have h1 (i : ι) := (h.isNeckOf i).exists_isSecondSliceMap_glue (h.hasOuterEnds i)
    (h.hasRegularEnds i) (hR i).1 (hR i).2.1 (hR i).2.2 (m := (z.1, z'.1))
    (fun k => (hy₁ k).isGenerator) (fun k => (hy₂ k).isGenerator) ha hb hz.left.equation_eq_zero
    hz.right.equation_eq_zero
  choose G hG hG' h0 using h1
  have h2 := h.exists_zero hz hr hr' hG fun i => (hG' i).differentiable (by simp)
  obtain ⟨δ, hδ, ζ, hζ, h2⟩ := h2
  have h3 (i : ι) : ∃ w, G i (ζ i) = 0 → (S i).pairs.IsSecondJet (ζ i).2.1 w ∧
      (S i).pairs.IsBounded w ∧ ((P i).problem (C i)).IsSolution
        (((z.1, z'.1), (X i).glue z.2 z'.2) + ((ζ i).1, w)) := by
    by_cases h3 : G i (ζ i) = 0
    · exact (h0 i _ h3).imp fun w hw _ => hw
    · exact ⟨0, fun h4 => (h3 h4).elim⟩
  choose w hw using h3
  refine ⟨δ, hδ, fun i => ((z.1, z'.1), (X i).glue z.2 z'.2) + ((ζ i).1, w i), fun η hη => ?_⟩
  filter_upwards [h2, hζ.eventually_le_const hη] with i hi h4
  obtain ⟨h5, h6, h7⟩ := hw i hi.1
  exact ⟨h7, G i, ζ i, w i, hG i, hi.2, h4, h5, h6, rfl⟩

/-- Monopoles near glued pairs by the zeros of slice maps. -/
private theorem exists_isOnlyZero (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z') :
    ∃ δ > 0, ∃ y : ∀ i, (Λ × Λ') × (M i → PairSpace), ∀ η > 0, ∀ᶠ i in l,
      IsOnlyZero ((P i).problem (C i)) ((z.1, z'.1), (X i).glue z.2 z'.2) δ η (y i) := by
  have hR := h.exists_isHalf
  obtain ⟨R₀, hR⟩ := hR
  have h1 := exists_isOnlyZero_of_le (h.comp (ψ := fun i : {i // R₀ ≤ r i / 2} => i.1)
    tendsto_comap) hz hr hr' fun i => ⟨(hR i).1, (hR i).2.1, i.2⟩
  obtain ⟨δ, hδ, y, hy⟩ := h1
  refine ⟨δ, hδ, fun i => if hi : R₀ ≤ r i / 2 then y ⟨i, hi⟩ else 0, fun η hη => ?_⟩
  filter_upwards [eventually_comap.1 (hy η hη),
    (h.tendsto.atTop_div_const two_pos).eventually_ge_atTop R₀] with i h2 hi
  rw [dif_pos hi]
  exact h2 ⟨i, hi⟩ rfl

/-- **Monopoles near glued pairs.** -/
theorem IsStretching.exists_solution_near (hE : Module.finrank ℝ E = 4)
    (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z') :
    ∃ y : ∀ i, (Λ × Λ') × (M i → PairSpace),
      (∀ᶠ i in l, ((P i).problem (C i)).IsSolution (y i) ∧ ((P i).problem (C i)).IsRegular (y i) ∧
        (S i).pairs.IsBounded (y i).2 ∧
          (y i).2 ∈ withLimits (W i).toEnd fun | .inl k => c k | .inr k => c' k) ∧
      (∀ ε > 0, ∀ᶠ i in l, ‖(y i).1 - (z.1, z'.1)‖ ≤ ε ∧
        (S i).IsWithin ε (y i).2 ((X i).glue z.2 z'.2)) ∧
      ∃ d > 0, ∀ᶠ i in l, ∀ w, ((P i).problem (C i)).IsSolution w →
        ∀ v, IsGaugeEquivalent (T i) w.2 v → ‖w.1 - (z.1, z'.1)‖ ≤ d →
          (S i).IsWithin d v ((X i).glue z.2 z'.2) →
            w.1 = (y i).1 ∧ IsGaugeEquivalent (T i) (y i).2 w.2 := by
  have h1 := exists_isOnlyZero h hz hr hr'
  have hx := hz.exists_limits
  obtain ⟨δ, hδ, y, hy⟩ := h1
  obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, ha, hb⟩ := hx
  have hn (k) := (h.hasRegularEnds_left.isRegular (.inl k)).isNondegenerate (hx k).toIsMonopole
  have hn₁ (k) := (h.hasRegularEnds_left.isRegular (.inr k)).isNondegenerate (hy₁ k).isMonopole
  have hn₂ (k) := (h.hasRegularEnds_right.isRegular (.inr k)).isNondegenerate (hy₂ k).isMonopole
  have h2 (ε : ℝ) (hε : 0 < ε) := (hy ε hε).mono fun i hi => hi.isWithin
  refine ⟨y, ?_, h2, ?_⟩
  · have h3 := h.eventually_isRegular hz hr hr' ((hy 1 one_pos).mono fun _ hi => hi.1)
      (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => (h2 ε hε).mono fun _ hi =>
        mem_closedBall_iff_norm.2 hi.1) fun d hd => (h2 d hd).mono fun _ => And.right
    filter_upwards [hy 1 one_pos, h3] with i hi h4
    have hu := (h.isNeckOf i).isAsymptotic_glue (h.hasOuterEnds i) ha hb
    have hm : ∀ k, (Sum.elim N₁ N₂ k).IsGenerator
        (match k with | .inl k => y₁ k | .inr k => y₂ k) :=
      Sum.rec (fun k => (hy₁ k).isGenerator) fun k => (hy₂ k).isGenerator
    refine ⟨hi.1, h4, hi.isBounded
      (hu.isCentre (W i).isEndSystem (h.hasRegularEnds i).hasEnds hm).isBounded,
        hi.mem_withLimits hu.1 (hu.mem_withLimits (W i).isEndSystem ?_)⟩
    rintro (k | k)
    exacts [hy₁ k, hy₂ k]
  · have h3 := h.exists_fixing_eq_zero hE hn hn₁ hn₂ ha hb (z.1, z'.1)
    obtain ⟨B, d, hd, h3⟩ := h3
    have hB : 0 < |B| + 1 := by positivity
    refine ⟨min (min d δ) (δ / (|B| + 1)), lt_min (lt_min hd hδ) (div_pos hδ hB), ?_⟩
    filter_upwards [h3, hy 1 one_pos] with i h4 hi w hw v hv hwz hvz
    obtain ⟨J, hJ, hJd⟩ := hvz
    have h5 := h4 w.1 (hwz.trans ((min_le_left _ _).trans (min_le_left _ _))) _ J hJ
      (hJd.trans ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨g, v', J', hg, h0, hJ', hJJ'⟩ := h5
    have h6 : (|B| + 1) * ‖J‖ ≤ δ := (le_div_iff₀' hB).1 (hJd.trans (min_le_right _ _))
    exact hi.eq_and_isGaugeEquivalent ((P i).isGaugeInvariant_problem
      (h.hasRegularEnds i).isCondition) hw hv hg h0 hJ' (hJJ'.trans ((mul_le_mul_of_nonneg_right
        ((le_abs_self B).trans (lt_add_one _).le) (norm_nonneg J)).trans h6))
          (hwz.trans ((min_le_left _ _).trans (min_le_right _ _)))

end FurtherProofs.MonopoleKnot
