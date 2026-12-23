/-
Sequences of monopoles on longer and longer necks at which the linearised equations are onto.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearOnto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NearSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OntoSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Patching
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SequenceLimits

/-!
# Sequences of monopoles on longer and longer necks

Monopoles of one dimension on longer and longer necks have limits on both halves.  Let the
linearised equations be onto at the monopoles of the smallest dimensions on the halves.  If the sum
of these dimensions is not smaller than that of the sequence, then the sequence is near glued pairs,
so the linearised equations are onto at some of its members.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretching.exists_isSolution_isWithin`: transforms near glued
  pairs.
* `FurtherProofs.MonopoleKnot.IsStretching.exists_surjective`: sequences of monopoles.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter MonopoleFloer Module Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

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
  {C'' : Λ' → (R → PairSpace) → Φ'}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass} {d : ℤ}

omit [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ'] in
/-- **Solutions near glued pairs** have transforms near them which are solutions. -/
theorem IsStretching.exists_isSolution_isWithin (hE : finrank ℝ E = 4)
    (h : IsStretching atTop X W' W'' W P P' P'' C C' C'') {w : Λ × (L → PairSpace)}
    {w' : Λ' × (R → PairSpace)}
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' w w') {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ᶠ i in atTop, ∀ z, ((P i).problem (C i)).IsSolution z → ∀ v,
      IsGaugeEquivalent (T i) z.2 v → ‖z.1 - (w.1, w'.1)‖ ≤ δ →
        (S i).IsWithin δ v ((X i).glue w.2 w'.2) →
          ∃ v', ((P i).problem (C i)).IsSolution (z.1, v') ∧ IsGaugeEquivalent (T i) z.2 v' ∧
            (S i).IsWithin e v' ((X i).glue w.2 w'.2) := by
  obtain ⟨x, y₁, y₂, hx, hy₁, hy₂, ha, hb⟩ := hz.exists_limits
  have hn (k) := (h.hasRegularEnds_left.isRegular (.inl k)).isNondegenerate (hx k).toIsMonopole
  have hn₁ (k) := (h.hasRegularEnds_left.isRegular (.inr k)).isNondegenerate (hy₁ k).isMonopole
  have hn₂ (k) := (h.hasRegularEnds_right.isRegular (.inr k)).isNondegenerate (hy₂ k).isMonopole
  obtain ⟨R₀, hR⟩ := h.exists_isHalf
  obtain ⟨B, δ, hδ, h1⟩ := h.exists_fixing_eq_zero hE hn hn₁ hn₂ ha hb (w.1, w'.1)
  have hB : 0 < |B| + 1 := by positivity
  refine ⟨min δ (e / (|B| + 1)), lt_min hδ (div_pos he hB), ?_⟩
  filter_upwards [h1, (h.tendsto.atTop_div_const two_pos).eventually_ge_atTop R₀]
    with i h1 hr z hz' v hv hzw ⟨J, hJ, hJd⟩
  obtain ⟨g, v', J', hg, h0, hJ', hJJ'⟩ := h1 z.1 (hzw.trans (min_le_left _ _)) _ J hJ
    (hJd.trans (min_le_left _ _))
  obtain ⟨G, hG, -, hG0⟩ := (h.isNeckOf i).exists_isSecondSliceMap_glue (h.hasOuterEnds i)
    (h.hasRegularEnds i) (hR i).1 (hR i).2.1 hr (m := (w.1, w'.1))
    (fun k => (hy₁ k).isGenerator) (fun k => (hy₂ k).isGenerator) ha hb hz.left.equation_eq_zero
    hz.right.equation_eq_zero
  have hP := (P i).isGaugeInvariant_problem (h.hasRegularEnds i).isCondition
  have h2 : (w.1, w'.1) + (z.1 - (w.1, w'.1)) = z.1 := add_sub_cancel _ _
  have h3 : IsGaugeEquivalent (T i) z.2 ((X i).glue w.2 w'.2 + v') :=
    (equivalence_isGaugeEquivalent (T i)).trans hv
      ⟨g, hg.contMDiff, hg.norm_eq_one, hg.gauge_eq ▸ congrArg _ (add_sub_cancel _ v).symm⟩
  obtain ⟨u, hu, -, h4⟩ := hG0 (z.1 - (w.1, w'.1), J') (eq_zero_of_isSolution hG hJ'
    ((congrArg (fun l => ((P i).problem (C i)).equation (l, _)) h2).trans
      (hP.equation_eq_zero hz' h3)) (h2.symm ▸ h0) (by
        rw [h2]
        exact (hP.isCondition.eq_of_isGaugeEquivalent _ hz'.isField h3).symm.trans
          hz'.condition_eq_zero))
  obtain rfl := hJ'.fst.section_eq hu.fst
  refine ⟨_, h2 ▸ h4, h3, J', (congrArg ((S i).pairs.IsSecondJet J'.1)
    (add_sub_cancel_left _ v')).mpr hJ', hJJ'.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self B).trans (lt_add_one _).le)
    (norm_nonneg J)).trans ((le_div_iff₀' hB).1 (hJd.trans (min_le_right _ _)))

/-- **Sequences of monopoles on longer and longer necks.**  The linearised equations are onto at
some of them if on the halves there are no monopoles of dimensions less than `d₁` and `d₂`, and the
linearised equations are onto at those of these dimensions. -/
theorem IsStretching.exists_surjective (hE : finrank ℝ E = 4)
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    {z : ∀ n, (Λ × Λ') × (M n → PairSpace)}
    (hz : ∀ n, z n ∈ ((P n).problem (C n)).solutions ((W n).ofDimension ((P n).problem (C n))
      (fun | .inl k => c k | .inr k => c' k) d)) {l : Λ × Λ'}
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l)) {d₁ d₂ : ℤ} (hd : d ≤ d₁ + d₂)
    (h' : ∀ x a d', (l.1, a) ∈ (P'.problem C').solutions (W'.ofDimension (P'.problem C') x d') →
      d' ≤ d₁ → d' = d₁ ∧ Surjective ((P'.problem C').linearization (l.1, a)))
    (h'' : ∀ x b d', (l.2, b) ∈ (P''.problem C'').solutions
      (W''.ofDimension (P''.problem C'') x d') →
        d' ≤ d₂ → d' = d₂ ∧ Surjective ((P''.problem C'').linearization (l.2, b))) :
    ∃ n, Surjective (((P n).problem (C n)).linearization (z n)) := by
  obtain ⟨φ, u, t₀, a, b, j, j₁, j₂, hφ, hzu, hu, h, hum⟩ := hX.exists_isStretchedLimit_of_mem hz hl
  have hX₁ := hX.comp hφ.tendsto_atTop
  have hl₁ := hl.comp hφ.tendsto_atTop
  obtain ⟨⟨rfl, rfl, rfl⟩, ha, hb, hab⟩ := h.isMatched_of_le hX₁ hl₁ hd hum
    (fun x d' hz => not_lt.1 fun h1 => h1.ne (h' x a d' hz h1.le).1)
    fun x d' hz => not_lt.1 fun h1 => h1.ne (h'' x b d' hz h1.le).1
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hab.exists_mem_withLimits
  have ha' := (h' x a d₁ ⟨hab.left, hx, ha⟩ le_rfl).2
  have hb' := (h'' y b d₂ ⟨hab.right, hy, hb⟩ le_rfl).2
  obtain ⟨D', hD', -⟩ := ha
  obtain ⟨D'', hD'', -⟩ := hb
  rw [hD'.linearization_eq] at ha'
  rw [hD''.linearization_eq] at hb'
  -- transforms near the glued pair
  obtain ⟨ψ, hψ, hv⟩ := extraction_forall_of_eventually fun i : ℕ =>
    show ∀ᶠ n in atTop, ∃ v, ((P (φ n)).problem (C (φ n))).IsSolution ((z (φ n)).1, v) ∧
      IsGaugeEquivalent (T (φ n)) (z (φ n)).2 v ∧
        (S (φ n)).IsWithin (1 / (i + 1)) v ((X (φ n)).glue a b) by
      obtain ⟨δ, hδ, h1⟩ := hX₁.exists_isSolution_isWithin hE hab (e := 1 / (i + 1)) (by positivity)
      filter_upwards [h1, h.eventually_exists_isWithin hX₁.isNeckOf hX₁.tendsto
        (fun k => hX.hasRegularEnds_left.isRegular (.inl k))
        (fun k => hX.hasRegularEnds_left.isRegular (.inr k))
        (fun k => hX.hasRegularEnds_right.isRegular (.inr k)) hu ⟨x, hx⟩ ⟨y, hy⟩ hδ,
        (tendsto_iff_norm_sub_tendsto_zero.1 hl₁).eventually_le_const hδ] with n h1 ⟨v, hv, hvδ⟩ h2
      exact h1 _ (hz _).1 v ((equivalence_isGaugeEquivalent _).trans (hzu n) hv) h2 hvδ
  choose v hv hzv hvw using hv
  have h1 := (hX₁.comp hψ.tendsto_atTop).eventually_surjective hab hD' hD'' ha' hb'
    (y := fun i => ((z (φ (ψ i))).1, v i)) (.of_forall hv) (hl₁.comp hψ.tendsto_atTop)
    fun e he => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const he).mono
      fun i hi => (hvw i).mono hi
  obtain ⟨i, hi⟩ := h1.exists
  have hP := hX.hasRegularEnds (φ (ψ i))
  obtain ⟨D, hD⟩ := (W (φ (ψ i))).exists_isLinearization hP.isRegular hP.hasEnds (hv i)
    hP.isCondition
  exact ⟨φ (ψ i), ((P (φ (ψ i))).isGaugeInvariant_problem hP.isCondition).surjective_linearization
    (hv i).isField (hz _).1.isField ((equivalence_isGaugeEquivalent _).symm (hzv i)) hD
      (hD.linearization_eq ▸ hi)⟩

end FurtherProofs.MonopoleKnot
