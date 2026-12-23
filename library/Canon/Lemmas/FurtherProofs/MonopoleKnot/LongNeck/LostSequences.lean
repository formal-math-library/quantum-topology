/-
Sequences of monopoles which lose a trajectory are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.LevelDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.AtMostOnce
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndLoss
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OntoSequence

/-!
# Monopoles at which the linearised equations are not onto

A sequence of monopoles which loses a trajectory at an end is a sequence on longer and longer necks
between the four-manifold and the cylinder.  If the limit and the trajectory are regular, then so
are members of the sequence.  So monopoles at which the linearised equations are not onto do not
lose trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.exists_tendsToPair`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A clock shows each value between those at two times. -/
private theorem exists_clock_eq {ρ a b x : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc (a - ρ) (b + ρ))) (ha : x ≤ clock ρ a g) (hb : clock ρ b g ≤ x) :
    ∃ r ∈ Icc a b, clock ρ r g = x := by
  have h0 : a - ρ ≤ b + ρ := by linarith
  have h2 {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∉ Icc (a - ρ) (b + ρ)) : window ρ (t - r) = 0 := by
    refine window_eq_zero (not_lt.1 fun h => ht ?_)
    have h := abs_lt.1 h
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine intermediate_value_Icc' hab ?_ ⟨hb, ha⟩
  have h1 : ContinuousOn (fun r => ∫ t, window ρ (t - r) * IccExtend h0 (domRestrict _ g) t)
      (Icc a b) := by
    refine continuousOn_integral_of_compact_support (k := Icc (a - ρ) (b + ρ)) isCompact_Icc
      (Continuous.continuousOn ?_) fun r t hr ht => by rw [h2 hr ht, zero_mul]
    exact (contDiff_window.continuous.comp (by fun_prop)).mul
      ((continuousOn_iff_continuous_domRestrict.1 hg).Icc_extend'.comp continuous_snd)
  refine h1.congr fun r hr => integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ Icc (a - ρ) (b + ρ)
  · exact congrArg (_ * ·) (IccExtend_of_mem h0 (domRestrict _ g) ht).symm
  · dsimp only
    rw [h2 hr ht, zero_mul, zero_mul]

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ}
  {C : Λ → (M → PairSpace) → Φ} {k : κ}

omit [I.Boundaryless] [SigmaCompactSpace M] [Fintype κ] in
/-- Invariant functions of the slices are continuous in time. -/
private theorem Ends.continuousOn_slice {f : MonopoleFloer.Field (N k).Slice → ℝ}
    (hf : (N k).IsInvariantFunction f) {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {a b : ℝ}
    (ha : 0 < a) : ContinuousOn (fun t => f ((W.toEnd k).slice v (ε k * t))) (Icc a b) := by
  obtain ⟨c, hc, hfc⟩ := hf.exists_contDiff
  have hK : (ε k * ·) '' Icc a b ⊆ (W.toEnd k).toNeck.times := by
    rintro _ ⟨t, ht, rfl⟩
    change 0 < ε k * (ε k * t)
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact ha.trans_le ht.1
  have := isCompact_iff_compactSpace.1
    ((isCompact_Icc (a := a) (b := b)).image (continuous_const_mul (ε k)))
  obtain ⟨-, -, h⟩ := (W.toEnd k).toNeck.exists_trace hK
  obtain ⟨p, hp⟩ := h v hv
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h1 : (Icc a b).domRestrict (fun t => f ((W.toEnd k).slice v (ε k * t))) =
      fun t : Icc a b => c (p ⟨ε k * t, mem_image_of_mem _ t.2⟩) :=
    funext fun t => hfc _ (Neck.isSmoothField_slice hv (hK (mem_image_of_mem _ t.2))) _
      (hp ⟨ε k * t, mem_image_of_mem _ t.2⟩)
  rw [h1]
  exact hc.continuous.comp (p.continuous.comp (by fun_prop))

/-- **Sequences which lose a trajectory late.**  The linearised equations are onto at some of the
members, if they are onto at the limit and at the trajectory. -/
private theorem Family.IsCylindricalAfter.exists_surjective (hP : P.IsCylindricalAfter W 0)
    (hC : P.HasRegularEnds W C) (hE : finrank ℝ E = 4) {o : (N k).Signs}
    {f : MonopoleFloer.Field (N k).Slice → ℝ} (hf : (N k).IsInvariantFunction f) {ρ R a : ℝ}
    (hR : ρ < R) {n : (N k).CriticalClass → (N k).CriticalClass → ℤ}
    (hn : 0 < ε k → ∀ s t, (N k).HasNumber o s t
      (fun u => (N k).cylinder.clock (k := .inr ()) f ρ (R + 4) u - a) (n s t))
    (hn' : ¬0 < ε k → ∀ s t, (N k).HasNumber o t s
      (fun u => (N k).cylinder.clock (k := .inl ()) f ρ (R + 4) u - a) (n s t))
    {x : ∀ k, (N k).CriticalClass} {d : ℤ} {l : Λ}
    (hr : ∀ s v d', (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') →
      d' < d → d' = d - 1 ∧ Surjective ((P.problem C).linearization (l, v)))
    {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l))
    (hc : ∀ r₀ : ℝ, ∀ᶠ n in atTop, ∃ r ≥ r₀, W.clock f ρ r (z n).2 = a) :
    ∃ n, Surjective ((P.problem C).linearization (z n)) := by
  classical
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually fun i : ℕ => hc (i + |R| + 10)
  choose r hr₀ hra using h
  have hr₁ (i : ℕ) : (i : ℝ) + 1 ≤ r i - R - 8 := by
    linarith [hr₀ i, le_abs_self R]
  let ψ (i : ℕ) : Ioi (0 : ℝ) := ⟨(r i - R - 8) / 2, by
    have := hr₁ i
    have h1 : (0 : ℝ) ≤ i := i.cast_nonneg
    exact mem_Ioi.2 (half_pos (show 0 < r i - R - 8 by linarith))⟩
  have hψ : Tendsto ψ atTop atTop := tendsto_Ioi_atTop.2 (tendsto_atTop_mono
    (fun i => div_le_div_of_nonneg_right ((lt_add_one _).le.trans (hr₁ i)) two_pos.le)
    (tendsto_natCast_atTop_atTop.atTop_div_const two_pos))
  have hrψ (i : ℕ) : r i = R + (2 * ψ i + 8) := by
    change r i = R + (2 * ((r i - R - 8) / 2) + 8)
    ring
  simp only [hrψ] at hra
  choose W₁ hW₁ using fun r : Ioi (0 : ℝ) => (W.isNeckOf_endNeck k r.2).exists_hasOuterEnds
  have hX := (Ends.isStretching_clock hP hC k hf hR a hW₁).comp hψ
  have hcon (i : ℕ) : S.theory.IsCondition fun (_ : Λ) v => W.clock f ρ (R + (2 * ψ i + 8)) v :=
    W.isCondition_clock hf (by
      have h4 : 0 < (ψ i : ℝ) := (ψ i).2
      linarith) Λ
  choose L hL hF hi using fun i => (hz (φ i)).2.2.level (hz (φ i)).1.isField (hcon i) a
  have hL' (i : ℕ) := (hL i).change (z := (((z (φ i)).1, ()), (z (φ i)).2))
    (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))
  have hF' (i : ℕ) := FloerAnalysis.isFredholm_equiv_comp (hF i)
    ((ContinuousLinearEquiv.prodUnique ℝ Λ Unit).prodCongr (.refl ℝ S.pairs.jets))
    ((ContinuousLinearEquiv.refl ℝ (Lp PairSpace 2 T.volume)).prodCongr (.refl ℝ (Φ × ℝ)))
  have hD (i : ℕ) : (((P.problem C).level (fun _ v => W.clock f ρ (R + (2 * (ψ i : ℝ) + 8)) v)
      a).change (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ))).HasDimension
        (((z (φ i)).1, ()), (z (φ i)).2) (d - 1) :=
    ⟨_, hL' i, (hF' i).1, (hF' i).2.trans (hi i)⟩
  have h' (s v d')
      (hv : (l, v) ∈ (P.problem C).solutions ((W.split k).ofDimension (P.problem C) s d'))
      (hd : d' ≤ d - 1) : d' = d - 1 ∧ Surjective ((P.problem C).linearization (l, v)) :=
    hr _ v d' ⟨hv.1, (W.withLimits_split s).subset hv.2.1, hv.2.2⟩ (by linarith)
  have h'' (s v d') (hv : ((), v) ∈ (((N k).family Unit).problem fun _ v =>
      ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a).solutions
        (((N k).attached (W.sign_mul_self k)).ofDimension (((N k).family Unit).problem fun _ v =>
          ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a) s d'))
      (hd : d' ≤ 0) : d' = 0 ∧ Surjective ((((N k).family Unit).problem fun _ v =>
        ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a).linearization
          ((), v)) := by
    have h1 : s = Sum.rec (fun _ => s (.inl ())) fun _ => s (.inr ()) :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    have h2 : (((N k).family Unit).problem fun _ v =>
        ((N k).attached (W.sign_mul_self k)).clock (k := .inr ()) f ρ R v - a).IsRegularTo
          {z | z.2 ∈ withLimits ((N k).attached (W.sign_mul_self k)).toEnd s} 0 := by
      rw [h1]
      exact (SliceDatum.number_attached (W.sign_mul_self k) (fun h => hn h _ _)
        fun h => hn' h _ _).1
    obtain ⟨A, hA, hAF, hAi⟩ := hv.2.2
    exact ⟨hd.antisymm (h2.nonneg ⟨hv.1, hv.2.1⟩ hv.2.2 hd),
      hA.linearization_eq ▸ h2 _ ⟨hv.1, hv.2.1⟩ A hA hAF (hAi.trans_le hd)⟩
  obtain ⟨i, h1⟩ := hX.exists_surjective hE (z := fun i => (((z (φ i)).1, ()), (z (φ i)).2))
    (c := fun j : {j // j ≠ k} => x j) (c' := fun _ : Unit => x k) (d := d - 1) (l := (l, ()))
    (fun i => ⟨⟨(hz (φ i)).1.isField, (hz (φ i)).1.equation_eq_zero,
      Prod.ext (hz (φ i)).1.condition_eq_zero (sub_eq_zero.2 (hra i))⟩, by
        refine (congrArg (withLimits (W₁ (ψ i)).toEnd) ?_).subset
          ((Ends.withLimits_of_hasOuterEnds (hW₁ (ψ i))).symm.subset (hz (φ i)).2.1)
        exact funext (Sum.rec (fun _ => rfl) fun _ => rfl), hD i⟩)
    ((hl.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds) (add_zero (d - 1)).ge h' h''
  refine ⟨φ i, ?_⟩
  have h2 := (hL' i).linearization_eq
  have h3 : Surjective (Problem.changeOperator (.prodUnique ℝ Λ Unit) (.refl ℝ (Φ × ℝ)) (L i)) :=
    h2 ▸ h1
  rw [(hL i).of_level.linearization_eq]
  intro y
  obtain ⟨w, hw⟩ := h3 (y.1, y.2, 0)
  exact ⟨_, congrArg (fun p : Lp PairSpace 2 T.volume × Φ × ℝ => (p.1, p.2.1)) hw⟩

/-- **Monopoles at which the linearised equations are not onto** do not lose trajectories: if their
dimension is `d` and their parameters converge to `l`, then a subsequence converges.  The monopoles
of smaller dimension at `l` have to be regular and of dimension `d - 1`. -/
theorem Family.HasRegularEnds.exists_tendsToPair (hP : P.HasRegularEnds W C)
    (hE : finrank ℝ E = 4) {o : ∀ k, (N k).Signs}
    {n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ} (hn : ∀ k, (N k).IsCount (o k) (n k))
    {x : ∀ k, (N k).CriticalClass} {d : ℤ} {l : Λ}
    (hr : ∀ s v d', (l, v) ∈ (P.problem C).solutions (W.ofDimension (P.problem C) s d') →
      d' < d → d' = d - 1 ∧ Surjective ((P.problem C).linearization (l, v)))
    {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d))
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l))
    (hs : ∀ n, ¬ Surjective ((P.problem C).linearization (z n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, (l, v) ∈ (P.problem C).solutions
      (W.ofDimension (P.problem C) x d) ∧ S.TendsToPair (z ∘ φ) (l, v) := by
  obtain ⟨φ, hφ, v, h | ⟨k, s, τ, hsx, -, hτ, h⟩⟩ := hP.exists_tendsto_or_loss
    (fun s v d' hv => (lt_or_ge d' d).elim (fun h => (hr s v d' hv h).1.ge)
      (sub_le_self d one_pos.le).trans) hz hl
  · exact ⟨φ, hφ, v, h.1, h.2.1⟩
  exfalso
  have := (hP.isRegular k).finite_criticalClass
  obtain ⟨f, hf, δ, hδ, hfx⟩ := SliceDatum.exists_isClock (x k)
  have hZ : (N k).IsIndicator f {x k}ᶜ := by
    refine ⟨δ, hδ, fun y hy t ht => ?_⟩
    by_cases htx : t = x k
    · rw [(hfx y hy).1 (htx ▸ ht), indicator_of_notMem (not_not.2 htx)]
    · rw [(hfx y hy).2 t htx ht, indicator_of_mem htx, Pi.one_apply]
  obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := (((hn k).outgoing hf hZ).and ((hn k).incoming hf hZ)).and
    (eventually_ge_atTop 2) |>.exists
  have hρ' : ρ ∈ Icc (ρ - 1) (ρ + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨R, hR⟩ := h δ hδ
  -- the clocks are late
  have hc (r₀ : ℝ) : ∀ᶠ n in atTop, ∃ r ≥ r₀, W.clock f ρ r (z (φ n)).2 = ρ := by
    set r₁ := max r₀ (|R| + ρ + 1) with hr₁
    have h3 : |R| + ρ + 1 ≤ r₁ := le_max_right _ _
    filter_upwards [hR, hτ.eventually_ge_atTop (r₁ + ρ + |R|)] with n ⟨_, h4, h5⟩ h6
    have hv := (hz (φ n)).1.isField.1
    have h7 {t : ℝ} (ht : 0 < t) : ε k * (ε k * t) = t := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h8 {t : ℝ} (ht : 0 < t) :
        MonopoleFloer.IsSmoothField ((W.toEnd k).slice (z (φ n)).2 (ε k * t)) :=
      Neck.isSmoothField_slice hv ((h7 ht).symm ▸ ht : 0 < ε k * (ε k * t))
    have hR1 := le_abs_self R
    have hR0 := abs_nonneg R
    obtain ⟨r, hr, h9⟩ := exists_clock_eq (ρ := ρ) (a := r₁) (b := τ n + |R| + ρ) (x := ρ)
      (by linarith) (by linarith) (Ends.continuousOn_slice hf hv (by linarith))
      (le_trans (by linarith) (le_clock (by linarith) fun t ht ht' => (hfx _ (h8 (by linarith))).2 s
        hsx (h5 _ (by rw [h7 (by linarith)]; linarith) (by rw [h7 (by linarith)]; linarith))))
      ((clock_eq_zero fun t ht => (hfx _ (h8 (by linarith))).1
        (h4 _ (by rw [h7 (by linarith)]; linarith))).trans_le (by linarith))
    exact ⟨r, (le_max_left _ _).trans hr.1, h9⟩
  -- later ends
  obtain ⟨R₁, hR₁, hP₁⟩ := hP.hasEnds.isAdapted.exists_isCylindricalAfter
  have h3 := W.isShift_late hR₁
  have h4 (s d') : (W.late hR₁).ofDimension (P.problem C) s d' = W.ofDimension (P.problem C) s d' :=
    congrArg (fun K => {z : Λ × (M → PairSpace) | z.2 ∈ K ∧ (P.problem C).HasDimension z d'})
      (h3.withLimits_eq s)
  obtain ⟨m, hm⟩ := ((hP₁ R₁ le_rfl).late hR₁).exists_surjective (h3.hasRegularEnds hP) hE hf
    (lt_add_one ρ) (a := ρ) (o := o k) (n := fun s t => if 0 < ε k then
      (({x k}ᶜ : Set _).indicator 1 s - ({x k}ᶜ : Set _).indicator 1 t) * n k s t else
        (({x k}ᶜ : Set _).indicator 1 t - ({x k}ᶜ : Set _).indicator 1 s) * n k t s)
    (fun h s t => by
      rw [if_pos h]
      exact h1 ρ hρ' _ (by linarith) s t)
    (fun h s t => by
      rw [if_neg h]
      exact h2 ρ hρ' _ (by linarith) t s)
    (x := x) (d := d) (l := l) (by simpa only [h4] using hr) (z := z ∘ φ)
    (by simpa only [h4, comp_apply] using fun n => hz (φ n)) (hl.comp hφ.tendsto_atTop) fun r₀ =>
      (hc (r₀ + R₁)).mono fun n ⟨r, hr, h⟩ => ⟨r - R₁, by linarith, by
        rw [Ends.clock_late, sub_add_cancel]
        exact h⟩
  exact hs _ hm

end SpincBundle

end FurtherProofs.MonopoleKnot
