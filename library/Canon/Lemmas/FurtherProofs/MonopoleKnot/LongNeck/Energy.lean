/-
The energy of monopoles on the halves of four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Limit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# The energy of monopoles on long necks

A monopole on a four-manifold with a long neck is a monopole on each half up to the middle of the
neck.  There the values of the functional on the two halves cancel.  So the energy on both halves is
bounded by the limits of the functional on the other ends, whatever the length of the neck.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsHalf.exists_eq`: monopoles on a half.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.HasEnergyAtMost.congr`: the energy depends on the
  values before the middle of the neck.
* `FurtherProofs.MonopoleKnot.IsStretching.exists_hasEnergyAtMost`: the bound of the energy.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer
open FurtherProofs.PropertyP (neckLeft contDiff_neckLeft neckLeft_eq_zero neckLeft_eq_one
  lateTime_of_ge monotone_lateTime)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  [BoundarylessManifold I' L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S'.Family Λ'} {j : OpenPartialHomeomorph L M}
  {s : L → ℝ} {σ : M → ℝ} {r R₀ : ℝ} {f : Λ → Λ'}

/-- **Monopoles on a half.**  They are cut off near the end of the neck. -/
theorem SpincBundle.Family.IsHalf.exists_eq (hP : P.IsHalf P' j s r R₀ f)
    (hj : T'.IsNeckHalf T j s σ r) (hs : T'.IsNeckTime s) (hσ : T.IsNeckTime σ) (hr : 0 < r) {q : ℝ}
    (hq : q < 2) (hR : R₀ ≤ q * r) (hp : S'.plus.IsIdentification S.plus j) {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) {l : Λ}
    (h : ∀ y, S.theory.equation (P.metric l) u y + P.term l u y = 0) :
    ∃ v, S'.pairs.IsSmooth v ∧ (∀ x, s x < q * r → v x = u (j x)) ∧
      ∀ x, s x < q * r → S'.theory.equation (P'.metric (f l)) v x + P'.term (f l) v x = 0 := by
  have hq0 : 0 < 2 - q := sub_pos.2 hq
  obtain ⟨a, ha, haq⟩ : ∃ a > 0, a * (2 - q) = 2 :=
    ⟨_, div_pos two_pos hq0, div_mul_cancel₀ _ hq0.ne'⟩
  have h1 := hj.isSharedCutoff hs hσ hr (p := fun t => neckLeft (a * t - a * (3 * q - 2) / 4))
    (q := q / 2) (D := a * neckSlope) (contDiff_neckLeft.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)) (fun _ => Real.abs_cos_le_one _) (by linarith)
    (fun t ht => neckLeft_eq_zero (by nlinarith)) fun t => by
      rw [deriv_comp_mul_left a (fun y => neckLeft (y - a * (3 * q - 2) / 4)), deriv_comp_sub_const,
        smul_eq_mul, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (abs_deriv_neckLeft_le _) ha.le
  have h2 (x : L) (hx : s x < q * r) :
      neckLeft (a * (s x / r - 1) - a * (3 * q - 2) / 4) • u (j x) = u (j x) := by
    have h3 : s x / r < q := (div_lt_iff₀ hr).2 hx
    rw [neckLeft_eq_one (by nlinarith), one_smul]
  refine ⟨_, h1.isSmooth_smul_comp (SpincBundle.isIdentification_pairs hp) hu, h2, fun x hx => ?_⟩
  have h3 : ∀ᶠ y in 𝓝 x, s y < q * r :=
    hs.contMDiff.continuous.continuousAt.eventually_lt continuousAt_const hx
  have hqr : q * r < 2 * r := mul_lt_mul_of_pos_right hq hr
  have h4 : x ∈ j.source := by
    rw [hj.source_eq]
    exact hx.trans hqr
  rw [← h (j x), hP.term_eq l hR hqr.le h2 x hx, ← SpincBundle.theory_equation_comp hp h4
    (h3.mono fun y hy => hP.metric_eq l y (hy.trans hqr)) hu]
  exact congrArg (· + _) (SpincBundle.equation_congr (SpincBundle.stretchPair_congr (h3.mono h2)))

end Half

/-- The same function on two kinds of ends. -/
private theorem lt_elim {K κ : Type*} {t b c : ℝ} (hb : t < b) (hc : t < c) :
    ∀ k : K ⊕ κ, t < Sum.elim (fun _ => b) (fun _ => c) k :=
  Sum.rec (fun _ => hb) fun _ => hc

/-- Two inequalities with different factors. -/
private theorem le_max_mul_add {e e' A A' p q : ℝ} (he : 0 ≤ e) (he' : 0 ≤ e') (hA : 0 < A)
    (hA' : 0 < A') (h : e ≤ A * p) (h' : e' ≤ A' * q) : e ≤ max A A' * (p + q) := by
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_right (he.trans h) hA
  have hq : 0 ≤ q := nonneg_of_mul_nonneg_right (he'.trans h') hA'
  exact h.trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hq) hp
    (hA.le.trans (le_max_left _ _)))

section End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {K κ : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {ε : K → ℝ}
  {ε₁ : κ → ℝ}

/-- The time of points of an end. -/
private theorem time_map_eq {W' : S'.Ends N ε} (k : K) {t : ℝ} (ht : 0 < t) (y : (N k).Slice) :
    (ε k * t, y) ∈ (W'.map k).source ∧ W'.time (W'.map k (ε k * t, y)) = t := by
  have h1 : ε k * (ε k * t) = t := by rw [← mul_assoc, W'.sign_mul_self, one_mul]
  have h2 : (ε k * t, y) ∈ (W'.map k).source := (W'.mem_source_map _ _).2 (ht.trans_eq h1.symm)
  exact ⟨h2, (W'.isEndSystem.apply_map k _ h2).trans h1⟩

variable {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {v w : L → PairSpace} {t₀ b B : ℝ}

section Time

variable {s : L → ℝ} {r : ℝ} (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s)
  (hr : 0 < r)
include hs hr

/-- Points of the half before the middle of the neck. -/
private theorem lt_of_time_le {x : L}
    (hx : ∀ k, x ∈ (W'.map (.inl k)).target → W'.time x ≤ r + 3) : s x < 5 / 4 * r := by
  by_cases h : ∃ k, x ∈ (W'.map (.inl k)).target
  · obtain ⟨k, hk⟩ := h
    have h1 := (W'.map (.inl k)).map_target hk
    have h2 : W'.map (.inl k) ((W'.map (.inl k)).symm x) = x := (W'.map (.inl k)).right_inv hk
    have h3 : (W'.toEnd (.inl k)).toMetricEnd.sign * ((W'.map (.inl k)).symm x).1 = W'.time x :=
      (W'.isEndSystem.apply_map (.inl k) _ h1).symm.trans (congrArg W'.time h2)
    rw [← h2]
    refine (hs.apply_map k _ h1).trans_lt ((monotone_lateTime (b := r + 2) ?_).trans_lt ?_)
    · linarith [hx k hk]
    · rw [lateTime_of_ge (by linarith), add_sub_cancel_right]
      linarith
  · rw [hs.eq_neg_one x fun h' => h (mem_iUnion.1 h')]
    linarith

/-- Points of the neck before its middle. -/
private theorem lt_of_neck (k : K) {t : ℝ} (ht : 0 < t) (htr : t ≤ r + 3) (y : (N k).Slice) :
    s (W'.map (.inl k) (ε k * t, y)) < 5 / 4 * r :=
  lt_of_time_le hs hr fun _ _ => (time_map_eq (W' := W') (.inl k) ht y).2.trans_le htr

/-- Points of the outer ends. -/
private theorem lt_of_outer (k : κ) {t : ℝ} (ht : 0 < t) (y : (N₁ k).Slice) :
    s (W'.map (.inr k) (ε₁ k * t, y)) < 5 / 4 * r :=
  lt_of_time_le hs hr fun k' hk' => absurd hk' (disjoint_left.1 (W'.isEndSystem.disjoint
    (Sum.inr_ne_inl (a := k') (b := k))) ((W'.map (.inr k)).map_source
      (time_map_eq (W' := W') (.inr k) ht y).1))

end Time

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]

/-- The energy of a pair depends on its values before the middle of the neck. -/
theorem SpincBundle.Ends.HasEnergyAtMost.congr {s : L → ℝ} {r : ℝ}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (hr : 0 < r) (ht₀ : 0 < t₀)
    (htr : t₀ ≤ r) (hvw : ∀ x, s x < 5 / 4 * r → v x = w x)
    (h : W'.HasEnergyAtMost t₀ (r + 3) B v) : W'.HasEnergyAtMost t₀ (r + 3) B w where
  integral_le := by
    refine (setIntegral_congr_fun (measurableSet_le W'.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x hx => ?_).trans_le h.integral_le
    have h1 : w =ᶠ[𝓝 x] v := (hs.contMDiff.continuous.continuousAt.eventually_lt continuousAt_const
      (lt_of_time_le hs hr fun k _ => by linarith [show W'.time x ≤ t₀ from hx])).mono
        fun y hy => (hvw y hy).symm
    have h2 : (fun y => (w y).fst) =ᶠ[𝓝 x] fun y => (v y).fst :=
      h1.fun_comp fun p : PairSpace => p.fst
    simp only [SpincBundle.energyDensity, SpincBundle.curvature_congr h2, h1.self_of_nhds]
  integral_neck_le k := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le (h.integral_neck_le k)
    rw [uIcc_of_le (by linarith)] at ht
    have h1 : (W'.toEnd (.inl k)).slice w (ε k * t) = (W'.toEnd (.inl k)).slice v (ε k * t) :=
      SliceDatum.slices_congr fun y => (hvw _ (lt_of_neck hs hr k (ht₀.trans_le ht.1) ht.2 y)).symm
    simp only [SpincBundle.End.gradient, h1]
  integral_end_le k c hc := by
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le (h.integral_end_le k c hc)
    rw [uIcc_of_le hc] at ht
    have h1 : (W'.toEnd (.inr k)).slice w (ε₁ k * t) = (W'.toEnd (.inr k)).slice v (ε₁ k * t) :=
      SliceDatum.slices_congr fun y => (hvw _ (lt_of_outer hs hr k (ht₀.trans_le ht.1) y)).symm
    simp only [SpincBundle.End.gradient, h1]

variable [Fintype K] [Fintype κ]

/-- The energy up to given times of the ends is not negative. -/
private theorem energy_nonneg {N : K → SliceDatum} {ε : K → ℝ} (W' : S'.Ends N ε) {b : K → ℝ}
    (hb : ∀ k, t₀ < b k) : 0 ≤ ∫ x in {x | W'.time x ≤ t₀},
      (S'.energyDensity (fun y => (v y).fst) x + ‖(v x).snd‖ ^ 4) ∂T'.volume +
        ∑ k, ∫ t in t₀..b k, fieldInner (W'.toEnd k).datum.frame
          ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t))
            ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t)) :=
  add_nonneg (integral_nonneg fun x =>
    add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity))
      (Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg (hb k).le fun t _ =>
        fieldInner_self_nonneg _ _)

/-- The energy of a pair on a half, if the sums up to later and later times on the outer ends have
bounds that converge. -/
private theorem hasEnergyAtMost_of_tendsto (hv : S'.pairs.IsSmooth v) (ht₀ : 0 < t₀) (htb : t₀ < b)
    {F : ℝ → ℝ} (hF : Tendsto F atTop (𝓝 B))
    (h : ∀ᶠ c in atTop, ∫ x in {x | W'.time x ≤ t₀},
      (S'.energyDensity (fun y => (v y).fst) x + ‖(v x).snd‖ ^ 4) ∂T'.volume +
        ∑ k, ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, fieldInner (W'.toEnd k).datum.frame
          ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t))
            ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t)) ≤ F c) :
    W'.HasEnergyAtMost t₀ b B v := by
  set e : ℝ := ∫ x in {x | W'.time x ≤ t₀},
    (S'.energyDensity (fun y => (v y).fst) x + ‖(v x).snd‖ ^ 4) ∂T'.volume
  set g : K ⊕ κ → ℝ → ℝ := fun k t => fieldInner (W'.toEnd k).datum.frame
    ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t))
      ((W'.toEnd k).gradient v ((W'.toEnd k).sign * t))
  have hg (k t) : 0 ≤ g k t := fieldInner_self_nonneg _ _
  have he : 0 ≤ e := integral_nonneg fun x =>
    add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  have h1 (a : ℝ) (ha : ∀ᶠ c in atTop, a ≤ e +
      ∑ k, ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, g k t) : a ≤ B :=
    ge_of_tendsto hF ((ha.and h).mono fun c hc => hc.1.trans hc.2)
  have h2 {c : ℝ} (hc : t₀ < c) (k : K ⊕ κ) :
      0 ≤ ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, g k t :=
    intervalIntegral.integral_nonneg (lt_elim htb hc k).le fun t _ => hg k t
  have h3 {c : ℝ} (hc : t₀ < c) (k : K ⊕ κ) :
      ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, g k t ≤
        e + ∑ k, ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, g k t :=
    (Finset.single_le_sum (f := fun k => ∫ t in t₀..Sum.elim (fun _ => b) (fun _ => c) k, g k t)
      (fun k _ => h2 hc k) (Finset.mem_univ k)).trans (le_add_of_nonneg_left he)
  refine ⟨h1 e ?_, fun k => h1 _ ?_, fun k c hc => h1 _ ?_⟩
  · filter_upwards [eventually_gt_atTop t₀] with c hc using
      le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => h2 hc k)
  · filter_upwards [eventually_gt_atTop t₀] with c hc using h3 hc (.inl k)
  · filter_upwards [eventually_gt_atTop c] with c' hc'
    refine le_trans ?_ (h3 (hc.trans_lt hc') (.inr k))
    have h4 := isSmoothMap_gradient (SeibergWitten.contMDiff_direction (N₁ k).isLocalFrameOn
      (N₁ k).field (N₁ k).contMDiff_field (N₁ k).field_ne_zero) (N₁ k).isTame.smooth
    refine intervalIntegral.integral_mono_interval le_rfl hc hc'.le (.of_forall (hg (.inr k)))
      (((W'.toEnd (.inr k)).toNeck.continuousOn_fieldInner_slice hv h4 h4).comp
        (continuous_const_mul (ε₁ k)).continuousOn fun t ht =>
          ((W'.toEnd (.inr k)).mem_times _).2 ?_).intervalIntegrable
    rw [Sum.elim_inr, uIcc_of_le (hc.trans hc'.le)] at ht
    exact (ht₀.trans_le ht.1).trans_eq ((mul_assoc _ _ _).symm.trans
      ((congrArg (· * t) (W'.sign_mul_self (.inr k))).trans (one_mul t))).symm

end End

section Sequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, BoundarylessManifold I (M n)] {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {Q : Set (Λ × Λ')}

/-- **The energy on the halves** of monopoles on longer and longer necks is bounded by the limits of
the functional on the outer ends. -/
theorem IsStretching.exists_hasEnergyAtMost (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (hQ : IsCompact Q) : ∃ t₁, ∀ t₀ ≥ t₁, ∃ A > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ m ∈ Q,
      ∀ (u : M n → PairSpace) (ℓ : κ ⊕ κ' → ℝ), (S n).pairs.IsSmooth u →
      (∀ p, (S n).theory.equation ((P n).metric m) u p + (P n).term m u p = 0) →
      (∀ k, Tendsto (fun t => ((W n).toEnd k).datum.functional
        (((W n).toEnd k).slice u (((W n).toEnd k).sign * t))) atTop (𝓝 (ℓ k))) →
      W'.HasEnergyAtMost t₀ (r n + 3) (A * (B - ∑ k, ((W n).toEnd k).sign * ℓ k)) (u ∘ (X n).left) ∧
      W''.HasEnergyAtMost t₀ (r n + 3) (A * (B - ∑ k, ((W n).toEnd k).sign * ℓ k))
        (u ∘ (X n).right) := by
  obtain ⟨R₀, hR₀⟩ := hX.exists_isHalf
  obtain ⟨t₁, h₁⟩ := SpincBundle.Family.exists_energy_le_until W'.isEndSystem P'
    hX.hasRegularEnds_left.hasEnds.isAdapted (hQ.image continuous_fst)
  obtain ⟨t₂, h₂⟩ := SpincBundle.Family.exists_energy_le_until W''.isEndSystem P''
    hX.hasRegularEnds_right.hasEnds.isAdapted (hQ.image continuous_snd)
  refine ⟨max (max t₁ t₂) 1, fun t₀ ht₀ => ?_⟩
  obtain ⟨A', hA', D', hD'⟩ := h₁ t₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ht₀))
  obtain ⟨A'', hA'', D'', hD''⟩ := h₂ t₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ht₀))
  refine ⟨max A' A'', lt_max_of_lt_left hA', D' + D'', ?_⟩
  filter_upwards [hX.tendsto.eventually_ge_atTop (max R₀ t₀)] with n hn m hm u ℓ hu hue hℓ
  have hN := hX.isNeckOf n
  have hr := (X n).pos
  have hrt : t₀ ≤ r n := (le_max_right _ _).trans hn
  have ht : 0 < t₀ := zero_lt_one.trans_le ((le_max_right _ _).trans ht₀)
  obtain ⟨v', hv', hvu', he'⟩ := (hR₀ n).1.exists_eq (X n).isNeckHalf_left (X n).isNeckTime_left
    (X n).isNeckTime hr (q := 5 / 4) (by norm_num) (by linarith [(le_max_left R₀ t₀).trans hn])
      hN.isIdentification_plus_left hu hue
  obtain ⟨v'', hv'', hvu'', he''⟩ := (hR₀ n).2.1.exists_eq (X n).isNeckHalf_right
    (X n).isNeckTime_right (X n).isNeckTime.neg hr (q := 5 / 4) (by norm_num)
      (by linarith [(le_max_left R₀ t₀).trans hn]) hN.isIdentification_plus_right hu hue
  -- the functional in the middle of the neck
  have h3 (k : K) : (W''.toEnd (.inl k)).slice v'' (ε' k * (r n + 3)) =
      (W'.toEnd (.inl k)).slice v' (ε k * (r n + 3)) := SliceDatum.slices_congr fun y => by
    have h4 := hN.apply_neck k (r n + 3) y ⟨by linarith, by linarith⟩
    rw [show ε k * (r n + 3 - (2 * r n + 6)) = ε' k * (r n + 3) by rw [hN.sign_eq]; ring] at h4
    exact (hvu'' _ (lt_of_neck hN.isEndTime_right hr k (by linarith) le_rfl y)).trans
      ((congrArg u h4).symm.trans (hvu' _ (lt_of_neck hN.isEndTime_left hr k (by linarith)
        le_rfl y)).symm)
  set x := ∑ k, ε k * (N k).functional ((W'.toEnd (.inl k)).slice v' (ε k * (r n + 3)))
  set a : ℝ → ℝ := fun c =>
    ∑ k, ε₁ k * (N₁ k).functional ((W'.toEnd (.inr k)).slice v' (ε₁ k * c))
  set b : ℝ → ℝ := fun c =>
    ∑ k, ε₂ k * (N₂ k).functional ((W''.toEnd (.inr k)).slice v'' (ε₂ k * c))
  -- the functional on the outer ends
  have h4 : Tendsto (fun c => a c + b c) atTop (𝓝 (∑ k, ((W n).toEnd k).sign * ℓ k)) := by
    rw [Fintype.sum_sum_type]
    refine (tendsto_finsetSum _ fun k _ => (((hℓ (.inl k)).congr' ?_).const_mul (ε₁ k))).add
      (tendsto_finsetSum _ fun k _ => (((hℓ (.inr k)).congr' ?_).const_mul (ε₂ k)))
    · filter_upwards [eventually_gt_atTop 0] with c hc
      refine congrArg (N₁ k).functional (SliceDatum.slices_congr fun y => ?_)
      exact (congrArg u ((hX.hasOuterEnds n).apply_left k (ε₁ k * c, y)
        (time_map_eq (W' := W n) (.inl k) hc y).1)).trans
          (hvu' _ (lt_of_outer hN.isEndTime_left hr k hc y)).symm
    · filter_upwards [eventually_gt_atTop 0] with c hc
      refine congrArg (N₂ k).functional (SliceDatum.slices_congr fun y => ?_)
      exact (congrArg u ((hX.hasOuterEnds n).apply_right k (ε₂ k * c, y)
        (time_map_eq (W' := W n) (.inr k) hc y).1)).trans
          (hvu'' _ (lt_of_outer hN.isEndTime_right hr k hc y)).symm
  have h5 := (h4.const_sub (D' + D'')).const_mul (max A' A'')
  -- the energy on both halves
  have h6 {c : ℝ} (hc : t₀ + 2 < c) := hD' m.1 (mem_image_of_mem _ hm) v'
    (Sum.elim (fun _ => r n + 3) fun _ => c) hv' (lt_elim (by linarith) hc)
      fun y hy => he' y (lt_of_time_le hN.isEndTime_left hr fun k => hy (.inl k))
  have h7 {c : ℝ} (hc : t₀ + 2 < c) := hD'' m.2 (mem_image_of_mem _ hm) v''
    (Sum.elim (fun _ => r n + 3) fun _ => c) hv'' (lt_elim (by linarith) hc)
      fun y hy => he'' y (lt_of_time_le hN.isEndTime_right hr fun k => hy (.inl k))
  have h8 (c : ℝ) : ∑ k, (W'.toEnd k).sign * (W'.toEnd k).datum.functional ((W'.toEnd k).slice v'
      ((W'.toEnd k).sign * Sum.elim (fun _ => r n + 3) (fun _ => c) k)) = x + a c :=
    Fintype.sum_sum_type _
  have h9 (c : ℝ) : ∑ k, (W''.toEnd k).sign * (W''.toEnd k).datum.functional
      ((W''.toEnd k).slice v'' ((W''.toEnd k).sign * Sum.elim (fun _ => r n + 3) (fun _ => c) k)) =
        -x + b c := by
    refine (Fintype.sum_sum_type _).trans (congrArg (· + b c) ?_)
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (Finset.sum_neg_distrib _)
    exact (congrArg₂ (· * (N k).functional ·) (hN.sign_eq k) (h3 k)).trans (neg_mul _ _)
  have h10 {c : ℝ} (hc : t₀ + 2 < c) := energy_nonneg W' (v := v')
    (lt_elim (show t₀ < r n + 3 by linarith) (show t₀ < c by linarith))
  have h11 {c : ℝ} (hc : t₀ + 2 < c) := energy_nonneg W'' (v := v'')
    (lt_elim (show t₀ < r n + 3 by linarith) (show t₀ < c by linarith))
  constructor
  · refine SpincBundle.Ends.HasEnergyAtMost.congr hN.isEndTime_left hr ht hrt hvu'
      (hasEnergyAtMost_of_tendsto hv' ht (by linarith) h5 ?_)
    filter_upwards [eventually_gt_atTop (t₀ + 2)] with c hc
    refine (le_max_mul_add (h10 hc) (h11 hc) hA' hA'' (h6 hc) (h7 hc)).trans_eq ?_
    rw [h8, h9]
    ring
  · refine SpincBundle.Ends.HasEnergyAtMost.congr hN.isEndTime_right hr ht hrt hvu''
      (hasEnergyAtMost_of_tendsto hv'' ht (by linarith) h5 ?_)
    filter_upwards [eventually_gt_atTop (t₀ + 2)] with c hc
    refine (le_max_mul_add (h11 hc) (h10 hc) hA'' hA' (h7 hc) (h6 hc)).trans_eq ?_
    rw [h8, h9, max_comm]
    ring

end Sequences

end FurtherProofs.MonopoleKnot
