/-
Limits of monopoles on one half of four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.LocalLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Temporal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Energy
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits on one half

On one half of four-manifolds with longer and longer necks a sequence of monopoles with bounded
energy converges, after gauge transformations and for a subsequence.  The transforms are in temporal
gauge on the ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsHalfLimit`: the limits on a half.

## Main results

* `FurtherProofs.MonopoleKnot.gauge_apply_left`: gauge transforms on the left half.
* `FurtherProofs.MonopoleKnot.SpincBundle.convergesSmoothly_congr`: the limit depends on the pairs
  before the middle of the necks.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsHalfLimit.comp`: subsequences.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsHalfLimit.gaugeTransform`: transforms under gauge
  transformations which converge and are constant in time far out.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isHalfLimit`: the limits exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r b : ℝ}

/-- **Gauge transforms on the left half** of a manifold with a long neck. -/
theorem gauge_apply_left (X : LongNeck T' s T'' s' T r) {G : M → ℂ}
    (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G) {f : L → ℂ} (h : ∀ x, s x ≤ 3 / 2 * r → G (X.left x) = f x)
    {u : M → PairSpace} {v : L → PairSpace} {x : L} (hx : s x < 3 / 2 * r)
    (hv : v x = u (X.left x)) : gauge T G u (X.left x) = gauge T' f v x := by
  have hr := X.pos
  have h1 : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (mul_lt_mul_of_pos_right (by norm_num) hr)
  have h2 : G ∘ X.left =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds hx]
      with y hy using h y (le_of_lt hy)
  rw [← gauge_comp X.isNeckHalf_left.toIsIdentification h1 (hG.mdifferentiableAt (by simp)),
    gauge_congr h2]
  simp only [gauge, Function.comp_apply, hv]

/-- **The limit on a half** depends on the pairs before the middle of the necks. -/
theorem SpincBundle.convergesSmoothly_congr [CompleteSpace E'] {S' : SpincBundle T'}
    (hs : Continuous s) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {u w : ℕ → L → PairSpace}
    {a : L → PairSpace} (h : S'.pairs.ConvergesSmoothly univ w a)
    (hu : ∀ n x, s x < 3 / 2 * r n → u n x = w n x) : S'.pairs.ConvergesSmoothly univ u a := by
  intro k Q hQ hQc δ hδ
  obtain ⟨B, hB⟩ := hQc.exists_bound_of_continuousOn hs.continuousOn
  filter_upwards [h k Q hQ hQc δ hδ, hr.eventually_gt_atTop |B|] with n hn hn' x hx
  refine (le_of_eq (MetricBundle.orderSize_congr_of_eventuallyEq k ?_)).trans (hn x hx)
  have h1 : s x < 3 / 2 * r n := by
    linarith [(le_abs_self _).trans (hB x hx), le_abs_self B, abs_nonneg B]
  filter_upwards [(isOpen_lt hs continuous_const).mem_nhds h1] with y hy
  rw [hu n y hy]

end Neck

namespace SpincBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {K κ : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {ε : K → ℝ}
  {ε₁ : κ → ℝ}

/-- On a half of manifolds with necks of the lengths `2 r n` the pairs `v n` are monopoles on the
ends from the time `t₁` on, with at most the energy `B`, up to the middle of the neck.  The gauge
transformations `g n` take them to temporal gauge there, and the transforms converge to `a`. -/
structure IsHalfLimit (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) (r : ℕ → ℝ) (t₁ B : ℝ)
    (v : ℕ → L → PairSpace) (g : ℕ → L → ℂ) (a : L → PairSpace) : Prop
    extends S'.TendstoGauge v g a where
  isSmooth_pair (n : ℕ) : S'.pairs.IsSmooth (v n)
  time_eq_zero (n : ℕ) (k : K ⊕ κ) (t : ℝ) : t₁ ≤ t →
    (W'.toEnd k).time (gauge T' (g n) (v n)) ((W'.toEnd k).sign * t) = 0
  equation_eq_zero (n : ℕ) (k : K ⊕ κ) (t : ℝ) (y : (W'.toEnd k).datum.Slice) : t₁ ≤ t →
    (k.isLeft → t ≤ r n + 4) → S'.equation (v n) ((W'.toEnd k).map ((W'.toEnd k).sign * t, y)) +
      (W'.toEnd k).term 1 (v n) ((W'.toEnd k).map ((W'.toEnd k).sign * t, y)) = 0
  integral_le (n : ℕ) (k : K ⊕ κ) (c : ℝ) : t₁ ≤ c → (k.isLeft → c = r n + 3) →
    ∫ t in t₁..c, fieldInner (W'.toEnd k).datum.frame
      ((W'.toEnd k).gradient (v n) ((W'.toEnd k).sign * t))
        ((W'.toEnd k).gradient (v n) ((W'.toEnd k).sign * t)) ≤ B

variable {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {r : ℕ → ℝ} {t₁ B : ℝ}
  {v : ℕ → L → PairSpace} {g : ℕ → L → ℂ} {a : L → PairSpace}

/-- Subsequences. -/
theorem IsHalfLimit.comp (h : W'.IsHalfLimit r t₁ B v g a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    W'.IsHalfLimit (r ∘ φ) t₁ B (v ∘ φ) (g ∘ φ) a where
  toTendstoGauge := h.toTendstoGauge.comp hφ
  isSmooth_pair n := h.isSmooth_pair (φ n)
  time_eq_zero n := h.time_eq_zero (φ n)
  equation_eq_zero n := h.equation_eq_zero (φ n)
  integral_le n := h.integral_le (φ n)

/-- **Gauge transformations** which converge and are constant in time far out. -/
theorem IsHalfLimit.gaugeTransform [I'.Boundaryless] (h : W'.IsHalfLimit r t₁ B v g a)
    (ht₁ : 0 < t₁) {q : ℕ → L → ℂ} {q₀ : L → ℂ}
    (hq : ∀ n, ContMDiff I' 𝓘(ℝ, ℂ) ∞ (q n) ∧ ∀ x, ‖q n x‖ = 1)
    (hq₀ : ContMDiff I' 𝓘(ℝ, ℂ) ∞ q₀ ∧ ∀ x, ‖q₀ x‖ = 1)
    (hlim : (MetricBundle.trivial T' ℂ).ConvergesSmoothly univ q q₀) {t₀ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (h02 : t₀ < t₂) (hqt : ∀ n k t y, t₀ ≤ t → q n (W'.map k (Sum.elim ε ε₁ k * t, y)) =
      q n (W'.map k (Sum.elim ε ε₁ k * t₀, y))) :
    W'.IsHalfLimit r t₂ B v (fun n x => q n x * g n x) (gauge T' q₀ a) := by
  have hne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)
  have hmul (n : ℕ) : gauge T' (fun x => q n x * g n x) (v n) =
      gauge T' (q n) (gauge T' (g n) (v n)) := funext fun x =>
    gauge_mul ((hq n).1.mdifferentiableAt (by simp)) ((h.contMDiff n).mdifferentiableAt (by simp))
      (hne ((hq n).2 x)) (hne (h.norm_eq_one n x)) _
  have hs (n : ℕ) := isSmooth_gauge (h.isSmooth_pair n) (h.contMDiff n) (h.norm_eq_one n)
  have hpos (k : K ⊕ κ) {t : ℝ} (ht : 0 < t) : (W'.toEnd k).sign * t ∈ (W'.toEnd k).times := by
    rwa [(W'.toEnd k).mem_times, ← mul_assoc, (W'.toEnd k).sign_mul_self, one_mul]
  refine ⟨⟨fun n => (contDiff_fst.mul contDiff_snd).comp_contMDiff
    ((hq n).1.prodMk_space (h.contMDiff n)), fun n x => ?_, isSmooth_gauge h.isSmooth hq₀.1 hq₀.2,
      ?_⟩, h.isSmooth_pair, fun n k t ht => funext fun y => ?_,
        fun n k t y ht => h.equation_eq_zero n k t y (h12.trans ht), fun n k c hc hck => ?_⟩
  · rw [norm_mul, (hq n).2, h.norm_eq_one, one_mul]
  · simp only [hmul]
    exact (MetricBundle.convergesSmoothly_iff isOpen_univ
      (fun n x _ => (isSmooth_gauge (hs n) (hq n).1 (hq n).2).isSmoothAt x)
      fun x _ => (isSmooth_gauge h.isSmooth hq₀.1 hq₀.2).isSmoothAt x).2 fun x _ =>
        tendstoSmoothlyAt_gauge ((MetricBundle.convergesSmoothly_iff isOpen_univ
          (fun n x _ => (MetricBundle.isSmooth_trivial.2 (hq n).1).isSmoothAt x)
          fun x _ => (MetricBundle.isSmooth_trivial.2 hq₀.1).isSmoothAt x).1 hlim x trivial)
            (hne (hq₀.2 x)) ((MetricBundle.convergesSmoothly_iff isOpen_univ
              (fun n x _ => (hs n).isSmoothAt x) fun x _ => h.isSmooth.isSmoothAt x).1
                h.convergesSmoothly x trivial)
  · have h1 : deriv (fun s => q n ((W'.toEnd k).map (s, y))) ((W'.toEnd k).sign * t) = 0 := by
      have h2 : (fun s => q n ((W'.toEnd k).map (s, y))) =ᶠ[𝓝 ((W'.toEnd k).sign * t)]
          fun _ => q n (W'.map k (Sum.elim ε ε₁ k * t₀, y)) := by
        have h3 : Continuous fun s => (W'.toEnd k).sign * s := by fun_prop
        have h4 : t₀ < (W'.toEnd k).sign * ((W'.toEnd k).sign * t) := by
          rw [← mul_assoc, (W'.toEnd k).sign_mul_self, one_mul]
          exact h02.trans_le ht
        filter_upwards [(isOpen_lt continuous_const h3).mem_nhds h4] with s (hs : t₀ < _)
        have h4 := hqt n k ((W'.toEnd k).sign * s) y hs.le
        have h5 : Sum.elim ε ε₁ k * ((W'.toEnd k).sign * s) = s := by
          rw [← mul_assoc]
          exact (congrArg (· * s) (W'.toEnd k).sign_mul_self).trans (one_mul s)
        rwa [h5] at h4
      rw [h2.deriv_eq, deriv_const]
    rw [hmul, (W'.toEnd k).toNeck.time_gauge (hq n).1 (hpos k (ht₁.trans_le (h12.trans ht))),
      h.time_eq_zero n k t (h12.trans ht), h1]
    simp
  · refine le_trans ?_ (h.integral_le n k c (h12.trans hc) hck)
    have h1 := isSmoothMap_gradient (SeibergWitten.contMDiff_direction
      (W'.toEnd k).datum.isLocalFrameOn (W'.toEnd k).datum.field (W'.toEnd k).datum.contMDiff_field
        (W'.toEnd k).datum.field_ne_zero) (W'.toEnd k).datum.isTame.smooth
    refine intervalIntegral.integral_mono_interval h12 hc le_rfl
      (.of_forall fun t => fieldInner_self_nonneg _ _)
      (((W'.toEnd k).toNeck.continuousOn_fieldInner_slice (h.isSmooth_pair n) h1 h1).comp
        (continuous_const_mul (W'.toEnd k).sign).continuousOn fun t ht =>
          hpos k ?_).intervalIntegrable
    rw [uIcc_of_le (h12.trans hc)] at ht
    exact ht₁.trans_le ht.1

section Time

variable {s : L → ℝ} (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s)
include hs

/-- The time in the neck. -/
theorem time_map_neck (k : K) {t : ℝ} (ht : 3 ≤ t) (y : (N k).Slice) :
    s (W'.map (.inl k) (ε k * t, y)) = t - 3 := by
  have h1 : ε k * (ε k * t) = t := by
    rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
  refine (hs.apply_map k _ ((W'.mem_source_map (.inl k) _).2 ?_)).trans ?_
  · exact (show 0 < t from zero_lt_three.trans_le ht).trans_eq h1.symm
  · rw [show (W'.toEnd (.inl k)).toMetricEnd.sign * (ε k * t) = t from h1,
      PropertyP.lateTime_of_ge (le_sub_iff_add_le.2 (le_trans (by norm_num) ht))]
    ring

/-- The time on the outer ends. -/
theorem time_map_outer (k : κ) {x : L} (hx : x ∈ (W'.map (.inr k)).target) : s x = -1 :=
  hs.eq_neg_one x fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (W'.isEndSystem.disjoint (Sum.inl_ne_inr (a := i) (b := k))) hi hx

end Time

variable [I'.Boundaryless] [T2Space L] [SigmaCompactSpace L] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace L] [BorelSpace L] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Monopoles on a half converge**, for a subsequence and after gauge transformations, if their
energy is bounded. -/
theorem exists_isHalfLimit {P' : S'.Family Λ}
    (hP' : ∀ m m', (P'.neckTerm m).toNeck.IsPerturbation (P'.neckTerm m').toNeck ∨
      Disjoint (P'.neckTerm m).support (P'.neckTerm m').support) {s : L → ℝ}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (hr : Tendsto r atTop atTop)
    {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) (hv : ∀ n, S'.pairs.IsSmooth (v n))
    (heq : ∀ n x, s x < 29 / 16 * r n →
      S'.theory.equation (P'.metric (l n)) (v n) x + P'.term (l n) (v n) x = 0)
    (hE : ∃ᶠ t₀ in atTop, ∃ B, ∀ᶠ n in atTop, W'.HasEnergyAtMost t₀ (r n + 3) B (v n)) {R : ℝ}
    (hR : ∀ k l v s y, S'.pairs.IsSmooth v → R < s →
      let x := (W'.toEnd k).map ((W'.toEnd k).sign * s, y)
      S'.theory.equation (P'.metric l) v x + P'.term l v x =
        S'.equation v x + (W'.toEnd k).term 1 v x)
    (hRt : R < t₁) (ht₁ : 3 ≤ t₁) (hr₁ : ∀ n, 4 * t₁ + 3 ≤ r n)
    (hB : ∀ n, W'.HasEnergyAtMost t₁ (r n + 3) B (v n)) :
    ∃ φ g a, StrictMono φ ∧ W'.IsHalfLimit (r ∘ φ) t₁ B (v ∘ φ) g a := by
  have hloc (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : L) : S'.HasLocalLimit (v ∘ φ) x := by
    refine P'.hasLocalLimit hP' (hl.comp hφ.tendsto_atTop) (fun n => hv _) (fun Q hQ => ?_)
      (fun Q hQ => ?_) x
    · obtain ⟨c, hc⟩ := hQ.exists_bound_of_continuousOn hs.contMDiff.continuous.continuousOn
      refine hφ.tendsto_atTop.eventually (p := fun n => ∀ y ∈ Q,
        S'.theory.equation (P'.metric (l n)) (v n) y + P'.term (l n) (v n) y = 0) ?_
      filter_upwards [hr.eventually_gt_atTop |c|] with n hn y hy
      exact heq n y (by linarith [(le_abs_self _).trans (hc y hy), le_abs_self c, abs_nonneg c])
    · obtain ⟨c, hc⟩ := hQ.exists_bound_of_continuousOn
        W'.isEndSystem.contMDiff.continuous.continuousOn
      obtain ⟨t₀, ⟨A, hA⟩, ht₀⟩ := (hE.and_eventually (eventually_ge_atTop c)).exists
      refine ⟨A, hφ.tendsto_atTop.eventually (p := fun n => ∫ y in Q,
        (S'.energyDensity (fun y => (v n y).fst) y + ‖(v n y).snd‖ ^ 4) ∂T'.volume ≤ A)
          (hA.mono fun n hn => le_trans ?_ hn.integral_le)⟩
      obtain ⟨c1, c2⟩ := MetricBundle.isSmooth_prod.1 (hv n)
      refine setIntegral_mono_set (((continuous_energyDensity c1).add
        (c2.continuous_norm.pow 4)).continuousOn.integrableOn_compact
          (W'.isEndSystem.isCompact_le t₀)) (ae_of_all _ fun x => ?_)
        (LE.le.eventuallyLE fun x hx => ((le_abs_self _).trans (hc x hx)).trans ht₀)
      exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  obtain ⟨φ, g, a, hφ, hg, ht⟩ := exists_tendstoGauge (Φ := W'.toEnd) W'.isEndSystem hv hloc
  refine ⟨φ, g, a, hφ, hg, fun n => hv _, fun n k t h => ht n k t
      ((le_trans (by norm_num) ht₁).trans h),
    fun n k t y h hk => ?_, fun n k c h hk => ?_⟩
  · refine (hR k _ _ t y (hv _) (hRt.trans_le h)).symm.trans (heq (φ n) _ ?_)
    rcases k with k | k
    · refine (time_map_neck hs k (ht₁.trans h) y).trans_lt ?_
      linarith [hr₁ (φ n), show t ≤ r (φ n) + 4 from hk rfl]
    · refine (time_map_outer hs k ((W'.map (.inr k)).map_source
        ((W'.mem_source_map _ _).2 ?_))).trans_lt (by linarith [hr₁ (φ n)])
      exact (show 0 < t from (zero_lt_three.trans_le ht₁).trans_le h).trans_eq
          ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * t) (W'.sign_mul_self (.inr k))).trans (one_mul t))).symm
  · rcases k with k | k
    · rw [hk rfl]
      exact (hB (φ n)).integral_neck_le k
    · exact (hB (φ n)).integral_end_le k c h

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
