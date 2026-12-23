/-
Monopoles on longer and longer necks which lose nothing are near glued pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.OneEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.CutDifference
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.DecayUntil
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NearGlued
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckPhases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Within

/-!
# Patching

Monopoles on four-manifolds with longer and longer necks converge on both halves.  If they lose no
trajectory, in the necks and at the ends, then after gauge transformations they are near the pairs
glued from the limits, with two derivatives in square mean.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretchedLimit.eventually_exists_isWithin`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Half

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [SigmaCompactSpace L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'} {s : L → ℝ} {K κ : Type*}
  [Finite K] [Finite κ] {N : K → SliceDatum} {N₁ : κ → SliceDatum} {ε : K → ℝ} {ε₁ : κ → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {r : ℕ → ℝ} {t₀ : ℝ} {w : ℕ → L → PairSpace}
  {a : L → PairSpace}

/-- **One half.**  If the slices in the necks decay after gauge transformations `f n k`, and nothing
is lost at the outer ends, then gauge transformations near one move the pairs near the limit, up to
the middle of the necks. -/
private theorem exists_phase_half
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (hr : Tendsto r atTop atTop)
    (hN₁ : ∀ k, (N₁ k).IsRegular) (hw : ∀ n, S'.pairs.IsSmooth (w n)) (ha : S'.pairs.IsSmooth a)
    (hwa : S'.pairs.ConvergesSmoothly univ w a) {c : ∀ k, (Sum.elim N N₁ k).CriticalClass}
    (hac : a ∈ withLimits W'.toEnd c) {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hx : ∀ k, IsSmoothField (x k))
    (hax : ∀ k, ∃ r, ∃ δ > 0, (W'.toEnd (.inl k)).IsAsymptotic a (x k) r δ)
    {f : ℕ → ∀ k, (N k).Slice → ℝ} (hf : ∀ n k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n k))
    (hf0 : ∀ k y, TendstoNearM (𝓡 3) atTop (fun n => f n k) (fun _ => 0) y)
    (hd : ∀ k, ∃ δ > 0, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc R (7 / 4 * r n),
      (∀ q ∈ Icc t (t + 1), (W'.toEnd (.inl k)).time (w n) (ε k * q) = 0) ∧
        pathNormNat (N k).frame 6 (fun q => gaugeField (N k).isLocalFrameOn (N k).field
          (fun y => Complex.exp (f n k y * Complex.I))
            ((W'.toEnd (.inl k)).slice (w n) (ε k * (t + q))) - x k) ≤ C * Real.exp (-δ * t))
    (hb : ∀ k, ∃ z τ y x, (W'.toEnd (.inr k)).IsBrokenLimit t₀ (fun _ => ⊤) w z (m := 0) τ y x) :
    ∃ ξ : ℕ → L → ℝ, (∀ n, ContMDiff I' 𝓘(ℝ) ∞ (ξ n)) ∧
      (∀ n k t y, 1 ≤ ε k * t → ξ n (W'.map (.inl k) (t, y)) = f n k y) ∧
      ∀ η > 0, ∀ᶠ n in atTop, ∃ J : S'.pairs.secondJets, S'.pairs.IsSecondJet J.1
        (fun y => neckLeft (s y / r n - 1) •
          (gauge T' (fun y => Complex.exp (ξ n y * Complex.I)) (w n) y - a y)) ∧ ‖J‖ ≤ η := by
  choose z τ y x₁ hz using hb
  have hwp (p : L) : Tendsto (fun n => w n p) atTop (𝓝 (a p)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hw n).isSmoothAt x)
      fun x _ => ha.isSmoothAt x).1 hwa p trivial).tendsto_apply
  choose f₁ hf₁ hf₁0 _ δ₁ hδ₁ hd₁ using fun k => (hz k).exists_phase (hN₁ k) (by
    obtain ⟨δ, hδ, h1⟩ := (hz k).exists_isAsymptotic hwp (hN₁ k)
    exact (h1.isRepresentedBy hδ ((hz k).isSmoothField 1) ha hac).isMonopole.spinor_ne_zero)
  let x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice
    | .inl k => x k
    | .inr k => x₁ k 1
  let f' (n : ℕ) : ∀ k, (W'.toEnd k).datum.Slice → ℝ
    | .inl k => f n k
    | .inr k => f₁ k n
  obtain ⟨ξ, hξ, hξf, hlim, δ, hδ, C, hC⟩ := SpincBundle.exists_gauge_orderSize_sub_le
    (Φ := W'.toEnd) W'.isEndSystem hw ha hwa (x := x')
    (by
      rintro (k | k)
      exacts [hx k, (hz k).isSmoothField 1])
    (by
      rintro (k | k)
      exacts [hax k, ⟨t₀, (hz k).exists_isAsymptotic hwp (hN₁ k)⟩])
    (f := f')
    (by
      rintro n (k | k)
      exacts [hf n k, hf₁ k n])
    (by
      rintro (k | k)
      exacts [hf0 k, hf₁0 k])
    (J := fun k n => {t | k.isLeft → t ≤ 7 / 4 * r n})
    (by
      rintro (k | k)
      · obtain ⟨δ, hδ, C, R, hC⟩ := hd k
        exact ⟨δ, hδ, C, R, hC.mono fun n hn t ht htR => hn t ⟨htR, ht rfl⟩⟩
      · obtain ⟨C, R, hC⟩ := hd₁ k 6
        refine ⟨δ₁ k, hδ₁ k, C * Real.exp (δ₁ k * t₀), max (t₀ + 1) (t₀ + R), hC.mono
          fun n hn t _ ht => ⟨fun q hq => (hz k).time_eq_zero n q (by
            linarith [hq.1, (le_max_left _ _).trans ht]) le_top, ?_⟩⟩
        have h1 := hn t (by
          rw [Fin.last_zero, (hz k).first]
          exact (le_max_right _ _).trans ht)
        rw [Fin.last_zero, (hz k).first] at h1
        refine (pathNormNat_congr 6 fun q hq => ?_).trans_le (h1.trans_eq ?_)
        · filter_upwards [lt_mem_nhds (show t₀ - t < q by
            linarith [hq.1, (le_max_left _ _).trans ht])] with q hq
          have h2 := (hz k).slice_eq n (t + q) (by linarith) le_top
          change gaugeField _ _ _ ((W'.toEnd (.inr k)).slice (w n) (_ * (t + q))) - _ = _
          rw [h2]
          rfl
        · rw [mul_assoc, ← Real.exp_add]
          ring_nf)
  obtain ⟨c, hc⟩ := IsEndTime.exists_hasHessianBound (i := Sum.inl) W'.isEndSystem hs
  refine ⟨ξ, hξ, fun n k => hξf n (.inl k), fun η hη =>
    W'.isEndSystem.eventually_exists_isSecondJet_cut (C := C) hs.toIsNeckTime hc contDiff_neckLeft
      (fun _ => Real.abs_cos_le_one _) abs_deriv_neckLeft_le abs_deriv_deriv_neckLeft_le
      (fun t ht => neckLeft_eq_zero ht) hr (fun n => SpincBundle.isSmooth_gauge (hw n) ?_ fun _ =>
        Complex.norm_exp_ofReal_mul_I _) ha hlim hδ ?_ hη⟩
  · exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp (n := ∞)).comp_contMDiff (hξ n)
  · filter_upwards [hC, hr.eventually_ge_atTop 10] with n hn hrn y hy
    refine hn y ?_
    rintro (k | k) p hp rfl hk
    · have hk : 0 < ε k * p.1 := hp
      change ε k * p.1 - 1 / 2 ≤ 7 / 4 * r n
      rcases le_total (ε k * p.1) 3 with h3 | h3
      · linarith
      · have h4 := SpincBundle.Ends.time_map_neck hs k h3 p.2
        rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul] at h4
        change s (W'.map (.inl k) p) = _ at h4
        change s (W'.map (.inl k) p) ≤ _ at hy
        linarith
    · exact absurd hk (by simp)

end Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [SigmaCompactSpace L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  [SigmaCompactSpace R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ}
  {K κ κ' : Type*} [Finite K] [Finite κ] [Finite κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {M : ℕ → Type*}
  [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
  [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)] [∀ n, T2Space (M n)]
  [∀ n, SigmaCompactSpace (M n)] {T : ∀ n, MetricFrame I (M n) 4}
  {S : ∀ n, SpincBundle (T n)} {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {t₀ : ℝ} {u : ∀ n, M n → PairSpace} {a : L → PairSpace} {b : R → PairSpace}

/-- **Monopoles which lose nothing are near glued pairs.** -/
theorem IsStretchedLimit.eventually_exists_isWithin
    (h : IsStretchedLimit X W' W'' t₀ u a b (fun _ => 0) (fun _ => 0) fun _ => 0)
    (hX : ∀ n, IsNeckOf (X n) (S n) W' W'') (hr : Tendsto r atTop atTop)
    (hN : ∀ k, (N k).IsRegular) (hN₁ : ∀ k, (N₁ k).IsRegular) (hN₂ : ∀ k, (N₂ k).IsRegular)
    (hu : ∀ n, (S n).pairs.IsSmooth (u n)) (ha : ∃ c, a ∈ withLimits W'.toEnd c)
    (hb : ∃ c, b ∈ withLimits W''.toEnd c) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ v, IsGaugeEquivalent (T n) (u n) v ∧
      (S n).IsWithin e v ((X n).glue a b) := by
  obtain ⟨c, hac⟩ := ha
  obtain ⟨c', hbc⟩ := hb
  choose z τ w x hz using h.neck
  choose v hv hvu using fun n => (X n).exists_isSmooth_left
    (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_left) (hu n)
    (b := 15 / 8 * r n) (by linarith [(X n).pos])
  choose v' hv' hvu' using fun n => (X n).swap.exists_isSmooth_left
    (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_right) (hu n)
    (b := 15 / 8 * r n) (by linarith [(X n).pos])
  have hva : S'.pairs.ConvergesSmoothly univ v a :=
    SpincBundle.convergesSmoothly_congr (X 0).isNeckTime_left.contMDiff.continuous hr h.left
      fun n y hy => hvu n y (by linarith [(X n).pos])
  have hvb : S''.pairs.ConvergesSmoothly univ v' b :=
    SpincBundle.convergesSmoothly_congr (X 0).isNeckTime_right.contMDiff.continuous hr h.right
      fun n y hy => hvu' n y (by linarith [(X n).pos])
  have hpa (p : L) : Tendsto (fun n => u n ((X n).left p)) atTop (𝓝 (a p)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hv n).isSmoothAt x)
      fun x _ => h.isSmooth_left.isSmoothAt x).1 hva p trivial).tendsto_apply.congr' (by
        filter_upwards [hr.eventually_gt_atTop |s p|] with n hn
        exact hvu n p (by linarith [le_abs_self (s p), abs_nonneg (s p)]))
  have hpb (p : R) : Tendsto (fun n => u n ((X n).right p)) atTop (𝓝 (b p)) :=
    ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hv' n).isSmoothAt x)
      fun x _ => h.isSmooth_right.isSmoothAt x).1 hvb p trivial).tendsto_apply.congr' (by
        filter_upwards [hr.eventually_gt_atTop |s' p|] with n hn
        exact hvu' n p (by linarith [le_abs_self (s' p), abs_nonneg (s' p)]))
  choose f hf hf0 δ hδ hd using fun k => (hz k).exists_phase hr (hN k) (by
    obtain ⟨δ, hδ, h1⟩ := (hz k).exists_isAsymptotic (hN k) hr hpa
    exact (h1.isRepresentedBy hδ ((hz k).isSmoothField 1) h.isSmooth_left
      hac).isMonopole.spinor_ne_zero)
  -- the halves
  obtain ⟨ξ, hξ, hξf, hξJ⟩ := exists_phase_half (hX 0).isEndTime_left hr hN₁ hv h.isSmooth_left hva
    hac (fun k => (hz k).isSmoothField 1)
    (fun k => ⟨t₀, (hz k).exists_isAsymptotic (hN k) hr hpa⟩) (fun n k => hf k n) hf0
    (fun k => by
      obtain ⟨C, Q, hC⟩ := hd k 6
      exact (hz k).exists_decay hX hr hvu (hδ k) (hC.mono fun n hn t ht => (hn t ht).1))
    (t₀ := t₀) fun k => by
      obtain ⟨z, τ, w, x, h1⟩ := h.end_left k
      exact ⟨_, _, w, x, h1.comp tendsto_const_nhds strictMono_id h.pos fun n y hy => hvu n y (by
        rw [SpincBundle.Ends.time_map_outer (hX 0).isEndTime_left k hy]
        linarith [(X n).pos])⟩
  obtain ⟨ξ', hξ', hξf', hξJ'⟩ := exists_phase_half (hX 0).isEndTime_right hr hN₂ hv'
    h.isSmooth_right hvb hbc (fun k => (hz k).isSmoothField 1)
    (fun k => ⟨t₀, ((hz k).swap ((hX 0).sign_eq k)).exists_isAsymptotic (hN k) hr hpb⟩)
    (fun n k => hf k n) hf0 (fun k => by
      obtain ⟨C, Q, hC⟩ := hd k 6
      exact ((hz k).swap ((hX 0).sign_eq k)).exists_decay (fun n => (hX n).swap) hr hvu' (hδ k)
        (hC.mono fun n hn t ht => (hn t ht).2))
    (t₀ := t₀) fun k => by
      obtain ⟨z, τ, w, x, h1⟩ := h.end_right k
      exact ⟨_, _, w, x, h1.comp tendsto_const_nhds strictMono_id h.pos fun n y hy => hvu' n y (by
        rw [SpincBundle.Ends.time_map_outer (hX 0).isEndTime_right k hy]
        linarith [(X n).pos])⟩
  obtain ⟨q, hc⟩ := IsEndTime.exists_hasHessianBound (i := Sum.inl) W'.isEndSystem
    (hX 0).isEndTime_left
  obtain ⟨q', hc'⟩ := IsEndTime.exists_hasHessianBound (i := Sum.inl) W''.isEndSystem
    (hX 0).isEndTime_right
  have hb : 0 ≤ neckBend := (abs_nonneg _).trans (abs_deriv_deriv_neckLeft_le 0)
  have hc0 : 0 ≤ neckSlope * max q q' :=
    mul_nonneg neckSlope_nonneg (hc.nonneg.trans (le_max_left q q'))
  have hs := neckSlope_nonneg
  set B := 2 * (1 + 2 * neckSlope + (neckBend + neckSlope * max q q'))
  have hB : 0 < B := by positivity
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  filter_upwards [hξJ (e / (2 * B)) (by positivity), hξJ' (e / (2 * B)) (by positivity),
    hr.eventually_ge_atTop 1] with n ⟨J, hJ, hJn⟩ ⟨J', hJ', hJn'⟩ hrn
  -- one gauge transformation
  obtain ⟨G, hG, hG1, hG2⟩ := (X n).exists_gauge (f := fun y => Complex.exp (ξ n y * Complex.I))
    (g := fun y => Complex.exp (ξ' n y * Complex.I))
    ⟨hexp.comp_contMDiff (hξ n), fun _ => Complex.norm_exp_ofReal_mul_I _⟩
    ⟨hexp.comp_contMDiff (hξ' n), fun _ => Complex.norm_exp_ofReal_mul_I _⟩ fun p hp hp' => by
      obtain ⟨k, t, y, rfl, h1, h2⟩ := (hX n).exists_map_eq (x := p) (by linarith) (by linarith)
      rw [h2, hξf n k _ y (by
        rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k)]
        linarith), hξf' n k _ y (by
          rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k)]
          linarith)]
  refine ⟨gauge (T n) G (u n), ⟨G, hG.1, hG.2, rfl⟩, ?_⟩
  obtain ⟨P, hP, hPn⟩ := (X n).exists_isSecondJet_sub_glue ((X n).hasHessianBound_time hc hc')
    (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_right)
    (fun p hp => gauge_apply_left (X n) hG.1 hG1 hp (hvu n p (by linarith)))
    (fun p hp => gauge_apply_left (X n).swap hG.1 hG2 hp (hvu' n p (by linarith))) hJ hJ'
  refine ⟨P, hP, hPn.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_self hs hrn) two_pos.le)) (add_le_add
      (div_le_self hb (one_le_pow₀ hrn)) (div_le_self hc0 hrn))) two_pos.le)
        (add_le_add hJn hJn') (by positivity) hB.le).trans_eq ?_)⟩
  field_simp
  ring

end FurtherProofs.MonopoleKnot
