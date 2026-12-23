/-
Fields which decay at the ends of a four-manifold up to given times.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.CommonLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence

/-!
# Decay up to given times

Fields on a four-manifold with cylindrical ends tend to a field with limits.  Up to given times
their slices tend to the same limits exponentially in the Sobolev norms of paths, with the same
bounds for all of them.  Then their differences from the limit decay exponentially up to these
times, with two derivatives.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_orderSize_sub_le_exp`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}

/-- The derivatives of the opposite of a difference. -/
private theorem orderSize_sub_comm_le {f g : M → PairSpace} (hf : S.pairs.IsSmooth f)
    (hg : S.pairs.IsSmooth g) (m : ℕ) (x : M) :
    S.pairs.orderSize m (fun y => f y - g y) x ≤ S.pairs.orderSize m (fun y => g y - f y) x := by
  have h : IsParallel S.pairs S.pairs (-LinearMap.id) :=
    ⟨fun _ v => map_neg (S.pairs.turn _ _) v, fun _ i v => map_neg (S.pairs.form _ i _) v⟩
  simpa using h.orderSize_le (fun v => (norm_neg v).le) m (hg.sub hf) x

/-- Fields which decay at an end, at one time. -/
private theorem End.exists_orderSize_sub_le (e : S.End) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) {x : MonopoleFloer.Field e.datum.Slice} {R₀ : ℝ}
    (hvR : ∀ t, R₀ < e.sign * t → e.time v t = 0 ∧ e.slice v t = x) {δ δ' : ℝ} (hδ : δ' ≤ δ)
    (C : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, S.pairs.IsSmooth w → ∀ t > max R₀ 1,
      (∀ q ∈ Icc t (t + 1), e.time w (e.sign * q) = 0) →
      pathNormNat e.datum.frame 6 (fun q => e.slice w (e.sign * (t + q)) - x) ≤
        C * Real.exp (-δ * t) → ∀ y,
          S.pairs.orderSize 2 (fun y => w y - v y) (e.map (e.sign * (t + 1 / 2), y)) ≤
            ENNReal.ofReal (B * Real.exp (-δ' * (t + 1 / 2))) := by
  obtain ⟨A, hA⟩ := e.exists_orderSize_le 2
  refine ⟨A * (|C| * Real.exp (δ / 2)), by positivity, fun w hw t ht h0 h1 y => ?_⟩
  obtain ⟨htR, ht1⟩ := max_lt_iff.1 ht
  have hs (q : ℝ) : e.sign * (e.sign * q) = q := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h2 (q : ℝ) (hq : R₀ < q) : e.time (w - v) (e.sign * q) = e.time w (e.sign * q) ∧
      e.slice (w - v) (e.sign * q) = e.slice w (e.sign * q) - x := by
    obtain ⟨h3, h4⟩ := e.time_slice_add (w - v) v (e.sign * q)
    obtain ⟨h5, h6⟩ := hvR (e.sign * q) (by rwa [hs])
    rw [sub_add_cancel, h5, add_zero] at h3
    rw [sub_add_cancel, h6] at h4
    exact ⟨h3.symm, eq_sub_of_add_eq h4.symm⟩
  have h3 := hA (w - v) (hw.sub hv) t ht1 (fun q hq => (h2 q (by linarith [hq.1])).1.trans
    (h0 q hq)) y
  refine h3.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul A.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  refine (pathNormNat_congr 6 fun q hq => ?_).trans_le (h1.trans ?_)
  · filter_upwards [lt_mem_nhds (show R₀ - t < q by linarith [hq.1])] with q hq
    exact (h2 (t + q) (by linarith)).2
  · refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg C)
    nlinarith

/-- **Fields which decay up to given times** do so with two derivatives. -/
theorem exists_orderSize_sub_le_exp (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    {w : ℕ → M → PairSpace} {a : M → PairSpace} (hw : ∀ n, S.pairs.IsSmooth (w n))
    (ha : S.pairs.IsSmooth a) (hwa : S.pairs.ConvergesSmoothly univ w a)
    {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (hx : ∀ k, IsSmoothField (x k))
    (hax : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic a (x k) r δ) {J : κ → ℕ → Set ℝ}
    (hd : ∀ k, ∃ δ > 0, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ t ∈ J k n, R ≤ t →
      (∀ q ∈ Icc t (t + 1), (Φ k).time (w n) ((Φ k).sign * q) = 0) ∧
        pathNormNat (Φ k).datum.frame 6 (fun q => (Φ k).slice (w n) ((Φ k).sign * (t + q)) - x k) ≤
          C * Real.exp (-δ * t)) :
    ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y, (∀ k p, 0 < (Φ k).sign * p.1 → (Φ k).map p = y →
      (Φ k).sign * p.1 - 1 / 2 ∈ J k n) → S.pairs.orderSize 2 (fun y => w n y - a y) y ≤
        ENNReal.ofReal (C * Real.exp (-δ * τ y)) := by
  obtain ⟨v, R₀, hv, hvR⟩ := exists_isSmooth_eq h hx
  choose δ hδ C R hC using hd
  obtain ⟨δ', hδ', h1⟩ := exists_orderSize_le_exp h (w := a - v) (ha.sub hv) fun k => by
    obtain ⟨r, δ, hδ, hr⟩ := hax k
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v) (by rwa [add_sub_cancel]) (hvR k)⟩
  obtain ⟨C', hC'⟩ := h1 2
  obtain ⟨δ₀, ⟨hδ₀', hδ₀''⟩, hδ₀⟩ : ∃ δ₀, ((∀ k, δ₀ ≤ δ k) ∧ δ₀ ≤ δ') ∧ 0 < δ₀ :=
    (((eventually_all.2 fun k => Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (hδ k))).and (Eventually.filter_mono nhdsWithin_le_nhds
        (Iic_mem_nhds hδ'))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  choose B hB0 hB using fun k => (Φ k).exists_orderSize_sub_le hv (hvR k) (hδ₀' k) (C k)
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  obtain ⟨B', hB'⟩ := (finite_range B).bddAbove
  set Q := max R' (max R₀ 1) + 1
  refine ⟨δ₀, hδ₀, max (Real.exp (δ₀ * Q)) (B' + C'), ?_⟩
  filter_upwards [eventually_all.2 hC, hwa 2 _ (subset_univ _) (h.isCompact_le Q) 1 one_pos]
    with n hn hn1 y hy
  rcases le_or_gt (τ y) Q with hyQ | hyQ
  · refine (hn1 y hyQ).trans (ENNReal.one_le_ofReal.2 ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith
  · have hQ0 : 1 ≤ Q - 1 := by
      rw [add_sub_cancel_right]
      exact (le_max_right R₀ 1).trans (le_max_right _ _)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) (by linarith)
    have hp0 : 0 < (Φ k).sign * p.1 := ((Φ k).toMetricEnd.mem_source_map p).1 hp
    have hτ : τ ((Φ k).map p) = (Φ k).sign * p.1 := h.apply_map k p hp
    change Q < τ ((Φ k).map p) at hyQ
    change _ ≤ ENNReal.ofReal (_ * Real.exp (-δ₀ * τ ((Φ k).map p)))
    obtain ⟨t, ht⟩ : ∃ t, (Φ k).sign * p.1 = t + 1 / 2 := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [hτ, ht] at hyQ ⊢
    have htQ : max R' (max R₀ 1) < t := by linarith
    have h2 := hy k p hp0 rfl
    rw [ht, add_sub_cancel_right] at h2
    obtain ⟨h3, h4⟩ := hn k t h2 ((hR' ⟨k, rfl⟩).trans ((le_max_left _ _).trans htQ.le))
    have h5 := hB k (w n) (hw n) t ((le_max_right _ _).trans_lt htQ) h3 h4 p.2
    have h6 : (Φ k).sign * (t + 1 / 2) = p.1 := by
      rw [← ht, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
    rw [h6] at h5
    have h7 := (orderSize_sub_comm_le hv ha 2 ((Φ k).map p)).trans (hC' _)
    have h8 := MetricBundle.orderSize_add_le 2 ((hw n).sub hv) (hv.sub ha) ((Φ k).map p)
    simp only [sub_add_sub_cancel] at h8
    rw [hτ, ht] at h7
    refine h8.trans ((add_le_add h5 h7).trans ?_)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C'.coe_nonneg,
      ← ENNReal.ofReal_add (by have := hB0 k; positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (hB' ⟨k, rfl⟩) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C'.coe_nonneg)
    nlinarith

variable [I.Boundaryless]

/-- **Phases on the ends.**  Gauge transformations near one, which do not depend on the time far
out, move fields to fields which decay up to given times. -/
theorem exists_gauge_orderSize_sub_le (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    {w : ℕ → M → PairSpace} {a : M → PairSpace} (hw : ∀ n, S.pairs.IsSmooth (w n))
    (ha : S.pairs.IsSmooth a) (hwa : S.pairs.ConvergesSmoothly univ w a)
    {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (hx : ∀ k, IsSmoothField (x k))
    (hax : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic a (x k) r δ)
    {f : ℕ → ∀ k, (Φ k).datum.Slice → ℝ} (hf : ∀ n k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n k))
    (hf0 : ∀ k y, SmoothConvergence.TendstoNearM (𝓡 3) atTop (fun n => f n k) (fun _ => 0) y)
    {J : κ → ℕ → Set ℝ}
    (hd : ∀ k, ∃ δ > 0, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ t ∈ J k n, R ≤ t →
      (∀ q ∈ Icc t (t + 1), (Φ k).time (w n) ((Φ k).sign * q) = 0) ∧
        pathNormNat (Φ k).datum.frame 6 (fun q => gaugeField (Φ k).datum.isLocalFrameOn
          (Φ k).datum.field (fun y => Complex.exp (f n k y * Complex.I))
            ((Φ k).slice (w n) ((Φ k).sign * (t + q))) - x k) ≤ C * Real.exp (-δ * t)) :
    ∃ ξ : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (ξ n)) ∧
      (∀ n k t y, 1 ≤ (Φ k).sign * t → ξ n ((Φ k).map (t, y)) = f n k y) ∧
      S.pairs.ConvergesSmoothly univ
        (fun n => gauge T (fun y => Complex.exp (ξ n y * Complex.I)) (w n)) a ∧
      ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ y, (∀ k p, 0 < (Φ k).sign * p.1 → (Φ k).map p = y →
        (Φ k).sign * p.1 - 1 / 2 ∈ J k n) → S.pairs.orderSize 2
          (fun y => gauge T (fun y => Complex.exp (ξ n y * Complex.I)) (w n) y - a y) y ≤
            ENNReal.ofReal (C * Real.exp (-δ * τ y)) := by
  obtain ⟨ξ, hξ, hξ0, hξf⟩ := h.exists_tendstoNearM (f := f) hf hf0
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  set g : ℕ → M → ℂ := fun n p => Complex.exp (ξ n p * Complex.I)
  have hg (n : ℕ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (g n) := hexp.comp_contMDiff (hξ n)
  have hgf (n : ℕ) (k : κ) (t : ℝ) (y : (Φ k).datum.Slice) (ht : 1 ≤ (Φ k).sign * t) :
      g n ((Φ k).map (t, y)) = Complex.exp (f n k y * Complex.I) :=
    congrArg (fun r : ℝ => Complex.exp (r * Complex.I)) (hξf n k t y ht)
  have hs (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (w n)) := MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_gauge (hg n x) (Complex.exp_ne_zero _) ((hw n).isSmoothAt x)
  have hlim : S.pairs.ConvergesSmoothly univ (fun n => gauge T (g n) (w n)) a := by
    refine (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hs n).isSmoothAt x)
      fun x _ => ha.isSmoothAt x).2 fun x _ => ?_
    have h1 := tendstoSmoothlyAt_gauge ((hξ0 x).comp isOpen_univ hexp.contDiffOn trivial)
      (Complex.exp_ne_zero _) ((MetricBundle.convergesSmoothly_iff isOpen_univ
        (fun n x _ => (hw n).isSmoothAt x) fun x _ => ha.isSmoothAt x).1 hwa x trivial)
    have h2 : gauge T ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ fun _ => 0) a = a := by
      refine (congrArg (gauge T · a) (funext fun _ => ?_)).trans (gauge_one a)
      simp
    rwa [h2] at h1
  refine ⟨ξ, hξ, hξf, hlim, exists_orderSize_sub_le_exp h hs ha hlim hx hax fun k => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd k
  refine ⟨δ, hδ, C, max R 2, hC.mono fun n hn t ht htR => ?_⟩
  obtain ⟨htR, ht2⟩ := max_le_iff.1 htR
  obtain ⟨h1, h2⟩ := hn t ht htR
  have hσ (q : ℝ) : (Φ k).sign * ((Φ k).sign * q) = q := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  refine ⟨fun q hq => funext fun y => ?_, (pathNormNat_congr 6 fun q hq => ?_).trans_le h2⟩
  · have h3 : (fun s => g n ((Φ k).map (s, y))) =ᶠ[𝓝 ((Φ k).sign * q)]
        fun _ => Complex.exp (f n k y * Complex.I) := by
      have h4 : Continuous fun s => (Φ k).sign * s := by fun_prop
      filter_upwards [(isOpen_lt continuous_const h4).mem_nhds (show 1 < (Φ k).sign *
        ((Φ k).sign * q) by rw [hσ]; linarith [hq.1])] with s (hs : 1 < _) using hgf n k s y hs.le
    rw [(Φ k).toNeck.time_gauge (hg n) (((Φ k).mem_times _).2 (by rw [hσ]; linarith [hq.1])),
      h3.deriv_eq, h1 q hq, deriv_const]
    simp
  · filter_upwards [lt_mem_nhds (show 1 - t < q by linarith [hq.1])] with q hq
    have h3 : 1 ≤ (Φ k).sign * ((Φ k).sign * (t + q)) := by
      rw [hσ]
      linarith
    rw [(Φ k).slice_gauge (hg n) (((Φ k).mem_times _).2 (one_pos.trans_le h3))]
    simp only [hgf n k _ _ h3]

end FurtherProofs.MonopoleKnot.SpincBundle
