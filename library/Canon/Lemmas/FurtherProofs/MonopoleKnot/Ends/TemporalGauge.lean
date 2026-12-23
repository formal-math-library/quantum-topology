/-
Temporal gauge on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TimeIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Temporal gauge on ends

Far out on the ends of a four-manifold a gauge transformation removes the component of a one-form in
the direction of the time.  If the pairs of a sequence converge, so do their transforms.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.TendstoGauge.exists_time_eq_zero`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The one-form of the exponential of a function. -/
theorem gaugeForm_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {ξ : M → ℝ} {x : M}
    (hξ : MDifferentiableAt I 𝓘(ℝ) ξ x) (i : Fin 4) :
    gaugeForm T (fun y => Complex.exp (ξ y * Complex.I)) x i = frameDeriv T.frame i ξ x := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (ξ x * Complex.I) * Complex.I) (ξ x) := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := ξ x)).mul_const Complex.I).cexp
  have h2 : frameDeriv T.frame i (fun y => Complex.exp (ξ y * Complex.I)) x =
      frameDeriv T.frame i ξ x • (Complex.exp (ξ x * Complex.I) * Complex.I) := by
    simp only [frameDeriv]
    show mfderiv I 𝓘(ℝ, ℂ) ((fun t : ℝ => Complex.exp (t * Complex.I)) ∘ ξ) x _ = _
    rw [(h1.hasFDerivAt.hasMFDerivAt.comp x hξ.hasMFDerivAt).mfderiv]
    rfl
  show ((Complex.exp (ξ x * Complex.I))⁻¹ * frameDeriv T.frame i
    (fun y => Complex.exp (ξ y * Complex.I)) x).im = _
  rw [h2, mul_smul_comm, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  simp

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} [I.Boundaryless]
  {S : SpincBundle T}

/-- The inner products of convergent forms with a smooth form converge. -/
private theorem tendsto_inner {ι : Type*} {l : Filter ι} {u : ι → M → PairSpace}
    {v : M → PairSpace} {x : M} (h : S.pairs.TendstoSmoothlyAt l u v x)
    {c : M → PiLp 2 fun _ : Fin 4 => ℝ} (hc : (MetricBundle.trivial T ℝ).forms.IsSmooth c) :
    (MetricBundle.trivial T ℝ).TendstoSmoothlyAt l (fun i y => ⟪(u i y).fst, c y⟫)
      (fun y => ⟪(v y).fst, c y⟫) x := by
  have h1 : TendstoNearM I l (fun _ => (MetricBundle.trivial T ℝ).forms.read (T.index x) c)
      ((MetricBundle.trivial T ℝ).forms.read (T.index x) c) x :=
    tendstoNearM_const (T.isOpen_source _) (T.mem_source_index x) (hc _)
  have h2 (u : M → PairSpace) (y : M) : ⟪(u y).fst, c y⟫ = ⟪(S.pairs.read (T.index x) u y).fst,
      (MetricBundle.trivial T ℝ).forms.read (T.index x) c y⟫ :=
    (((MetricBundle.trivial T ℝ).forms.turn (T.index x) y).inner_map_map _ _).symm
  have h3 : ContDiff ℝ ∞ fun p : PairSpace × PiLp 2 fun _ : Fin 4 => ℝ => ⟪p.1.fst, p.2⟫ :=
    ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_fst).inner ℝ
      contDiff_snd
  exact (TendstoNearM.comp₂ h h1 (Φ := fun p q => ⟪p.fst, q⟫) h3).congr univ_mem
    (Eventually.of_forall fun i y _ => h2 (u i) y) fun y _ => h2 v y

variable {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- Primitives of the components in the direction of the time, cut off, of convergent pairs. -/
private theorem exists_phase {u : ℕ → M → PairSpace} {v : M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n)) (hv : S.pairs.IsSmooth v)
    (hc : S.pairs.ConvergesSmoothly univ u v) {R : ℝ} (hR : 0 < R) :
    ∃ (ξ : ℕ → M → ℝ) (ξ₀ : M → ℝ), (∀ n, ContMDiff I 𝓘(ℝ) ∞ (ξ n)) ∧ ContMDiff I 𝓘(ℝ) ∞ ξ₀ ∧
      (∀ x, TendstoNearM I atTop ξ ξ₀ x) ∧ (∀ x, τ x ≤ R → ξ₀ x = 0 ∧ ∀ n, ξ n x = 0) ∧
      ∀ n k, ∀ p ∈ (Φ k).map.source, R + 1 / 2 ≤ (Φ k).sign * p.1 →
        frameDeriv T.frame 0 (ξ n) ((Φ k).map p) = (u n ((Φ k).map p)).fst 0 := by
  have hτ := h.contMDiff
  let χ (s : ℝ) : ℝ := Real.smoothTransition (2 * (s - R))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let c (x : M) : PiLp 2 fun _ : Fin 4 => ℝ := χ (τ x) • (MetricBundle.trivial T ℝ).gradient τ x
  have hcs : (MetricBundle.trivial T ℝ).forms.IsSmooth c := MetricBundle.isSmooth_iff.2 fun x =>
    .smul ((hχ.contMDiff.comp hτ) x) (MetricBundle.isSmoothAt_trivial.2 (hτ x)).gradient
  -- the components
  let a (u : M → PairSpace) (x : M) : ℝ := ⟪(u x).fst, c x⟫
  have ha0 (u : M → PairSpace) (x : M) (hx : τ x ≤ R) : a u x = 0 := by
    simp [a, c, χ, Real.smoothTransition.zero_of_nonpos (show 2 * (τ x - R) ≤ 0 by linarith)]
  have ha {u : M → PairSpace} (hu : S.pairs.IsSmooth u) : ContMDiff I 𝓘(ℝ) ∞ (a u) :=
    MetricBundle.isSmooth_trivial.1 ((MetricBundle.isParallelPairing_inner _).isSmooth
      (MetricBundle.isSmooth_prod.1 hu).1 hcs)
  have hs {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :=
    (MetricBundle.isSmoothAt_trivial (T := T)).2 (hf x)
  have hac : (MetricBundle.trivial T ℝ).ConvergesSmoothly univ (fun n => a (u n)) (a v) :=
    (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => hs (ha (hu n)) x)
      fun x _ => hs (ha hv) x).2 fun x _ => tendsto_inner
        ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hu n).isSmoothAt x)
          fun x _ => hv.isSmoothAt x).1 hc x trivial) hcs
  choose ξ hξ hξ0 hξd using fun n => h.exists_primitive hR (ha (hu n)) (ha0 _)
  obtain ⟨ξ₀, hξ₀, hξ₀0, hξ₀d⟩ := h.exists_primitive hR (ha hv) (ha0 _)
  refine ⟨ξ, ξ₀, hξ, hξ₀, fun x => (MetricBundle.convergesSmoothly_iff isOpen_univ
    (fun n x _ => hs (hξ n) x) fun x _ => hs hξ₀ x).1 (fun m K _ hK ε hε => ?_) x trivial,
      fun x hx => ⟨hξ₀0 x hx, fun n => hξ0 n x hx⟩, fun n k p hp hpR => ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hτ.continuous.continuousOn
    filter_upwards [hac m _ (subset_univ _) (h.isCompact_le B) (ε / ENNReal.ofReal B)
      (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)] with n hn x hx
    refine (h.orderSize_le_of_hasDerivAt hR ((ha (hu n)).sub (ha hv)) (fun x hx => ?_)
      ((hξ n).sub hξ₀) (fun x hx => ?_) (fun k p hp => ?_) m hn
        ((le_abs_self _).trans (hB x hx))).trans ENNReal.mul_div_le
    · rw [ha0 _ x hx, ha0 _ x hx, sub_zero]
    · rw [hξ0 n x hx, hξ₀0 x hx, sub_zero]
    · exact ((hξd n k p hp).sub (hξ₀d k p hp)).congr_deriv (mul_sub _ _ _).symm
  · have h1 := (Φ k).isIdentification_plus.toIsIdentification
    rw [← h1.frameDeriv_comp hp 0 ((hξ n).mdifferentiableAt (by simp))]
    refine (frameDeriv_cylinderFrame_zero (((hξ n).mdifferentiableAt (by simp)).comp p
      ((h1.contMDiffAt hp).mdifferentiableAt (by simp)))).trans ((hξd n k p hp).deriv.trans ?_)
    have h2 : χ (τ ((Φ k).map p)) = 1 := by
      rw [show τ ((Φ k).map p) = (Φ k).sign * p.1 from h.apply_map k p hp]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    show (Φ k).sign * ⟪(u n ((Φ k).map p)).fst, χ (τ ((Φ k).map p)) •
      (MetricBundle.trivial T ℝ).gradient τ ((Φ k).map p)⟫ = _
    have h3 : (MetricBundle.trivial T ℝ).gradient τ ((Φ k).map p) =
      EuclideanSpace.single 0 (Φ k).sign := h.gradient_map (k := k) hp
    rw [h2, one_smul, h3, EuclideanSpace.inner_single_right, ← mul_assoc, (Φ k).sign_mul_self,
      one_mul]
    rfl

/-- **Temporal gauge far out on the ends**, for all pairs of a convergent sequence. -/
theorem TendstoGauge.exists_time_eq_zero {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n)) {g : ℕ → M → ℂ} {v₀ : M → PairSpace}
    (hg : S.TendstoGauge v g v₀) {R : ℝ} (hR : 0 < R) :
    ∃ (g' : ℕ → M → ℂ) (v₁ : M → PairSpace), S.TendstoGauge v g' v₁ ∧
      (∀ x, τ x ≤ R → v₁ x = v₀ x ∧ ∀ n, g' n x = g n x) ∧
      ∀ n k (s : ℝ), R + 1 ≤ s → (Φ k).time (gauge T (g' n) (v n)) ((Φ k).sign * s) = 0 := by
  have hg0 (n : ℕ) (x : M) : g n x ≠ 0 :=
    norm_ne_zero_iff.1 ((hg.norm_eq_one n x).trans_ne one_ne_zero)
  have hu (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (v n)) := MetricBundle.isSmooth_iff.2 fun x =>
    isSmoothAt_gauge (hg.contMDiff n x) (hg0 n x) ((hv n).isSmoothAt x)
  obtain ⟨ξ, ξ₀, hξ, hξ₀, hlim, h0, hd⟩ := exists_phase h hu hg.isSmooth hg.convergesSmoothly
    (show 0 < R + 1 / 2 by positivity)
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  let e (ξ : M → ℝ) (x : M) : ℂ := Complex.exp (ξ x * Complex.I)
  have he {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (e ξ) :=
    hexp.comp_contMDiff hξ
  have hmul (n : ℕ) : gauge T (fun x => e (ξ n) x * g n x) (v n) =
      gauge T (e (ξ n)) (gauge T (g n) (v n)) := funext fun x =>
    gauge_mul ((he (hξ n)).mdifferentiableAt (by simp)) ((hg.contMDiff n).mdifferentiableAt
      (by simp)) (Complex.exp_ne_zero _) (hg0 n x) _
  have hs {ξ : M → ℝ} (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) {u : M → PairSpace} (hu : S.pairs.IsSmooth u)
      (x : M) : S.pairs.IsSmoothAt (gauge T (e ξ) u) x :=
    isSmoothAt_gauge (he hξ x) (Complex.exp_ne_zero _) (hu.isSmoothAt x)
  refine ⟨fun n x => e (ξ n) x * g n x, gauge T (e ξ₀) v₀, ⟨fun n => ?_, fun n x => ?_,
    MetricBundle.isSmooth_iff.2 (hs hξ₀ hg.isSmooth), ?_⟩, fun x hx => ⟨?_, fun n => ?_⟩,
      fun n k s hs => funext fun y => ?_⟩
  · exact (contDiff_fst.mul contDiff_snd).comp_contMDiff ((he (hξ n)).prodMk_space (hg.contMDiff n))
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hg.norm_eq_one, one_mul]
  · simp only [hmul]
    exact (MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => hs (hξ n) (hu n) x)
      fun x _ => hs hξ₀ hg.isSmooth x).2 fun x _ => tendstoSmoothlyAt_gauge
        ((hlim x).comp isOpen_univ hexp.contDiffOn trivial) (Complex.exp_ne_zero _)
          ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n x _ => (hu n).isSmoothAt x)
            fun x _ => hg.isSmooth.isSmoothAt x).1 hg.convergesSmoothly x trivial)
  · have h1 : e ξ₀ =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds
        (show τ x < R + 1 / 2 by linarith)] with y hy
      simp [e, (h0 y (le_of_lt hy)).1]
    rw [gauge_congr h1, gauge_one]
  · simp [e, (h0 x (by linarith)).2 n]
  · have hs' : (Φ k).sign * ((Φ k).sign * s) = s := by
      rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    have h1 := hd n k ((Φ k).sign * s, y) (((Φ k).toMetricEnd.mem_source_map _).2
      (hs'.symm ▸ by linarith)) (hs'.symm ▸ by linarith)
    rw [hmul n]
    refine (congrArg (fun q : PairSpace => q.fst 0) ((Φ k).toPath_time_slice
      (gauge T (e (ξ n)) (gauge T (g n) (v n))) ((Φ k).sign * s, y))).trans ?_
    refine (congrArg _ ((gaugeForm_exp ((hξ n).mdifferentiableAt (by simp)) 0).trans h1)).trans
      (sub_self _)

end SpincBundle

end FurtherProofs.MonopoleKnot
