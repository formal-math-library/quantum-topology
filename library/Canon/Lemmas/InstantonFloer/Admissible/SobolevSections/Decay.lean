/-
Smooth sections over the cylinder that decay exponentially lie in the weighted Sobolev spaces.
-/
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.Calculus.SecondFactor
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CompactCovers
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Smooth sections in the weighted Sobolev spaces

A smooth section over the cylinder on a closed 3-manifold which decays exponentially, with all
derivatives, after multiplication by `exp (ε t)` is the limit of its parts between long times.  So
it lies in the spaces `exp (-ε t) L²_k` of all orders.

## Main results

* `InstantonFloer.Admissible.mk_mem_sobolevSpace`: such sections lie in the spaces.
* `InstantonFloer.Admissible.eventually_mk_mem_sobolevSpace`: sections with one small weight lie
  in the spaces for all small `ε > 0`.
* `InstantonFloer.Admissible.mk_smul_mem_sobolevSpace`: a pair times a function of the time.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- A smooth function of the time that is `1` between `-1` and `1` and has compact support. -/
def timeCut (t : ℝ) : ℝ := Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

theorem contDiff_timeCut : ContDiff ℝ ∞ timeCut :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem timeCut_eq_one {t : ℝ} (ht : |t| ≤ 1) : timeCut t = 1 := by
  rw [abs_le] at ht
  rw [timeCut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem timeCut_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : timeCut t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [timeCut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [timeCut, Real.smoothTransition.zero_of_nonpos (x := 2 + t) (by linarith), mul_zero]

theorem hasCompactSupport_timeCut : HasCompactSupport timeCut :=
  HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun t ht => timeCut_eq_zero <| by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · exact le_abs.2 (.inr (by linarith))
    · exact le_abs.2 (.inl h.le)

/-- The derivatives of `Real.smoothTransition` are bounded. -/
theorem exists_norm_iteratedFDeriv_smoothTransition_le (j : ℕ) :
    ∃ c : ℝ, ∀ t, ‖iteratedFDeriv ℝ j Real.smoothTransition t‖ ≤ c :=
  Real.smoothTransition.exists_norm_iteratedFDeriv_le j

/-- The derivatives of a function of the time spread out over longer times are bounded together. -/
theorem exists_norm_iteratedFDeriv_timeCut_le (j : ℕ) : ∃ c : ℝ, ∀ (n : ℕ) (p : ℝ × Coord 3),
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => timeCut (q.1 / (n + 1))) p‖ ≤ c := by
  obtain ⟨c, hc⟩ := (hasCompactSupport_timeCut.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (contDiff_timeCut.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top))
  refine ⟨c, fun n p => ?_⟩
  let L : ℝ × Coord 3 →L[ℝ] ℝ := ((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.fst ℝ ℝ (Coord 3)
  have hL : ‖L‖ ≤ 1 := by
    refine (norm_smul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ (Coord 3)))
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have h : (fun q : ℝ × Coord 3 => timeCut (q.1 / (n + 1))) = timeCut ∘ L :=
    funext fun q => congrArg timeCut (by simp [L, div_eq_inv_mul])
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right L (contDiff_timeCut.of_le
    (by exact_mod_cast le_top)) p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => hL)).trans (hc _)

/-- A function of the time on the cylinder has the derivatives of the function. -/
theorem norm_iteratedFDeriv_comp_fst_le {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (j : ℕ)
    (p : ℝ × Coord 3) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => χ q.1) p‖ ≤ ‖iteratedFDeriv ℝ j χ p.1‖ := by
  show ‖iteratedFDeriv ℝ j (χ ∘ ContinuousLinearMap.fst ℝ ℝ (Coord 3)) p‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (hχ.of_le (m := j)
    (by exact_mod_cast le_top)) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ (Coord 3))

/-- The derivatives of an exponential of the time are bounded by it. -/
theorem norm_iteratedFDeriv_exp_le (b : ℝ) (j : ℕ) (p : ℝ × Coord 3) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => Real.exp (b * q.1)) p‖ ≤
      |b| ^ j * Real.exp (b * p.1) := by
  refine (norm_iteratedFDeriv_comp_fst_le (χ := fun s => Real.exp (b * s)) (by fun_prop) j
    p).trans_eq ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, norm_mul, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bounds on all derivatives multiply. -/
theorem exists_bound_smul {ι : Type*} {a : ι → ℝ × Coord 3 → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    {r s : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) (hs : ∀ t, 0 ≤ s t)
    (h : ∀ j : ℕ, ∃ c : ℝ, ∀ i p, ‖iteratedFDeriv ℝ j (a i) p‖ ≤ c * r p.1)
    {U P : Set (ℝ × Coord 3)} (hU : IsOpen U) (hP : P ⊆ U) {f : ℝ × Coord 3 → F}
    (hf : ContDiffOn ℝ ∞ f U)
    (h' : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ j f p‖ ≤ c * s p.1) (k : ℕ) :
    ∃ c : ℝ, ∀ i, ∀ p ∈ P, ‖iteratedFDeriv ℝ k (fun q => a i q • f q) p‖ ≤
      c * (r p.1 * s p.1) := by
  choose b hb using h
  choose c hc using h'
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * max (b j) 0 * max (c (k - j)) 0,
    fun i p hp => ?_⟩
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h1 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (ha i).contDiffOn hf hU.uniqueDiffOn
    (hP hp) hk
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hP hp)] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (a i) p‖ * ‖iteratedFDeriv ℝ (k - j) f p‖
      ≤ (k.choose j : ℝ) * (max (b j) 0 * r p.1) * (max (c (k - j)) 0 * s p.1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((hb j i p).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr _))) (Nat.cast_nonneg _))
          ((hc (k - j) p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs _)))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (le_max_right _ _) (hr _)))
    _ = _ := by ring

/-- A smooth function that decays exponentially with its derivatives is approximated by what lies
between long times. -/
theorem tendsto_lintegral_timeCut {U C : Set (Coord 3)} (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) {f : ℝ × Coord 3 → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ univ ×ˢ C, ‖iteratedFDeriv ℝ j f p‖ ≤ c * Real.exp (-μ * |p.1|))
    (k : ℕ) :
    Tendsto (fun n : ℕ × ℕ => ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 =>
      (timeCut (q.1 / (n.1 + 1)) - timeCut (q.1 / (n.2 + 1))) • f q) p‖ₑ ^ 2) atTop (𝓝 0) := by
  have hU' : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hC' : (univ : Set ℝ) ×ˢ C ⊆ univ ×ˢ U := prod_mono_right hCU
  have hcut (n : ℕ) : ContDiff ℝ ∞ fun q : ℝ × Coord 3 => timeCut (q.1 / (n + 1)) :=
    contDiff_timeCut.comp (contDiff_fst.div_const _)
  have ha (n : ℕ × ℕ) : ContDiff ℝ ∞ fun q : ℝ × Coord 3 =>
      timeCut (q.1 / (n.1 + 1)) - timeCut (q.1 / (n.2 + 1)) := (hcut n.1).sub (hcut n.2)
  have ha' (j : ℕ) : ∃ c : ℝ, ∀ (n : ℕ × ℕ) (p : ℝ × Coord 3), ‖iteratedFDeriv ℝ j (fun q :
      ℝ × Coord 3 => timeCut (q.1 / (n.1 + 1)) - timeCut (q.1 / (n.2 + 1))) p‖ ≤ c * 1 := by
    obtain ⟨c, hc⟩ := exists_norm_iteratedFDeriv_timeCut_le j
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    refine ⟨c + c, fun n p => ?_⟩
    rw [mul_one]
    have e := iteratedFDeriv_sub_apply (x := p) (((hcut n.1).of_le hj).contDiffAt)
      (((hcut n.2).of_le hj).contDiffAt)
    exact (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add (hc _ _) (hc _ _)))
  obtain ⟨c, hc⟩ := exists_bound_smul ha (r := fun _ => 1) (s := fun t => Real.exp (-μ * |t|))
    (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le) ha' hU' hC' hf h k
  have hlim := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := volume.restrict ((univ : Set ℝ) ×ˢ C)) (l := (atTop : Filter (ℕ × ℕ)))
    (F := fun n p => ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 =>
      (timeCut (q.1 / (n.1 + 1)) - timeCut (q.1 / (n.2 + 1))) • f q) p‖ₑ ^ 2) (f := fun _ => 0)
    (fun p => ENNReal.ofReal (c * Real.exp (-μ * |p.1|)) ^ 2) ?_ ?_ ?_ ?_
  · simpa using hlim
  · refine .of_forall fun n => ?_
    have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have h1 := ((ha n).contDiffOn.smul hf).continuousOn_iteratedFDerivWithin hk hU'.uniqueDiffOn
    have h2 := h1.congr fun p hp => (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) k hU' hp).symm
    exact ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
      (h2.mono hC'))).aemeasurable (MeasurableSet.univ.prod hC.measurableSet)
  · refine .of_forall fun n => (ae_restrict_iff' (MeasurableSet.univ.prod hC.measurableSet)).2
      (.of_forall fun p hp => ?_)
    refine pow_le_pow_left' ?_ 2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hc n p hp).trans_eq (by rw [one_mul]))
  · have h1 : ∫⁻ t : ℝ, ENNReal.ofReal (c * Real.exp (-μ * |t|)) ^ 2 ≠ ⊤ := by
      have h2 : ∫⁻ t : ℝ, ENNReal.ofReal (c ^ 2 * Real.exp (-μ * |t|)) ≠ ⊤ :=
        (Integrable.lintegral_lt_top ((AndersenKashaev.integrable_exp_neg_mul_norm (E := ℝ)
          volume hμ).const_mul (c ^ 2))).ne
      refine ne_top_of_le_ne_top h2 (lintegral_mono fun t => ?_)
      have h3 : Real.exp (-μ * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      have h4 := (Real.exp_pos (-μ * |t|)).le
      calc ENNReal.ofReal (c * Real.exp (-μ * |t|)) ^ 2
          ≤ ENNReal.ofReal (|c| * Real.exp (-μ * |t|)) ^ 2 := pow_le_pow_left'
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self c) h4)) 2
        _ = ENNReal.ofReal ((|c| * Real.exp (-μ * |t|)) ^ 2) :=
            (ENNReal.ofReal_pow (by positivity) 2).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            rw [mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have h3 := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := volume.restrict C)
      (f := fun t : ℝ => ENNReal.ofReal (c * Real.exp (-μ * |t|)) ^ 2) (g := fun _ => 1)
      (by fun_prop) (by fun_prop)
    simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at h3
    rw [h3]
    exact ENNReal.mul_ne_top h1 hC.measure_lt_top.ne
  · refine .of_forall fun p => tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |p.1|
    filter_upwards [eventually_ge_atTop (N, N)] with n hn
    have h1 : (fun q : ℝ × Coord 3 => (timeCut (q.1 / (n.1 + 1)) -
        timeCut (q.1 / (n.2 + 1))) • f q) =ᶠ[𝓝 p] fun _ => 0 := by
      have h2 : ∀ᶠ q : ℝ × Coord 3 in 𝓝 p, |q.1| < N :=
        (continuous_fst.abs.tendsto p).eventually_lt_const hN
      filter_upwards [h2] with q hq
      have h3 (m : ℕ) (hm : N ≤ m) : timeCut (q.1 / (m + 1)) = 1 := timeCut_eq_one <| by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1), div_le_one (by positivity)]
        have : (N : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [h3 _ hn.1, h3 _ hn.2, sub_self, zero_smul]
    have h2 := (Filter.EventuallyEq.iteratedFDeriv ℝ h1 k).self_of_nhds
    have h3 : ‖iteratedFDeriv ℝ k (fun _ : ℝ × Coord 3 => (0 : F)) p‖ₑ ^ 2 = 0 := by
      rw [iteratedFDeriv_fun_zero]
      simp
    rw [h2, h3]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- **A smooth section** which, after multiplication by `exp (ε t)`, decays exponentially with its
derivatives lies in `exp (-ε t) L²_k`. -/
theorem mk_mem_sobolevSpace [CompactSpace M] {u : ℝ → FramePair A}
    (hu : ∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2)
    (hs : ∀ i, ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i)) {ε : ℝ}
    (hd : ∀ i C, IsCompact C → C ⊆ A.domain i → ∃ μ > 0, ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ univ ×ˢ C,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ ≤
        c * Real.exp (-μ * |p.1|)) (k : ℕ) :
    (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k := by
  refine ⟨u, fun n t => timeCut (t / (n + 1)) • u t, rfl, fun n => ⟨fun t =>
    (GaugeAnalysis.pairForms P).smul_mem _ (hu t), fun i => ?_, 2 * (n + 1), fun t ht => ?_⟩,
      tendsToIn_iff.2 ⟨fun i => .of_forall fun p => ?_, fun i C hC hCA => ?_⟩⟩
  · exact (contDiff_timeCut.comp (contDiff_fst.div_const _)).contDiffOn.smul (hs i)
  · have h : 2 ≤ |t / (n + 1)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), le_div_iff₀ (by positivity)]
      exact ht.le
    exact (congrArg (· • u t) (timeCut_eq_zero h)).trans (zero_smul _ _)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |p.1|
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : timeCut (p.1 / (n + 1)) = 1 := timeCut_eq_one <| by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_one (by positivity)]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact ((congrArg (· • valueAt u i p) h).trans (one_smul _ _)).symm
  · obtain ⟨μ, hμ, hc⟩ := hd i C hC hCA
    have h := tendsto_finsetSum (Finset.range (k + 1)) fun j _ => tendsto_lintegral_timeCut
      (A.isOpen_domain i) hC hCA (f := fun q => Real.exp (ε * q.1) • valueAt u i q)
      (ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) (hs i)) hμ hc
        j
    rw [Finset.sum_const_zero] at h
    refine h.congr fun n => Finset.sum_congr rfl fun j _ => lintegral_congr fun p => ?_
    have e : (fun q : ℝ × Coord 3 => (timeCut (q.1 / (n.1 + 1)) - timeCut (q.1 / (n.2 + 1))) •
        Real.exp (ε * q.1) • valueAt u i q) = fun q => Real.exp (ε * q.1) • valueAt ((fun t =>
          timeCut (t / (n.1 + 1)) • u t) - fun t => timeCut (t / (n.2 + 1)) • u t) i q := by
      funext q
      rw [smul_comm, sub_smul]
      rfl
    rw [e]

/-- Bounds on the derivatives of the components are bounds on the derivatives of the values. -/
theorem exists_bound_valueAt {u : ℝ → FramePair A} {i : A.Index} {C : Set (Coord 3)} {T : Set ℝ}
    (hC : C ⊆ A.domain i)
    (hs : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i))
    {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t) {j : ℕ} (h : ∃ c : ℝ, ∀ t ∈ T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * r t ∧
        ∀ μ, ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤ c * r t) :
    ∃ c : ℝ, ∀ p ∈ T ×ˢ C, ‖iteratedFDeriv ℝ j (valueAt u i) p‖ ≤ c * r p.1 := by
  obtain ⟨c, hc⟩ := h
  let L (μ : Fin 3) : End3 →L[ℝ] Fin 3 → End3 := ContinuousLinearMap.single ℝ (fun _ => End3) μ
  refine ⟨|c| + ∑ μ, ‖L μ‖ * |c|, fun p hp => ?_⟩
  have hp' : (univ : Set ℝ) ×ˢ A.domain i ∈ 𝓝 p :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hC hp.2⟩
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have h1 := (hs.1.contDiffAt hp').of_le hj
  have h2 (μ) := ((hs.2 μ).contDiffAt hp').of_le hj
  have e : valueAt u i = fun q : ℝ × Coord 3 =>
      ((u q.1).1 i q.2, ∑ μ, L μ ((u q.1).2 i q.2 μ)) := by
    funext q
    refine Prod.ext rfl (funext fun μ => ?_)
    simp [valueAt, L, Finset.sum_apply, Pi.single_apply]
  have h3 (μ) : ContDiffAt ℝ j (fun q : ℝ × Coord 3 => L μ ((u q.1).2 i q.2 μ)) p :=
    (L μ).contDiff.contDiffAt.comp p (h2 μ)
  have h4 : c * r p.1 ≤ |c| * r p.1 := mul_le_mul_of_nonneg_right (le_abs_self c) (hr _)
  have h5 (μ) : 0 ≤ ‖L μ‖ * |c| := by positivity
  rw [e, iteratedFDeriv_prodMk h1 (ContDiffAt.sum fun μ _ => h3 μ) le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  refine max_le ((hc p.1 hp.1 p.2 hp.2).1.trans (h4.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => h5 μ)) (hr _)))) ?_
  rw [iteratedFDeriv_fun_sum_apply fun μ _ => h3 μ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => ?_).trans_eq
    (Finset.sum_mul _ _ _).symm |>.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg c)) (hr _)))
  have h6 := (L μ).iteratedFDeriv_comp_left (h2 μ) le_rfl
  refine (congrArg norm h6).trans_le (((L μ).norm_compContinuousMultilinearMap_le _).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((hc p.1 hp.1 p.2 hp.2).2 μ).trans h4) (norm_nonneg _)

/-- **Smooth sections with one small weight**, which decay exponentially towards `+∞` and grow less
than every exponential towards `-∞`, lie in `exp (-ε t) L²_k` for all `k` and all small `ε > 0`. -/
theorem eventually_mk_mem_sobolevSpace [CompactSpace M] {u : ℝ → FramePair A}
    (hu : ∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i))
    (hd : IsExpSmall (Ici 0) u)
    (hg : ∀ η > 0, ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ, ∃ c : ℝ,
      ∀ t ≤ 0, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
            c * Real.exp (η * |t|) ∧
          ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
            c * Real.exp (η * |t|)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k,
      (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε k := by
  obtain ⟨δ, hδ, hd⟩ := hd
  have hv (i) : ContDiffOn ℝ ∞ (valueAt u i) (univ ×ˢ A.domain i) :=
    (hs i).1.prodMk (contDiffOn_pi.2 (hs i).2)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε k
  refine mk_mem_sobolevSpace hu hv (fun i C hC hCA => ⟨min (δ - ε) (ε / 2),
    lt_min (sub_pos.2 hε.2) (half_pos hε.1), fun j => ?_⟩) k
  have key {T : Set ℝ} {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
      (hT : ∀ t ∈ T, Real.exp (ε * t) * r t ≤ Real.exp (-min (δ - ε) (ε / 2) * |t|))
      (h : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ T ×ˢ C, ‖iteratedFDeriv ℝ j (valueAt u i) p‖ ≤ c * r p.1) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ T ×ˢ C, ‖iteratedFDeriv ℝ j
        (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt u i q) p‖ ≤
          c * Real.exp (-min (δ - ε) (ε / 2) * |p.1|) := by
    obtain ⟨c, hc⟩ := exists_bound_smul (ι := Unit) (a := fun _ q => Real.exp (ε * q.1))
      (fun _ => by fun_prop) (fun t => (Real.exp_pos (ε * t)).le) hr
      (fun j => ⟨|ε| ^ j, fun _ p => norm_iteratedFDeriv_exp_le ε j p⟩)
      (isOpen_univ.prod (A.isOpen_domain i)) (prod_mono (subset_univ T) hCA) (hv i) h j
    refine ⟨|c|, abs_nonneg c, fun p hp => (hc () p hp).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) (mul_nonneg (Real.exp_pos _).le (hr _))).trans
      (mul_le_mul_of_nonneg_left (hT p.1 hp.1) (abs_nonneg c))
  have hT₁ (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : Real.exp (ε * t) * Real.exp (-δ * |t|) ≤
      Real.exp (-min (δ - ε) (ε / 2) * |t|) := by
    rw [← Real.exp_add, abs_of_nonneg (mem_Ici.1 ht)]
    exact Real.exp_le_exp.2 (by nlinarith [min_le_left (δ - ε) (ε / 2), mem_Ici.1 ht])
  have hT₂ (t : ℝ) (ht : t ∈ Iic (0 : ℝ)) : Real.exp (ε * t) * Real.exp (ε / 2 * |t|) ≤
      Real.exp (-min (δ - ε) (ε / 2) * |t|) := by
    rw [← Real.exp_add, abs_of_nonpos (mem_Iic.1 ht)]
    exact Real.exp_le_exp.2 (by nlinarith [min_le_right (δ - ε) (ε / 2), mem_Iic.1 ht])
  obtain ⟨c₁, h₁, hc₁⟩ := key (fun t => (Real.exp_pos _).le) hT₁
    fun j => exists_bound_valueAt hCA (hs i) (fun t => (Real.exp_pos _).le) (hd i C hC hCA j)
  obtain ⟨c₂, h₂, hc₂⟩ := key (fun t => (Real.exp_pos _).le) hT₂
    fun j => exists_bound_valueAt hCA (hs i) (fun t => (Real.exp_pos _).le)
      (hg (ε / 2) (half_pos hε.1) i C hC hCA j)
  refine ⟨c₁ + c₂, fun p hp => ?_⟩
  have h0 := (Real.exp_pos (-min (δ - ε) (ε / 2) * |p.1|)).le
  rcases le_total 0 p.1 with h | h
  · exact (hc₁ p ⟨h, hp.2⟩).trans (mul_le_mul_of_nonneg_right (by linarith) h0)
  · exact (hc₂ p ⟨h, hp.2⟩).trans (mul_le_mul_of_nonneg_right (by linarith) h0)

/-- A smooth pair times a function of the time which decays with its derivatives after
multiplication by `exp (ε t)` lies in `exp (-ε t) L²_k`. -/
theorem mk_smul_mem_sobolevSpace [CompactSpace M] {w : FramePair A}
    (hw : P.IsZeroForm w.1 ∧ P.IsOneForm w.2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {ε μ : ℝ} (hμ : 0 < μ) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (h : ∀ j : ℕ, ∃ c : ℝ, ∀ t, ‖iteratedFDeriv ℝ j χ t‖ ≤ c * r t)
    (hε : ∀ t, Real.exp (ε * t) * r t ≤ Real.exp (-μ * |t|)) (k : ℕ) :
    (Submodule.Quotient.mk fun t => χ t • w : SectionClass A) ∈ sobolevSpace P ε k := by
  have hW (i) : ContDiffOn ℝ ∞ (valueAt (fun _ => w) i) (univ ×ˢ A.domain i) :=
    ((hw.1.1 i).prodMk (contDiffOn_pi.2 fun μ => hw.2.1 i μ)).comp contDiffOn_snd fun p hp => hp.2
  have hu (i) : ContDiffOn ℝ ∞ (valueAt (fun t => χ t • w) i) (univ ×ˢ A.domain i) :=
    (hχ.comp contDiff_fst).contDiffOn.smul (hW i)
  refine mk_mem_sobolevSpace (fun t => (GaugeAnalysis.pairForms P).smul_mem _ hw) hu
    (fun i C hC hCA => ⟨μ, hμ, fun j => ?_⟩) k
  have hU := (isOpen_univ (X := ℝ)).prod (A.isOpen_domain i)
  have h0 (l : ℕ) : ∃ c : ℝ, ∀ p ∈ univ ×ˢ C,
      ‖iteratedFDeriv ℝ l (valueAt (fun _ => w) i) p‖ ≤ c * 1 := by
    simp only [mul_one]
    exact hC.exists_norm_iteratedFDeriv_comp_snd_le (A.isOpen_domain i) hCA
      ((hw.1.1 i).prodMk (contDiffOn_pi.2 fun μ => hw.2.1 i μ)) l
  obtain ⟨c, hc⟩ := exists_bound_smul (ι := Unit) (a := fun _ q => Real.exp (ε * q.1))
    (fun _ => by fun_prop) (fun t => (Real.exp_pos (ε * t)).le)
    (fun t => mul_nonneg (hr t) zero_le_one)
    (fun j => ⟨|ε| ^ j, fun _ p => norm_iteratedFDeriv_exp_le ε j p⟩) hU (prod_mono_right hCA)
    (hu i) (fun l => by
      obtain ⟨c, hc⟩ := exists_bound_smul (ι := Unit) (a := fun _ q => χ q.1)
        (fun _ => hχ.comp contDiff_fst) hr (fun _ => zero_le_one) (fun j => (h j).imp
          fun c hc _ p => (norm_iteratedFDeriv_comp_fst_le hχ j p).trans (hc p.1)) hU
        (prod_mono_right hCA) (hW i) h0 l
      exact ⟨c, hc ()⟩) j
  refine ⟨|c|, fun p hp => (hc () p hp).trans ?_⟩
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (mul_nonneg (Real.exp_pos _).le (hr _))).trans
    (mul_le_mul_of_nonneg_left (hε p.1) (abs_nonneg c))

end InstantonFloer.Admissible
