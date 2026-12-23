/-
Solutions of the monopole equations with limits converge exponentially on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedFunctional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Integral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TimeIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.SmallPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.MeanFunctional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Limits
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ConstantPhases

/-!
# Convergence on the ends

A bounded solution of the monopole equations on a four-manifold with ends converges exponentially to
a zero of the gradient on each end, in all orders, after a gauge transformation of the manifold.  If
it is near a pair which is constant far out, up to gauge, it has the same limits as this pair.

Far out the transformation removes the component along the ends, so the slices follow the flow of
the gradient.  The functional of the slices is monotone, and its means are bounded because the
solution is; so the energy is finite.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.time_gauge`: the component along a neck of a gauge
  transform.
* `FurtherProofs.MonopoleKnot.exists_isAsymptotic_of_bounded`: bounded solutions.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_gaugeField_eq`: the limits of fields whose
  difference is in `L²`.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.isRepresentedBy`: the classes of the
  limits.
* `FurtherProofs.MonopoleKnot.exists_isAsymptotic_of_mem_withLimits`: solutions with given limits.
* `FurtherProofs.MonopoleKnot.eq_of_mem_withLimits`: the limits of a solution are unique.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MonopoleFloer MeasureTheory Filter
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- An antitone function whose means before and after a time are bounded is bounded there. -/
private theorem abs_le_of_antitoneOn {f : ℝ → ℝ} {t C : ℝ}
    (hf : AntitoneOn f (Icc (t - 1) (t + 1))) (h₁ : |∫ s in (t - 1)..t, f s| ≤ C)
    (h₂ : |∫ s in t..(t + 1), f s| ≤ C) : |f t| ≤ C := by
  have ht : t ∈ Icc (t - 1) (t + 1) :=
      ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_one⟩
  have hi {a b : ℝ} (ha : t - 1 ≤ a) (hab : a ≤ b) (hb : b ≤ t + 1) :
      IntervalIntegrable f volume a b :=
    (hf.mono (uIcc_of_le hab ▸ Icc_subset_Icc ha hb)).intervalIntegrable
  have h3 := intervalIntegral.integral_mono_on (sub_le_self _ zero_le_one) intervalIntegrable_const
    (hi le_rfl (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)) fun s
        (hs : s ∈ Icc (t - 1) t) =>
      hf ⟨hs.1, hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩ ht hs.2
  have h4 := intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
    (hi (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one) le_rfl)
        intervalIntegrable_const
      fun s (hs : s ∈ Icc t (t + 1)) => hf ht
          ⟨sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hs.1 zero_le_one), hs.2⟩ hs.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, one_smul] at h3
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h4
  exact abs_le.2 ⟨(abs_le.1 h₂).1.trans h4, h3.trans (abs_le.1 h₁).2⟩

/-- Integrable functions have small values far out. -/
private theorem exists_lt_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (N : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ s > N, f s < ε := by
  by_contra! h
  have h1 : IntegrableOn (fun _ : ℝ => ε) (Ioi (max N 0)) := by
    refine (hf.mono_set (Ioi_subset_Ioi (le_max_right _ _))).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg hε.le]
    exact h s ((le_max_left _ _).trans_lt hs)
  simpa [hε.ne'] using (integrableOn_const_iff (by simp)).1 h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u v : M → PairSpace}

namespace SpincBundle

/-! ### Temporal gauge -/

/-- The component along a neck of a gauge transform. -/
theorem Neck.time_gauge (N : S.Neck) {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) {t : ℝ}
    (ht : t ∈ N.times) (y : N.datum.Slice) : N.time (gauge T g v) t y =
      N.time v t y - ((g (N.map (t, y)))⁻¹ * deriv (fun s => g (N.map (s, y))) t).im := by
  have hj := N.isIdentification_plus.toIsIdentification
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  have hd := hg.mdifferentiableAt (x := N.map (t, y)) (by simp)
  have h2 := (hj.frameDeriv_comp hy 0 hd).symm.trans (frameDeriv_cylinderFrame_zero
    (hd.comp (t, y) ((hj.contMDiffAt hy).mdifferentiableAt (by simp))))
  have h3 (w : M → PairSpace) : N.time w t y = (w (N.map (t, y))).fst 0 :=
    congrArg (fun q : PairSpace => q.fst 0) (N.toPath_time_slice w (t, y))
  rw [h3, h3]
  exact congrArg (fun w => (v (N.map (t, y))).fst 0 - ((g (N.map (t, y)))⁻¹ * w).im) h2

/-- **Temporal gauge on the ends.** -/
private theorem exists_time_eq_zero {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hv : S.pairs.IsSmooth v) :
    ∃ w, IsGaugeEquivalent T v w ∧ ∀ k t, 2 < (Φ k).sign * t → (Φ k).time w t = 0 := by
  let χ (s : ℝ) : ℝ := Real.smoothTransition (s - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  -- the component along the ends is the derivative of a function
  let a (x : M) : ℝ := ⟪(v x).fst, χ (τ x) • (MetricBundle.trivial T ℝ).gradient τ x⟫
  have ha : ContMDiff I 𝓘(ℝ) ∞ a := MetricBundle.isSmooth_trivial.1
    ((MetricBundle.isParallelPairing_inner _).isSmooth (MetricBundle.isSmooth_prod.1 hv).1
      ((MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 h.contMDiff)).smul
        (hχ.contMDiff.comp h.contMDiff)))
  obtain ⟨ξ, hξ, -, hξ'⟩ := h.exists_primitive one_pos ha fun x hx => by
    have h1 : χ (τ x) = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)
    simp [a, h1]
  let g (x : M) : ℂ := Complex.exp (ξ x * Complex.I)
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I)).comp_contMDiff hξ
  have hg1 (x : M) : ‖g x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨_, ⟨g, hg, hg1, rfl⟩, fun k t ht => funext fun y => ?_⟩
  have hmem : t ∈ (Φ k).times := ((Φ k).mem_times t).2 (zero_lt_two.trans ht)
  have hp : (t, y) ∈ (Φ k).map.source := (Φ k).source_map ▸ ⟨hmem, trivial⟩
  have h1 : (Φ k).sign * a ((Φ k).map (t, y)) = (Φ k).time v t y := by
    have h2 : χ (τ ((Φ k).map (t, y))) = 1 := Real.smoothTransition.one_of_one_le (by
      linarith [show τ ((Φ k).map (t, y)) = (Φ k).sign * t from h.apply_map k _ hp])
    have h3 : (MetricBundle.trivial T ℝ).gradient τ ((Φ k).map (t, y)) =
      EuclideanSpace.single 0 (Φ k).sign := h.gradient_map (k := k) hp
    show (Φ k).sign * ⟪(v ((Φ k).map (t, y))).fst, χ (τ ((Φ k).map (t, y))) •
      (MetricBundle.trivial T ℝ).gradient τ ((Φ k).map (t, y))⟫ = _
    rw [h2, one_smul, h3, EuclideanSpace.inner_single_right, ← mul_assoc, (Φ k).sign_mul_self,
      one_mul]
    exact (congrArg (fun q : PairSpace => q.fst 0) ((Φ k).toPath_time_slice v (t, y))).symm
  have h2 : HasDerivAt (fun s => ξ ((Φ k).map (s, y))) ((Φ k).time v t y) t := h1 ▸ hξ' k (t, y) hp
  have h3 : HasDerivAt (fun s => g ((Φ k).map (s, y)))
      (g ((Φ k).map (t, y)) * ((Φ k).time v t y * Complex.I)) t :=
    (h2.ofReal_comp.mul_const _).cexp
  rw [(Φ k).toNeck.time_gauge hg hmem, h3.deriv,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.1 ((hg1 _).trans_ne one_ne_zero))]
  simp

/-! ### Finite energy -/

/-- The equations with the term of a neck at a gauge transform. -/
theorem Neck.equation_add_term_gauge [BoundarylessManifold I M] (N : S.Neck) {β : ℝ → ℝ}
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) (hv : S.pairs.IsSmooth v)
    (x : M) : S.equation (gauge T g v) x + N.term β (gauge T g v) x =
      turnPair (g x) (S.equation v x + N.term β v x) := by
  rw [equation_gauge hg h1 (hv.isDiffAt x), term_gauge β hg h1 hv, map_add]
  rfl

/-- The norm of a pair on a neck in terms of its path. -/
theorem Neck.norm_sq_map (N : S.Neck) (v : M → PairSpace) (t : ℝ) (y : N.datum.Slice) :
    ‖v (N.map (t, y))‖ ^ 2 = N.time v t y ^ 2 + (∑ i, (N.slice v t).1 y i ^ 2) / 4 +
      ‖(N.slice v t).2 y‖ ^ 2 := by
  rw [← N.toPath_time_slice v (t, y), toPath, WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp [norm_toSpinor, div_pow, Finset.sum_div, show (2 : ℝ) ^ 2 = 4 by norm_num]

/-- Times near a time far out are far out. -/
private theorem End.lt_sign_mul (e : S.End) {r t s : ℝ} (ht : r + 1 < e.sign * t)
    (hs : s ∈ Icc (t - 1) (t + 1)) : r < e.sign * s := by
  have h1 : |e.sign * (t - s)| ≤ 1 := by
    have h2 : |e.sign| = 1 := e.toMetricEnd.abs_sign
    rw [abs_mul, h2, one_mul, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  linarith [(abs_le.1 h1).2]

variable [BoundarylessManifold I M] (e : S.End) {r : ℝ} (hr : 1 ≤ r)
  (heq : ∀ t y, r < e.sign * t → S.equation u (e.map (t, y)) + e.term 1 u (e.map (t, y)) = 0)
  (hu : S.pairs.IsSmooth u)
include hr heq hu

/-- The functional decreases by the square of the gradient. -/
private theorem End.exists_hasDerivAt_functional {t : ℝ} (ht : r < e.sign * t) : ∃ f' : ℝ,
    HasDerivAt (fun s => e.datum.functional (e.slice u s)) (-f') t ∧ fieldNorm e.datum.frame 0
      (gradient e.datum.isLocalFrameOn e.datum.field e.datum.perturbation (e.slice u t)) ^ 2 ≤
        4 * f' := by
  have h1 := (e.mem_times t).2 ((zero_le_one.trans hr).trans_lt ht)
  exact ⟨_, e.hasDerivAt_functional hu h1 fun y => heq t y ht,
    fieldNorm_zero_sq_le_fieldInner e.datum.isLocalFrameOn (isSmoothField_apply
      (isSmoothMap_gradient (contMDiff_direction e.datum.isLocalFrameOn e.datum.field
        e.datum.contMDiff_field e.datum.field_ne_zero) e.datum.isTame.smooth)
          (e.isSmoothField_slice hu h1))⟩

/-- **The functional is bounded** far out. -/
private theorem End.exists_abs_functional_le {K : ℝ} (hK : ∀ p, ‖u p‖ ≤ K) :
    ∃ C, ∀ t, r + 1 < e.sign * t → |e.datum.functional (e.slice u t)| ≤ C := by
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path hu
  replace hcz (t) (ht : r < e.sign * t) := hcz t (hr.trans ht.le)
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  obtain ⟨C, hC⟩ := e.datum.exists_abs_integral_functional_le (x := 0)
    ⟨contMDiff_const, contMDiff_const⟩ (2 * K)
  have key (s : ℝ) (hs : ∀ t ∈ Icc s (s + 1), r < e.sign * t) :
      |∫ t in s..(s + 1), e.datum.functional (e.slice u t)| ≤ C := by
    have hmem (t : ℝ) (ht : t ∈ Icc s (s + 1)) : t ∈ e.times :=
      (e.mem_times t).2 (by linarith [hs t ht])
    have h1 := hC c z s (contDiff_fst.comp_contMDiff hz) hzs (fun t ht =>
      e.timeDeriv_add_gradient_add hu (hmem t ht)
        (fun y => e.term_one_map u (hmem t ht) y ▸ heq t y (hs t ht)) hz ?_) fun t ht y => ?_
    · rwa [intervalIntegral.integral_congr fun t ht => ?_] at h1
      rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)] at ht
      exact congrArg e.datum.functional (hcz t (hs t ht)).2
    · have h2 : Continuous (e.sign * ·) := continuous_const.mul continuous_id
      filter_upwards [(isOpen_lt continuous_const h2).mem_nhds (hs t ht)] with s hs using hcz s hs
    · have h2 := (e.norm_sq_map u t y).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hK _) 2)
      rw [← (hcz t (hs t ht)).2] at h2
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (e.map (t, y)))
      have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((z t).1 y i)
      have h4 := sq_nonneg (e.time u t y)
      rw [sub_zero]
      refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => abs_le_of_sq_le_sq ?_
        (by positivity), (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
      · have h5 := Finset.single_le_sum (fun i _ => sq_nonneg ((z t).1 y i)) (Finset.mem_univ i)
        linarith [sq_nonneg ‖(z t).2 y‖]
      · linarith [sq_nonneg K]
  refine ⟨C, fun t ht => abs_le_of_antitoneOn (f := fun t => e.datum.functional (e.slice u t)) ?_ ?_
    (key t fun s hs => e.lt_sign_mul ht
        ⟨sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hs.1 zero_le_one), hs.2⟩)⟩
  · choose! f' hf hf' using fun s (hs : s ∈ Icc (t - 1) (t + 1)) =>
      e.exists_hasDerivAt_functional hr heq hu (e.lt_sign_mul ht hs)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [(hf s (interior_subset hs)).deriv, neg_nonpos]
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hf' s (interior_subset hs))) four_pos
  · have h1 := key (t - 1) fun s hs => e.lt_sign_mul ht ⟨hs.1, le_add_of_le_of_nonneg
      (hs.2.trans (le_sub_iff_add_le.1 le_rfl)) zero_le_one⟩
    rwa [sub_add_cancel] at h1

/-- **The energy is finite** in temporal gauge. -/
private theorem End.exists_integral_le {K : ℝ} (hK : ∀ p, ‖u p‖ ≤ K) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgt : ∀ t, r < e.sign * t → e.time (gauge T g u) t = 0)
    {z : ℝ → MonopoleFloer.Field e.datum.Slice} (hz : IsSmoothFamily z)
    (hzg : ∀ t, r < e.sign * t → z t = e.slice (gauge T g u) t) :
    ∃ C, ∀ a b, a ≤ b → r + 2 ≤ e.sign * a → r + 2 ≤ e.sign * b →
      IsFlowOn e.datum.isLocalFrameOn e.datum.field (fun _ => e.datum.perturbation) (Icc a b) z ∧
        ∫ t in a..b, fieldNorm e.datum.frame 0 (timeDeriv 1 z t) ^ 2 ≤ C := by
  have he := e.datum.isLocalFrameOn
  have h0 := e.datum.field_ne_zero
  obtain ⟨C, hC⟩ := e.exists_abs_functional_le hr heq hu hK
  have hmem {t : ℝ} (ht : r < e.sign * t) : t ∈ e.times := (e.mem_times t).2
      ((zero_le_one.trans hr).trans_lt ht)
  have hflow (t : ℝ) (ht : r < e.sign * t) : timeDeriv 1 z t =
      -gradient he e.datum.field e.datum.perturbation (z t) := by
    have h1 := e.timeDeriv_add_gradient_add (c := 0) (q := e.datum.perturbation)
      (isSmooth_gauge hu hg hg1) (hmem ht) (fun y => by
        rw [← e.term_one_map _ (hmem ht), e.equation_add_term_gauge hg hg1 hu, heq t y ht,
          map_zero])
      (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)) (by
        have h2 : Continuous (e.sign * ·) := continuous_const.mul continuous_id
        filter_upwards [(isOpen_lt continuous_const h2).mem_nhds ht] with s hs
          using ⟨(hgt s hs).symm, hzg s hs⟩)
    rwa [Pi.zero_apply, orbitDirection_zero, add_zero, ← eq_neg_iff_add_eq_zero] at h1
  refine ⟨8 * C, fun a b hab ha hb => ?_⟩
  have hab' (t : ℝ) (ht : t ∈ Icc a b) : r + 1 < e.sign * t := by
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;> rw [h] at ha hb ⊢ <;>
      linarith [ht.1, ht.2]
  refine ⟨⟨hz, fun t ht => hflow t ((le_add_of_nonneg_right zero_le_one).trans_lt (hab' t ht))⟩, ?_⟩
  choose! f' hf hf' using fun t (ht : r < e.sign * t) => e.exists_hasDerivAt_functional hr heq hu ht
  have h1 (t : ℝ) (ht : t ∈ Icc a b) := (hf t
      ((le_add_of_nonneg_right zero_le_one).trans_lt (hab' t ht))).const_mul (-4)
  refine (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) ((continuous_fieldNorm_family he
      (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0).fun_pow 2).integrableOn_Icc
        fun t ht => ?_).trans ?_
  · have ht' : r < e.sign * t := by linarith [hab' t (Ioo_subset_Icc_self ht)]
    have h2 (x : MonopoleFloer.Field e.datum.Slice) :
        fieldNorm e.datum.frame 0 (-x) ^ 2 = fieldNorm e.datum.frame 0 x ^ 2 := by
      simp [fieldNorm_zero_sq]
    have hγ := e.mem_gaugeGroup hg hg1 (hmem ht')
    rw [hflow t ht', h2, hzg t ht', Neck.slice_gauge hg (hmem ht'), gradient_gaugeField
      e.datum.isTame h0 (contMDiff_direction he e.datum.field e.datum.contMDiff_field h0) hγ
        (e.isSmoothField_slice hu (hmem ht')), fieldNorm_zero_turnField h0 hγ]
    linarith [hf' t ht']
  · have h2 := abs_le.1 (hC a (hab' a (left_mem_Icc.2 hab)))
    have h3 := abs_le.1 (hC b (hab' b (right_mem_Icc.2 hab)))
    linarith

/-! ### Convergence -/

/-- **Bounded solutions on one end** converge exponentially in temporal gauge. -/
private theorem End.exists_isAsymptotic (hD : e.datum.IsRegular) {K : ℝ} (hK : ∀ p, ‖u p‖ ≤ K)
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    (hgt : ∀ t, r < e.sign * t → e.time (gauge T g u) t = 0) :
    ∃ x δ, 0 < δ ∧ IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation x ∧
      e.IsAsymptotic (gauge T g u) x (r + 2) δ := by
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path (isSmooth_gauge hu hg hg1)
  replace hcz (t) (ht : r < e.sign * t) := hcz t (hr.trans ht.le)
  obtain ⟨C, hC⟩ := e.exists_integral_le hr heq hu hK hg hg1 hgt
    ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩ fun t ht => (hcz t ht).2
  obtain ⟨δ, hδ, hlim⟩ := hD.isMorse.exists_tendsToField_mul e.datum.contMDiff_field
    e.datum.field_ne_zero e.datum.isTame
  obtain ⟨x, hx, -, hzx⟩ := hlim e.sign z (r + 2) C e.sign_mul_self fun a b hab ha hb =>
    (hC a b hab ha hb).imp_left IsFlowOn.isFlowIn
  refine ⟨x, δ, hδ, hx, fun t ht => hgt t ((le_add_of_nonneg_right zero_le_two).trans_lt ht), fun k
      => ?_⟩
  obtain ⟨C, hC⟩ := hzx k
  refine ⟨C, fun s hs' => (pathNormNat_congr k fun t ht => ?_).trans_le (hC s hs'.le)⟩
  filter_upwards [isOpen_Ioi.mem_nhds (show -1 < t from lt_of_lt_of_le (by norm_num) ht.1)] with t
      ht
  have ht' : r < e.sign * (e.sign * (s + t)) := by
    rw [← mul_assoc, e.sign_mul_self]
    linarith [mem_Ioi.1 ht]
  rw [(hcz _ ht').2]

end SpincBundle

/-- **Bounded solutions converge exponentially on the ends** to zeros of the gradient. -/
theorem exists_isAsymptotic_of_bounded [BoundarylessManifold I M] {κ : Type*} [Finite κ]
    {Φ : κ → S.End} {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hΦ : ∀ k, (Φ k).datum.IsRegular) (hv : S.pairs.IsSmooth v) {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C)
    {R : ℝ} (hR : ∀ k t y, R < (Φ k).sign * t →
      S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) :
    ∃ w, IsGaugeEquivalent T v w ∧ ∃ r δ, 0 < δ ∧ ∀ k, ∃ x,
      IsStationary (Φ k).datum.isLocalFrameOn (Φ k).datum.field (Φ k).datum.perturbation x ∧
        (Φ k).IsAsymptotic w x r δ := by
  obtain ⟨w, hvw, hw⟩ := SpincBundle.exists_time_eq_zero h hv
  refine ⟨w, hvw, max 2 R + 2, ?_⟩
  obtain ⟨g, hg, hg1, rfl⟩ := hvw
  choose x δ hδ hx hxw using fun k => (Φ k).exists_isAsymptotic
    (one_le_two.trans (le_max_left 2 R)) (fun t y ht => hR k t y ((le_max_right _ _).trans_lt ht))
    hv (hΦ k) hC hg hg1 fun t ht => hw k t ((le_max_left _ _).trans_lt ht)
  obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 fun k => nhdsWithin_le_nhds (s := Ioi 0)
    (eventually_lt_nhds (hδ k))).and self_mem_nhdsWithin).exists
  refine ⟨d, hd0, fun k => ⟨x k, hx k, (hxw k).time_eq_zero, fun j => ?_⟩⟩
  obtain ⟨C, hC⟩ := (hxw k).pathNorm_le j
  refine ⟨|C|, fun s hs => (hC s hs).trans ?_⟩
  have hs0 : 0 ≤ s := by linarith [le_max_left 2 R]
  gcongr
  exacts [le_abs_self C, (hd k).le]

/-! ### Solutions with given limits -/

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Slices near those of a field whose distance is in `L²`. -/
private theorem SpincBundle.End.exists_fieldNorm_lt (e : S.End) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (huv : MemLp (fun x => u x - v x) 2 T.volume) (N : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ s > N, 0 < s ∧
      fieldNorm e.datum.frame 0 (e.slice u (e.sign * s) - e.slice v (e.sign * s)) < ε := by
  have h1 := (e.setIntegral_target (huv.integrable_norm_pow two_ne_zero)).1
  obtain ⟨s, hs, h2⟩ := exists_lt_of_integrableOn h1 (max N 0) (ε := ε ^ 2 / 4) (by positivity)
  obtain ⟨hsN, hs0⟩ := max_lt_iff.1 hs
  refine ⟨s, hsN, hs0, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hmem (y : e.datum.Slice) : (e.sign * s, y) ∈ e.map.source := by
    refine (e.toMetricEnd.mem_source_map (e.sign * s, y)).2 ?_
    have h3 : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
    exact hs0.trans_eq h3.symm
  have h3 : Continuous fun y => ‖u (e.map (e.sign * s, y)) - v (e.map (e.sign * s, y))‖ :=
    (hu.sub hv).continuous_norm.comp (e.map.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) hmem)
  have h4 : e.slice u (e.sign * s) - e.slice v (e.sign * s) =
      e.slice (u + (-1 : ℝ) • v) (e.sign * s) := by
    rw [e.slice_add_smul, neg_one_smul, sub_eq_add_neg]
  rw [h4, fieldNorm_zero_sq]
  have h5 := integral_mono_of_nonneg (μ := frameVolume e.datum.frame)
    (f := fun y => ‖(e.slice (u + (-1 : ℝ) • v) (e.sign * s)).2 y‖ ^ 2 +
      ∑ i, (e.slice (u + (-1 : ℝ) • v) (e.sign * s)).1 y i ^ 2) (ae_of_all _ fun y => by positivity)
    ((integrable_frameVolume e.datum.isLocalFrameOn (h3.fun_pow 2)).const_mul 4)
    (ae_of_all _ fun y => ?_)
  · rw [integral_const_mul] at h5
    linarith
  · have h6 := e.norm_sq_map (u + (-1 : ℝ) • v) (e.sign * s) y
    rw [Pi.add_apply, Pi.smul_apply, neg_one_smul, ← sub_eq_add_neg] at h6
    have h7 := sq_nonneg (e.time (u + (-1 : ℝ) • v) (e.sign * s) y)
    have h8 := sq_nonneg ‖(e.slice (u + (-1 : ℝ) • v) (e.sign * s)).2 y‖
    linarith

/-- Pairs near a pair which is constant far out are bounded. -/
private theorem exists_norm_le_of_isNear {κ : Type*} {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hv : S.pairs.IsSmooth v) (huv : T.IsNear u v)
    {a : ∀ k, (Φ k).datum.CriticalClass} {R : ℝ} (hR : ∀ k, (Φ k).IsConstantAfter v (a k) R) :
    ∃ C, ∀ x, ‖u x‖ ≤ C := by
  obtain ⟨K, hK⟩ := huv.exists_norm_le
  obtain ⟨C, hC⟩ := (h.isCompact_le (max R 0 + 1)).exists_bound_of_continuousOn
    hv.continuous_norm.continuousOn
  suffices hv' : ∀ x, ‖v x‖ ≤ C from ⟨K + C, fun x => by
    simpa using norm_add_le_of_le (hK x) (hv' x)⟩
  intro x
  rcases le_or_gt (τ x) (max R 0 + 1) with hx | hx
  · simpa using hC x hx
  -- far out the pair does not depend on the time
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (show 0 < τ x from
      (add_nonneg (le_max_right R 0) zero_le_one).trans_lt hx)
  obtain ⟨y, -, hy⟩ := hR k
  let t := (Φ k).sign * (max R 0 + 1)
  have ht : (Φ k).sign * t = max R 0 + 1 := by rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have ht' : (t, p.2) ∈ (Φ k).map.source := ((Φ k).toMetricEnd.mem_source_map _).2 (by
    show 0 < (Φ k).sign * t
    exact (add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one).trans_eq ht.symm)
  have hx' : max R 0 + 1 < (Φ k).sign * p.1 := hx.trans_eq (h.apply_map k p hp)
  have h1 := hy p.1 ((le_add_of_le_of_nonneg (le_max_left R 0) zero_le_one).trans_lt hx')
  have h2 := hy t ((lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one).trans_eq ht.symm)
  have h3 := hC ((Φ k).map (t, p.2)) ((h.apply_map k _ ht').trans_le ht.le)
  rw [norm_norm] at h3
  refine ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (((Φ k).norm_sq_map v p.1 p.2).trans
    (Eq.trans ?_ ((Φ k).norm_sq_map v t p.2).symm))).trans_le h3
  rw [h1.1, h1.2, h2.1, h2.2]

/-- **The limits of fields whose difference is in `L²`** are gauge equivalent, also if one of the
fields is transformed. -/
theorem SpincBundle.End.exists_gaugeField_eq (e : S.End) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (huv : MemLp (fun x => v x - u x) 2 T.volume)
    {x₀ x : MonopoleFloer.Field e.datum.Slice} (hx₀ : IsSmoothField x₀) (hx : IsSmoothField x)
    {r₀ δ₀ r δ : ℝ} (hδ₀ : 0 < δ₀) (h₀ : e.IsAsymptotic v x₀ r₀ δ₀) (hδ : 0 < δ) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    (h : e.IsAsymptotic (gauge T g u) x r δ) : ∃ γ ∈ gaugeGroup e.datum.Slice,
      gaugeField e.datum.isLocalFrameOn e.datum.field γ x₀ = x := by
  have he := e.datum.isLocalFrameOn
  have h0 := e.datum.field_ne_zero
  have hdir := contMDiff_direction he e.datum.field e.datum.contMDiff_field h0
  have hs (s : ℝ) : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have hmem {s : ℝ} (h : 0 < s) : e.sign * s ∈ e.times := (e.mem_times _).2 (h.trans_eq (hs s).symm)
  choose s hsN hs0 hs' using fun n : ℕ => e.exists_fieldNorm_lt hv hu huv
    (max n (max r r₀)) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hsn (n : ℕ) : (n : ℝ) < s n ∧ r < s n ∧ r₀ < s n := by simpa using hsN n
  obtain ⟨C, hC⟩ := h.exists_fieldNorm_slice_sub_le (isSmooth_gauge hu hg hg1) hx 0
  obtain ⟨C₀, hC₀⟩ := h₀.exists_fieldNorm_slice_sub_le hv hx₀ 0
  refine exists_gaugeField_eq_of_tendsto e.datum.contMDiff_field h0 hx hx₀ (k := 0)
    (fun n => e.mem_gaugeGroup hg hg1 (hmem (hs0 n))) (squeeze_zero (fun n => Real.sqrt_nonneg _)
      (g := fun n : ℕ => 1 / ((n : ℝ) + 1) + C₀ * Real.exp (-δ₀ * s n) +
        C * Real.exp (-δ * s n)) (fun n => ?_) ?_)
  · have hγ := e.mem_gaugeGroup hg hg1 (hmem (hs0 n))
    have hun := e.isSmoothField_slice hu (hmem (hs0 n))
    have hvn := e.isSmoothField_slice hv (hmem (hs0 n))
    have hwn := e.isSmoothField_slice (isSmooth_gauge hu hg hg1) (hmem (hs0 n))
    have h1 := gaugeField_add_smul (he := he) (u := e.datum.field) (e.slice u (e.sign * s n))
      (x₀ - e.slice u (e.sign * s n)) 1 (g := fun y => g (e.map (e.sign * s n, y)))
    rw [one_smul, one_smul, add_sub_cancel, ← Neck.slice_gauge hg (hmem (hs0 n))] at h1
    rw [h1, add_comm, add_sub_assoc]
    refine (fieldNorm_add_le he 0 (isSmoothField_turnField hdir hγ ⟨hx₀.1.sub hun.1,
      hx₀.2.sub hun.2⟩) ⟨hwn.1.sub hx.1, hwn.2.sub hx.2⟩).trans (add_le_add ?_ ?_)
    · rw [fieldNorm_zero_turnField h0 hγ]
      have h2 := hC₀ (e.sign * s n) (by simpa [hs] using ⟨(hsn n).2.2, hs0 n⟩)
      rw [hs, fieldNorm_sub_comm he hvn hx₀] at h2
      rw [add_comm (1 / _)]
      exact (fieldNorm_sub_le he hx₀ hvn hun 0).trans (add_le_add h2 (hs' n).le)
    · have h2 := hC (e.sign * s n) (by simpa [hs] using ⟨(hsn n).2.1, hs0 n⟩)
      rwa [hs] at h2
  · have h1 : Tendsto s atTop atTop :=
      tendsto_atTop_mono (fun n => (hsn n).1.le) tendsto_natCast_atTop_atTop
    have h2 := Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    have h3 := Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (neg_neg_of_pos hδ₀))
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add (h3.const_mul C₀)).add
      (h2.const_mul C)

/-- **The limits of a field** at the ends are in the classes of its limits. -/
theorem SpincBundle.End.IsAsymptotic.isRepresentedBy {κ : Type*} {Φ : κ → S.End} {k : κ}
    {x : MonopoleFloer.Field (Φ k).datum.Slice} {r δ : ℝ} (h : (Φ k).IsAsymptotic v x r δ)
    (hδ : 0 < δ) (hx : IsSmoothField x) (hv : S.pairs.IsSmooth v)
    {a : ∀ k, (Φ k).datum.CriticalClass} (ha : v ∈ withLimits Φ a) : (a k).IsRepresentedBy x := by
  obtain ⟨v₀, u, R, hv₀, hvu, hu, hc⟩ := ha
  obtain ⟨x₀, hxa, hvx⟩ := hc k
  have hus : S.pairs.IsSmooth u := by
    obtain ⟨g, hg, hg1, rfl⟩ := hvu
    exact isSmooth_gauge hv hg hg1
  obtain ⟨g, hg, hg1, rfl⟩ := (equivalence_isGaugeEquivalent T).symm hvu
  obtain ⟨γ, hγ, rfl⟩ := (Φ k).exists_gaugeField_eq hus hv₀ hu.symm.memLp_two
    hxa.isMonopole.smooth hx one_pos (isAsymptotic_of_eq hvx 1) hδ hg hg1 h
  exact hxa.gaugeField hγ

/-- **Solutions with limits converge exponentially on the ends.** -/
theorem exists_isAsymptotic_of_mem_withLimits [BoundarylessManifold I M] {κ : Type*} [Finite κ]
    {Φ : κ → S.End} {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hΦ : ∀ k, (Φ k).datum.IsRegular) {a : ∀ k, (Φ k).datum.CriticalClass}
    (hv : S.pairs.IsSmooth v) (ha : v ∈ withLimits Φ a) {R : ℝ}
    (hR : ∀ k t y, R < (Φ k).sign * t →
      S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) :
    ∃ w, IsGaugeEquivalent T v w ∧ ∃ r δ, 0 < δ ∧ ∀ k, ∃ x,
      (a k).IsRepresentedBy x ∧ (Φ k).IsAsymptotic w x r δ := by
  obtain ⟨v₀, u, R', hv₀, hvu, hu, hc⟩ := ha
  have hvu' := hvu
  obtain ⟨g, hg, hg1, rfl⟩ := hvu'
  have hus := SpincBundle.isSmooth_gauge hv hg hg1
  obtain ⟨C, hC⟩ := exists_norm_le_of_isNear h hv₀ hu hc
  obtain ⟨w, huw, r, δ, hδ, hw⟩ := exists_isAsymptotic_of_bounded h hΦ hus hC fun k t y ht => by
    rw [(Φ k).equation_add_term_gauge hg hg1 hv, hR k t y ht, map_zero]
  have huw' := (equivalence_isGaugeEquivalent T).symm huw
  refine ⟨w, (equivalence_isGaugeEquivalent T).trans hvu huw, r, δ, hδ, fun k =>
    (hw k).imp fun x hx => ⟨hx.2.isRepresentedBy hδ hx.1.smooth ?_ ⟨v₀, _, R', hv₀, huw', hu, hc⟩,
      hx.2⟩⟩
  obtain ⟨g', hg', hg1', rfl⟩ := huw
  exact SpincBundle.isSmooth_gauge hus hg' hg1'

/-- **The limits of a solution are unique.** -/
theorem eq_of_mem_withLimits [BoundarylessManifold I M] {κ : Type*} [Finite κ] {Φ : κ → S.End}
    {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hΦ : ∀ k, (Φ k).datum.IsRegular)
    {a a' : ∀ k, (Φ k).datum.CriticalClass} (hv : S.pairs.IsSmooth v) (ha : v ∈ withLimits Φ a)
    (ha' : v ∈ withLimits Φ a') {R : ℝ} (hR : ∀ k t y, R < (Φ k).sign * t →
      S.equation v ((Φ k).map (t, y)) + (Φ k).term 1 v ((Φ k).map (t, y)) = 0) : a = a' := by
  obtain ⟨w, hvw, r, δ, hδ, hw⟩ := exists_isAsymptotic_of_mem_withLimits h hΦ hv ha hR
  obtain ⟨v₀, u, R', hv₀, hvu, hu, hc⟩ := ha'
  have hwu := (equivalence_isGaugeEquivalent T).trans
    ((equivalence_isGaugeEquivalent T).symm hvw) hvu
  obtain ⟨g, hg, hg1, rfl⟩ := hvw
  funext k
  obtain ⟨x, hx, hxw⟩ := hw k
  exact hx.eq (hxw.isRepresentedBy hδ hx.isMonopole.smooth (SpincBundle.isSmooth_gauge hv hg hg1)
    ⟨v₀, u, R', hv₀, hwu, hu, hc⟩)

end FurtherProofs.MonopoleKnot
