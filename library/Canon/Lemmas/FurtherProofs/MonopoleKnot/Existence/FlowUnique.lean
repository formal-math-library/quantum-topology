/-
A flow line of monopoles is determined by its value at one time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Path
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Flow lines are determined by their value at one time

The gradient of the Chern-Simons-Dirac functional is a symmetric operator of first order plus terms
of order zero, and tame perturbations are Lipschitz along smooth paths.  So two flow lines which
agree at one time are equal.

## Main results

* `FurtherProofs.MonopoleKnot.eq_of_flow`: flow lines with one common value are equal.
* `FurtherProofs.MonopoleKnot.IsFlowLine.eq_of_gradient_eq_zero`: a flow line through a critical
  point is constant.
* `FurtherProofs.MonopoleKnot.IsFlowLine.eq_of_eq_gaugeField`: other flow lines never come back to
  a gauge class.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter Metric

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The gradient is affine up to its quadratic part. -/
theorem gradient_add {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    gradient he u (fun _ => 0) (x + h) + gradient he u (fun _ => 0) 0 + quadraticPart he u x +
      quadraticPart he u h =
        gradient he u (fun _ => 0) x + gradient he u (fun _ => 0) h +
          quadraticPart he u (x + h) := by
  have h1 : ∀ i y, frameDeriv e i (x.2 + h.2) y = frameDeriv e i x.2 y + frameDeriv e i h.2 y :=
    fun i y => frameDeriv_fun_add e i (hx.2.mdifferentiableAt (by simp))
      (hh.2.mdifferentiableAt (by simp))
  have h2 : ∀ i j y, frameDeriv e i (fun y => x.1 y j + h.1 y j) y =
      frameDeriv e i (fun y => x.1 y j) y + frameDeriv e i (fun y => h.1 y j) y := fun i j y =>
    frameDeriv_fun_add e i ((contMDiff_pi_space.1 hx.1 j).mdifferentiableAt (by simp))
      ((contMDiff_pi_space.1 hh.1 j).mdifferentiableAt (by simp))
  have h3 : ∀ i y, frameDeriv e i (0 : Y → ℍ[ℝ]) y = 0 := fun i y =>
    DFunLike.congr_fun (mfderiv_const (c := (0 : ℍ[ℝ]))) (e i y)
  have h4 : ∀ i y, frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := fun i y =>
    DFunLike.congr_fun (mfderiv_const (c := (0 : ℝ))) (e i y)
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [gradient, im_quadratic_eq_cliffordCLM, starCurvature, curvature, h2, h4,
      quadraticPart, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
      Pi.add_apply, Pi.zero_apply, add_mul, map_add, _root_.add_apply, Fin.sum_univ_three,
      map_zero, _root_.zero_apply]
    ring
  · simp only [gradient, diracOperator, dirac, clifford, spinorDeriv, h1, h3, quadraticPart,
      Prod.fst_add, Prod.snd_add, Prod.snd_zero, Prod.fst_zero, Pi.add_apply,
      Pi.zero_apply, add_mul, mul_add, mul_sub, mul_smul_comm, Fin.sum_univ_three, zero_mul,
      mul_zero, smul_zero]
    module

/-- The derivative of the gradient at zero is its linear part. -/
theorem fieldDerivative_gradient_zero {h : MonopoleFloer.Field Y} (hh : IsSmoothField h) :
    fieldDerivative (gradient he u fun _ => 0) ![h] 0 =
      gradient he u (fun _ => 0) h - gradient he u (fun _ => 0) 0 - quadraticPart he u h := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b c : V),
      deriv (fun s : ℝ => a + s • b + s ^ 2 • c) 0 = b := fun a b c => by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const c)
    exact h1.deriv.trans (by simp)
  have h1 := fun s : ℝ => gradient_add_smul he u h0 hh s
  rw [zero_add] at h1
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine Eq.trans ?_ (key ((gradient he u (fun _ => 0) 0).1 y) _ ((quadraticPart he u h).1 y))
    exact congrArg (deriv · 0) (funext fun s => congrFun (congrArg Prod.fst (h1 s)) y)
  · refine Eq.trans ?_ (key ((gradient he u (fun _ => 0) 0).2 y) _ ((quadraticPart he u h).2 y))
    exact congrArg (deriv · 0) (funext fun s => congrFun (congrArg Prod.snd (h1 s)) y)

/-- The difference of two values of the gradient. -/
theorem gradient_sub {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') :
    gradient he u (fun _ => 0) x - gradient he u (fun _ => 0) x' =
      fieldDerivative (gradient he u fun _ => 0) ![x - x'] 0 +
        (quadraticPart he u x - quadraticPart he u x') := by
  have hw : IsSmoothField (x - x') := ⟨hx.1.sub hx'.1, hx.2.sub hx'.2⟩
  have h := gradient_add (he := he) (u := u) hx' hw
  rw [add_sub_cancel] at h
  rw [fieldDerivative_gradient_zero hw]
  refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h))
  abel

/-- The quadratic part of the gradient at a point as a function of the values. -/
def quadraticValue (v : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ]) : (Fin 3 → ℝ) × ℍ[ℝ] :=
  (fun k => cliffordCLM k v.2.2 (v.2.2 * imQCLM v.1),
    ∑ i, (v.2.1 i / 2) • (imQ (Pi.single i 1) * (v.2.2 * imQCLM v.1)))

theorem contDiff_quadraticValue : ContDiff ℝ 1 quadraticValue := by
  unfold quadraticValue
  fun_prop

/-- The quadratic part of the gradient is Lipschitz on bounded sets. -/
theorem exists_quadraticValue_sub_le (R : ℝ) : ∃ C : ℝ, ∀ n a a' φ φ',
    ‖n‖ ≤ R → ‖a‖ ≤ R → ‖a'‖ ≤ R → ‖φ‖ ≤ R → ‖φ'‖ ≤ R →
      ‖(quadraticValue (n, a, φ) - quadraticValue (n, a', φ')).2‖ ^ 2 +
        ∑ i, (quadraticValue (n, a, φ) - quadraticValue (n, a', φ')).1 i ^ 2 ≤
          C * (‖φ - φ'‖ ^ 2 + ∑ i, (a i - a' i) ^ 2) := by
  obtain ⟨K, hK⟩ := contDiff_quadraticValue.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨4 * K ^ 2, fun n a a' φ φ' hn ha ha' hφ hφ' => ?_⟩
  have h1 := hK.norm_sub_le (x := (n, a, φ)) (y := (n, a', φ'))
    (by simp [Prod.norm_def, *]) (by simp [Prod.norm_def, *])
  set Δ := quadraticValue (n, a, φ) - quadraticValue (n, a', φ')
  have h2 : ∀ i, Δ.1 i ^ 2 ≤ ‖Δ‖ ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm Δ.1 i).trans (norm_fst_le Δ)) 2
  have h3 : ‖Δ.2‖ ^ 2 ≤ ‖Δ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le Δ) 2
  have h4 : ‖((n, a, φ) - (n, a', φ') : (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ])‖ ^ 2 ≤
      ‖φ - φ'‖ ^ 2 + ∑ i, (a i - a' i) ^ 2 := by
    have h0 : 0 ≤ ∑ i, (a i - a' i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hq := sq_nonneg ‖φ - φ'‖
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2
      ⟨?_, ?_⟩⟩) 2).trans_eq (Real.sq_sqrt (add_nonneg hq h0))
    · simp
    · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
      exact (Finset.single_le_sum (f := fun i => (a i - a' i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left hq)
    · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right h0)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (K : ℝ))
  have h7 := h2 0
  have h8 := h2 1
  have h9 := h2 2
  rw [Fin.sum_univ_three (fun i => Δ.1 i ^ 2)]
  linarith

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
omit [T2Space Y] in
/-- **The quadratic part of the gradient is Lipschitz along smooth paths**, with one constant for a
short time. -/
theorem exists_fieldNorm_quadraticPart_sub_le {z z' : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hz' : IsSmoothFamily z') (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, fieldNorm e 0 (quadraticPart he u (z s) - quadraticPart he u (z' s)) ^ 2 ≤
      C * fieldNorm e 0 (z s - z' s) ^ 2 := by
  have hb : ∀ {V : Type} [NormedAddCommGroup V] {f : ℝ × Y → V}, Continuous f →
      ∃ R : ℝ, ∀ s ∈ Icc (t - 1) (t + 1), ∀ y, ‖f (s, y)‖ ≤ R := fun hf =>
    ((isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hf.continuousOn).imp
      fun R hR s hs y => hR _ ⟨hs, mem_univ y⟩
  obtain ⟨R₁, h1⟩ := hb ((contMDiff_direction he u hu hu0).continuous.comp continuous_snd)
  obtain ⟨R₂, h2⟩ := hb hz.1.continuous
  obtain ⟨R₃, h3⟩ := hb hz.2.continuous
  obtain ⟨R₄, h4⟩ := hb hz'.1.continuous
  obtain ⟨R₅, h5⟩ := hb hz'.2.continuous
  obtain ⟨C, hC⟩ := exists_quadraticValue_sub_le (max R₁ (max (max R₂ R₃) (max R₄ R₅)))
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs
  have hN : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) (frameVolume e) := fun hx =>
    integrable_frameVolume he ((hx.2.continuous.norm.fun_pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  have hzs := isSmoothField_slice hz s
  have hz's := isSmoothField_slice hz' s
  have hQ := isSmoothField_quadraticPart he u hu hu0 hzs
  have hQ' := isSmoothField_quadraticPart he u hu hu0 hz's
  rw [fieldNorm_zero_sq, fieldNorm_zero_sq, ← integral_const_mul]
  refine integral_mono (hN ⟨hQ.1.sub hQ'.1, hQ.2.sub hQ'.2⟩)
    ((hN ⟨hzs.1.sub hz's.1, hzs.2.sub hz's.2⟩).const_mul C) fun y => ?_
  exact hC (direction he u y) ((z s).1 y) ((z' s).1 y) ((z s).2 y) ((z' s).2 y)
    ((h1 s hs y).trans (le_max_left _ _))
    ((h2 s hs y).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    ((h4 s hs y).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    ((h3 s hs y).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    ((h5 s hs y).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

include hu hu0 in
/-- **A flow line is determined by its value at one time.** -/
theorem eq_of_flow (hq : IsTame he u q) {z z' : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hz' : IsSmoothFamily z') (h : ∀ t, timeDeriv 1 z t = -gradient he u q (z t))
    (h' : ∀ t, timeDeriv 1 z' t = -gradient he u q (z' t)) {t₀ : ℝ} (h0 : z t₀ = z' t₀) :
    z = z' := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have h0s : IsSmoothMap fun _ : MonopoleFloer.Field Y => (0 : MonopoleFloer.Field Y) :=
    fun n z _ => isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩
  have hgs := isSmoothMap_gradient (contMDiff_direction he u hu hu0) h0s
  have h00 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  -- the difference and its image under the linear part of the gradient
  set A : MonopoleFloer.Field Y → MonopoleFloer.Field Y := fun h =>
    fieldDerivative (gradient he u fun _ => 0) ![h] 0 with hA
  set w : ℝ → MonopoleFloer.Field Y := fun t => z t - z' t with hwdef
  have hw : IsSmoothFamily w := ⟨hz.1.sub hz'.1, hz.2.sub hz'.2⟩
  have hw' : IsSmoothFamily (timeDeriv 1 w) := isSmoothFamily_timeDeriv hw 1
  set D : ℝ → MonopoleFloer.Field Y := fun t => A (w t) with hDdef
  have hD : IsSmoothFamily D := by
    convert isSmoothFamily_slicewiseDerivative hgs hw (isSmoothFamily_const (P := ℝ) h00) using 1
    funext t
    simp only [slicewiseDerivative, hDdef, hA]
    congr 1
    funext i
    simp
  have hsym : ∀ {a b : MonopoleFloer.Field Y}, IsSmoothField a → IsSmoothField b →
      fieldInner e (A a) b = fieldInner e (A b) a := fun ha hb =>
    (isGradientOf_chernSimonsDirac he u hu hu0).fieldInner_fieldDerivative he hgs h00 ha hb
  have hcomm : ∀ x x' : MonopoleFloer.Field Y, fieldInner e x x' = fieldInner e x' x :=
    fun x x' => by simp only [fieldInner, real_inner_comm, mul_comm]
  -- in a space of square integrable functions
  set ι : (Fin 3 → ℝ) × ℍ[ℝ] → WithLp 2 (ℍ[ℝ] × EuclideanSpace ℝ (Fin 3)) := fun v =>
    WithLp.toLp 2 (v.2, WithLp.toLp 2 ((1 / 2 : ℝ) • v.1)) with hι
  have hιc : Continuous ι := by fun_prop
  have hL : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v → ∀ t,
      MemLp (fun y => ι ((v t).1 y, (v t).2 y)) 2 (frameVolume e) := fun hv t =>
    (hιc.comp ((isSmoothField_slice hv t).1.continuous.prodMk
      (isSmoothField_slice hv t).2.continuous)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hin : ∀ {v v' : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (hv' : IsSmoothFamily v')
      (t : ℝ), ⟪(hL hv t).toLp, (hL hv' t).toLp⟫ = fieldInner e (v t) (v' t) := fun hv hv' t => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL hv t).coeFn_toLp, (hL hv' t).coeFn_toLp] with y h2 h3
    rw [h2, h3]
    simp only [hι, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hsq : ∀ {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v) (t : ℝ),
      ‖(hL hv t).toLp‖ ^ 2 = fieldInner e (v t) (v t) := fun hv t => by
    rw [← real_inner_self_eq_norm_sq, hin hv hv]
  refine funext fun t => ?_
  have key := InstantonKnot.eq_zero_of_norm_add_le (u := fun t => (hL hw t).toLp)
    (u' := fun t => (hL hw' t).toLp) (w := fun t => (hL hD t).toLp) ordConnected_univ
    (fun t _ => ?_) (fun t _ => ?_) (fun t _ => ?_) (mem_univ t₀) ?_ (mem_univ t)
  · have h1 := hsq hw t
    rw [key, norm_zero, zero_pow two_ne_zero] at h1
    exact sub_eq_zero.1 (eq_zero_of_fieldInner_self he (isSmoothField_slice hw t) h1.symm)
  · simp only [hsq hw, hin hw hw']
    refine (hasDerivAt_fieldInner_path he hw hw t).congr_deriv ?_
    rw [hcomm, two_mul]
  · simp only [hin hw hD, hin hw' hD]
    have hc : ∀ {v : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily v →
        IsSmoothFamily fun _ : ℝ => v t := fun hv =>
      isSmoothFamily_const (isSmoothField_slice hv t)
    have h1 : IsSmoothFamily fun s => w s - w t := ⟨hw.1.sub (hc hw).1, hw.2.sub (hc hw).2⟩
    have h2 : IsSmoothFamily fun s => D s + D t := ⟨hD.1.add (hc hD).1, hD.2.add (hc hD).2⟩
    have h3 : ∀ s, fieldInner e (w s) (D s) =
        fieldInner e (w t) (D t) + fieldInner e (w s - w t) (D s + D t) := fun s => by
      have hws := isSmoothField_slice hw s
      have hwt := isSmoothField_slice hw t
      have hDs := isSmoothField_slice hD s
      have hDt := isSmoothField_slice hD t
      have h4 := hsym hws hwt
      rw [fieldInner_sub_left he hws hwt (isSmoothField_slice h2 s), hcomm (w s) (D s + D t),
        hcomm (w t) (D s + D t), fieldInner_add_left he hDs hDt hws,
        fieldInner_add_left he hDs hDt hwt, hcomm (w s), hcomm (w t)]
      linarith
    have h4 : timeDeriv 1 (fun s => w s - w t) t = timeDeriv 1 w t := by
      simp only [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_sub_const _) (funext fun y => deriv_sub_const _)
    have h5 := (hasDerivAt_fieldInner_path he h1 h2 t).const_add (fieldInner e (w t) (D t))
    refine (h5.congr_of_eventuallyEq (Eventually.of_forall h3)).congr_deriv ?_
    have hDt := isSmoothField_slice hD t
    rw [h4, sub_self, hcomm (timeDeriv 1 w t),
      fieldInner_add_left he hDt hDt (isSmoothField_slice hw' t), hcomm (timeDeriv 1 w t)]
    simp [fieldInner]
    ring
  · obtain ⟨C₁, h1⟩ := exists_fieldNorm_sub_le hq hz hz' t
    obtain ⟨C₂, h2⟩ := exists_fieldNorm_quadraticPart_sub_le (he := he) hu hu0 hz hz' t
    refine ⟨√(8 * (|C₁| + |C₂|)), ?_⟩
    filter_upwards [h1, h2] with r h1 h2
    have hR : IsSmoothFamily (timeDeriv 1 w + D) := ⟨hw'.1.add hD.1, hw'.2.add hD.2⟩
    have h3 : (hL hw' r).toLp + (hL hD r).toLp = (hL hR r).toLp := by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun y => ?_)
      simp only [hι, Pi.add_apply, Prod.fst_add, Prod.snd_add, smul_add]
      rfl
    have hzr := isSmoothField_slice hz r
    have hz'r := isSmoothField_slice hz' r
    set P := quadraticPart he u (z r) - quadraticPart he u (z' r)
    set R := q (z r) - q (z' r) with hRd
    have h4 : (timeDeriv 1 w + D) r = -(P + R) := by
      have h5 : timeDeriv 1 w r = timeDeriv 1 z r - timeDeriv 1 z' r := by
        have h6 := hasDerivAt_timeDeriv hz r
        have h7 := hasDerivAt_timeDeriv hz' r
        rw [timeDeriv_one]
        exact Prod.ext (funext fun y => ((h6 y).1.sub (h7 y).1).deriv)
          (funext fun y => ((h6 y).2.sub (h7 y).2).deriv)
      have h6 : gradient he u (fun _ => 0) (z r) - gradient he u (fun _ => 0) (z' r) = D r + P :=
        gradient_sub hzr hz'r
      have h8 : D r = _ := eq_sub_iff_add_eq.2 h6.symm
      rw [Pi.add_apply, h8, h5, h, h', gradient_eq_add he u q, gradient_eq_add he u q (z' r), hRd]
      abel
    have hP : IsSmoothField P :=
      have h5 := isSmoothField_quadraticPart he u hu hu0 hzr
      have h6 := isSmoothField_quadraticPart he u hu hu0 hz'r
      ⟨h5.1.sub h6.1, h5.2.sub h6.2⟩
    have hRs : IsSmoothField R :=
      have h5 := isSmoothField_apply hq.smooth hzr
      have h6 := isSmoothField_apply hq.smooth hz'r
      ⟨h5.1.sub h6.1, h5.2.sub h6.2⟩
    have hPR : IsSmoothField (P + R) := ⟨hP.1.add hRs.1, hP.2.add hRs.2⟩
    have h5 := fieldNorm_zero_sq_le he hPR hRs
    rw [add_sub_cancel_right] at h5
    have h6 : fieldInner e (-(P + R)) (-(P + R)) ≤ fieldNorm e 0 (P + R) ^ 2 := by
      rw [fieldNorm_zero_sq, fieldInner]
      refine integral_mono (integrable_frameVolume he ?_) (integrable_frameVolume he
        ((hPR.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp hPR.1.continuous).pow 2))) fun y => ?_
      · exact continuous_fieldInner ⟨hPR.1.neg, hPR.2.neg⟩ ⟨hPR.1.neg, hPR.2.neg⟩
      · have h8 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((P + R).1 y i)
        simp only [Prod.snd_neg, Prod.fst_neg, Pi.neg_apply, inner_neg_neg, ← sq, neg_sq,
          real_inner_self_eq_norm_sq]
        linarith
    have h7 := fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hw r)
    rw [h3]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hsq hR, hsq hw, h4]
    have h8 : (C₁ + C₂) * fieldNorm e 0 (w r) ^ 2 ≤
        (|C₁| + |C₂|) * (4 * fieldInner e (w r) (w r)) :=
      mul_le_mul (add_le_add (le_abs_self _) (le_abs_self _)) h7 (sq_nonneg _) (by positivity)
    linarith
  · have h1 : w t₀ = 0 := sub_eq_zero.2 h0
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hsq hw, h1]
    simp [fieldInner]

variable (hq : IsTame he u q) {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

include hu hu0 hq in
/-- A flow line through a critical point is constant. -/
theorem IsFlowLine.eq_of_gradient_eq_zero (hz : IsFlowLine he u q x y z) {t₀ : ℝ}
    (h : gradient he u q (z t₀) = 0) (t : ℝ) : z t = x := by
  have h1 : z = fun _ => z t₀ := eq_of_flow hu hu0 hq hz.smooth
    (isSmoothFamily_const (isSmoothField_slice hz.smooth t₀)) hz.flow (fun t => by
      rw [h, timeDeriv_one, neg_zero]
      exact Prod.ext (funext fun _ => deriv_const _ _) (funext fun _ => deriv_const _ _)) rfl
  have h2 := hz.tendsto_atBot
  rw [h1] at h2 ⊢
  exact Prod.ext (funext fun p => tendsto_nhds_unique tendsto_const_nhds
    (tendsto_of_tendsSmoothly h2.1 p)) (funext fun p => tendsto_nhds_unique tendsto_const_nhds
      (tendsto_of_tendsSmoothly h2.2 p))

/-- A periodic function with a limit is constant. -/
theorem eq_of_periodic_of_tendsto {f : ℝ → ℝ} {a L : ℝ} (hf : Function.Periodic f a)
    (ha : a ≠ 0) (h : Tendsto f atBot (𝓝 L)) (t : ℝ) : f t = L := by
  wlog hpos : 0 < a
  · exact this hf.neg (neg_ne_zero.2 ha) h t (neg_pos.2 ((not_lt.1 hpos).lt_of_ne ha))
  have h1 : Tendsto (fun n : ℕ => t - n * a) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
  refine tendsto_nhds_unique (tendsto_const_nhds (x := f t)) ((h.comp h1).congr fun n => ?_)
  exact hf.sub_nat_mul_eq n

include hu hu0 hq in
/-- A flow line that is not constant does not come back to a gauge class. -/
theorem IsFlowLine.eq_of_eq_gaugeField (hz : IsFlowLine he u q x y z) (h : z 0 ≠ x) {s t : ℝ}
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hst : z s = gaugeField he u g (z t)) : s = t := by
  by_contra hne
  have hn := contMDiff_direction he u hu hu0
  -- the gauge transforms of the flow line, moved in time
  obtain ⟨hc1, hc2⟩ := isSmoothField_gaugeField hn hg
    (x := ((0, 1) : MonopoleFloer.Field Y)) ⟨contMDiff_const, contMDiff_const⟩
  set c := gaugeField he u g ((0, 1) : MonopoleFloer.Field Y) with hc
  have hmul : ∀ (h : MonopoleFloer.Field Y), turnField he u g h = (h.1, h.2 * c.2) := fun h =>
    Prod.ext rfl (funext fun p => by simp [turnField, hc, gaugeField, spinorSMul, mul_sub])
  have hadd : ∀ x : MonopoleFloer.Field Y, gaugeField he u g x = (x.1 + c.1, x.2 * c.2) := fun x =>
    Prod.ext (funext fun p => funext fun k => by simp [hc, gaugeField, sub_eq_add_neg])
      (funext fun p => by simp [hc, gaugeField, spinorSMul, mul_sub])
  set a := s - t with ha
  have hsh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 - a, p.2) :=
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hz' : IsSmoothFamily fun r => gaugeField he u g (z (r - a)) := by
    simp only [hadd]
    exact ⟨(hz.smooth.1.comp hsh).add (hc1.comp contMDiff_snd),
      contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hz.smooth.2.comp hsh)
        (hc2.comp contMDiff_snd)⟩
  have h1 : z = fun r => gaugeField he u g (z (r - a)) := by
    refine eq_of_flow hu hu0 hq hz.smooth hz' hz.flow (fun r => ?_) (t₀ := s) (by simp [ha, hst])
    rw [gradient_gaugeField hq hu0 hn hg (isSmoothField_slice hz.smooth (r - a)), hmul]
    have h2 := hz.flow (r - a)
    have h3 := fun p => hasDerivAt_timeDeriv hz.smooth (r - a) p
    rw [timeDeriv_one]
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp only [hadd]
      refine (((h3 p).1.comp_sub_const r a).add_const (c.1 p)).deriv.trans ?_
      rw [h2]
      rfl
    · simp only [hadd]
      refine (((h3 p).2.comp_sub_const r a).mul_const (c.2 p)).deriv.trans ?_
      rw [h2]
      simp
  -- the distances to the limit are periodic
  have h2 : ∀ r, z (r + a) = ((z r).1 + c.1, (z r).2 * c.2) := fun r => by
    rw [← hadd]
    exact (congrFun h1 (r + a)).trans (by rw [add_sub_cancel_right])
  have h3 : Tendsto (fun r => r + a) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  have h4 := fun p => tendsto_of_tendsSmoothly hz.tendsto_atBot.1 p
  have h5 := fun p => tendsto_of_tendsSmoothly hz.tendsto_atBot.2 p
  have ha0 : a ≠ 0 := sub_ne_zero.2 hne
  refine h (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
  · have h6 : x.1 p = x.1 p + c.1 p := tendsto_nhds_unique ((h4 p).comp h3)
      (((h4 p).add_const (c.1 p)).congr fun r => by simp [h2])
    have h7 : Function.Periodic (fun r => ‖(z r).1 p - x.1 p‖) a := fun r => by
      simp [h2, left_eq_add.1 h6]
    exact sub_eq_zero.1 (norm_eq_zero.1 (eq_of_periodic_of_tendsto h7 ha0
      (tendsto_iff_norm_sub_tendsto_zero.1 (h4 p)) 0))
  · have h6 : x.2 p = x.2 p * c.2 p := tendsto_nhds_unique ((h5 p).comp h3)
      (((h5 p).mul_const (c.2 p)).congr fun r => by simp [h2])
    have h8 : ‖c.2 p‖ = 1 := (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 p)) (hg.2 p)
      1).trans norm_one
    have h7 : Function.Periodic (fun r => ‖(z r).2 p - x.2 p‖) a := fun r => by
      simp only [h2, Pi.mul_apply]
      nth_rw 1 [h6]
      rw [← sub_mul, norm_mul, h8, mul_one]
    exact sub_eq_zero.1 (norm_eq_zero.1 (eq_of_periodic_of_tendsto h7 ha0
      (tendsto_iff_norm_sub_tendsto_zero.1 (h5 p)) 0))

end FurtherProofs.MonopoleKnot
