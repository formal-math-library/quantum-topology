/-
Holomorphic curves in small coordinates, near regular and critical points.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Curves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.SurfaceBoxes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes
import Canon.Lemmas.FloerApplications.Taubes.Surface.Coordinates

/-!
# Holomorphic curves in small coordinates

In the logarithm of a chart at a critical point the derivative of a holomorphic curve has nearly
constant size, which is small near the point.  The same holds in charts at the other points.

## Main definitions

* `FarFloer.Taubes.IsCurveBox ι v K l κ`: in the coordinate `κ` the derivative has the size `l`.
* `FarFloer.Taubes.IsRelativelySmall ι v η D`: the derivative of `D` is small compared with that of
  the curve.

## Main results

* `FarFloer.Taubes.exists_chartDeriv`: the derivative in a chart.
* `FarFloer.Taubes.exists_isCurveBox`: small coordinates near each point.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

omit [IsManifold (𝓡 3) ∞ M] in
theorem ambientVector_injective (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (x : M) :
    Function.Injective (ambientVector ι x) :=
  Function.injective_id.prodMap (hι2 x)

/-- Injective linear maps are bounded below, also nearby. -/
theorem exists_eventually_le_norm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : W →L[ℝ] V}
    (hL : Function.Injective L) :
    ∃ K, ∀ᶠ L' : W →L[ℝ] V in 𝓝 L, ∀ b, ‖b‖ ≤ K * ‖L' b‖ := by
  obtain ⟨K, hK, h⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK0 : (0 : ℝ) < K := hK
  refine ⟨2 * K, ?_⟩
  filter_upwards [ball_mem_nhds L (by positivity : 0 < 1 / (2 * (K : ℝ)))] with L' hL' b
  have h1 : ‖b‖ ≤ K * ‖L b‖ := by simpa using h.le_mul_dist b 0
  have h2 : ‖L b‖ ≤ ‖L' b‖ + 1 / (2 * K) * ‖b‖ := by
    have h3 := ContinuousLinearMap.le_of_opNorm_le _ (mem_ball_iff_norm.1 hL').le b
    rw [sub_apply] at h3
    have h4 := norm_sub_le (L' b) (L' b - L b)
    rw [sub_sub_cancel] at h4
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
  have h4 : K * (‖L' b‖ + 1 / (2 * K) * ‖b‖) = K * ‖L' b‖ + ‖b‖ / 2 := by field_simp
  linarith

/-- **The derivative of a curve in a chart.** -/
theorem exists_chartDeriv (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
    (hv : v.IsCurve α J.1) {z₀ : v.Domain} (hz : z₀ ∈ v.interior) :
    ∃ (m : ℕ) (T : ℂ → ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)) (K ε : ℝ), 0 < ε ∧
      (m = 0 ↔ z₀ ∈ immersedPart v) ∧ ∀ y ∈ ball (chartAt ℂ z₀ z₀) ε,
        y ∈ (chartAt ℂ z₀).target ∧ (chartAt ℂ z₀).symm y ∈ v.interior ∧
        HasFDerivAt (fun y => ambientCurve ι v ((chartAt ℂ z₀).symm y))
          ((T y).comp (((y - chartAt ℂ z₀ z₀) ^ m) • ContinuousLinearMap.id ℝ ℂ)) y ∧
        ‖T y‖ ≤ K ∧ (∀ b, ‖b‖ ≤ K * ‖T y b‖) ∧
        ∀ y' ∈ ball (chartAt ℂ z₀ z₀) ε, ‖T y - T y'‖ ≤ K * ‖y - y'‖ := by
  obtain ⟨t, U, m, hU, hzU, ht, htU⟩ := exists_curveDeriv_eq hα hv hz
  obtain ⟨-, hT2, -, hman, hvs, -⟩ := hv
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  set φ := chartAt ℂ z₀
  set p := φ z₀
  have hzs := mem_chart_source ℂ z₀
  have hpt : p ∈ φ.target := φ.map_source hzs
  have hφp : φ.symm p = z₀ := φ.left_inv hzs
  let T₁ (z : v.Domain) := ambientVector ι (v.map z).2 (t z)
  let T₂ (z : v.Domain) := ambientVector ι (v.map z).2 (complexStructure α J.1 (v.map z).2 (t z))
  let T (y : ℂ) : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
    (ambientVector ι (v.map (φ.symm y)).2).comp
      (complexLine α J.1 (v.map (φ.symm y)).2 (t (φ.symm y)))
  have hT : ContDiffAt ℝ ∞ T p := by
    have h1 {f : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)}
        (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f U) :
        ContDiffAt ℝ ∞ (fun y => f (φ.symm y)) p := by
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f (φ.symm p) :=
        hf.contMDiffAt (by rw [hφp]; exact hU.mem_nhds hzU)
      exact (h2.comp p ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := z₀)).contMDiffAt
        (φ.open_target.mem_nhds hpt))).contDiffAt
    have h2 := (contDiffAt_const (c := reCLM)).smulRight (h1 (ht.contMDiffOn_ambientVector hι))
    have h3 := (contDiffAt_const (c := imCLM)).smulRight
      (h1 ((ht.complexStructure hα J.2 hU).contMDiffOn_ambientVector hι))
    refine (h2.add h3).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun c => ?_
    simp [T, complexLine]
  have hline {z : v.Domain} (hz : t z ≠ 0) :
      Function.Injective (complexLine α J.1 (v.map z).2 (t z)) := fun c c' h => by
    have h1 (c : ℂ) : quotientMap α J.1 (v.map z).2 (t z)
        (complexLine α J.1 (v.map z).2 (t z) c) = c := by
      rw [quotientMap_complexLine hα J.2, quotientMap_self hα J.2 _ hz, mul_one]
    rw [← h1 c, h, h1]
  have hTp : Function.Injective (T p) :=
    (ambientVector_injective hι2 _).comp (hline (by rw [hφp]; exact (htU z₀ hzU).1))
  obtain ⟨K₁, h1⟩ := exists_eventually_le_norm hTp
  obtain ⟨K₂, s, hs, h2⟩ := (hT.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have h3 := hT.continuousAt.norm.eventually_lt_const (lt_add_one ‖T p‖)
  have h4 : ∀ᶠ y in 𝓝 p, φ.symm y ∈ U ∩ v.interior :=
    (φ.continuousAt_symm hpt).eventually ((hU.inter isOpen_punctured).eventually_mem (by
      rw [hφp]; exact ⟨hzU, hz⟩))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff_ball.1 ((hT.continuousAt.eventually h1).and
    ((eventually_mem_nhds_iff.2 hs).and (h3.and (h4.and (φ.open_target.eventually_mem hpt)))))
  refine ⟨m, T, max (max K₁ K₂) (‖T p‖ + 1), ε, hε, ⟨fun hm => ⟨hz, ?_⟩, fun h => ?_⟩,
    fun y hy => ?_⟩
  · have h6 : ⇑(curveDeriv v z₀) = fun a => complexLine α J.1 (v.map z₀).2 (t z₀)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z₀) a) := by
      ext1 a
      rw [(htU z₀ hzU).2, hm, pow_zero, one_mul]
    rw [h6]
    exact (hline (htU z₀ hzU).1).comp
      ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) z₀).mfderiv_injective hzs)
  · by_contra hm
    refine one_ne_zero (h.2 (a₁ := (1 : ℂ)) (a₂ := 0) ?_)
    rw [(htU z₀ hzU).2, (htU z₀ hzU).2, sub_self, zero_pow hm, zero_mul, zero_mul]
  · obtain ⟨h6, h7, h8, h9, h10⟩ := h5 y hy
    refine ⟨h10, h9.2, ?_, h8.le.trans (le_max_right _ _), fun b => (h6 b).trans ?_,
      fun y' hy' => ?_⟩
    · have h11 := hasMFDerivAt_ambientCurve hι ((hvs.contMDiffAt (isOpen_punctured.mem_nhds
        h9.2)).mdifferentiableAt (by simp))
      have h12 := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) z₀).symm
      have h13 := (h11.comp y (h12.mdifferentiableAt h10).hasMFDerivAt).hasFDerivAt
      refine h13.congr_fderiv (ContinuousLinearMap.ext fun b => ?_)
      have h14 := DFunLike.congr_fun
        ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) z₀).comp_symm_deriv h10) b
      refine congrArg (ambientVector ι _) (((htU _ h9.1).2 _).trans (congrArg _ ?_))
      rw [φ.right_inv h10]
      exact congrArg _ h14
    · gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)
    · refine (h2.norm_sub_le (mem_of_mem_nhds h7) (mem_of_mem_nhds (h5 y' hy').2.1)).trans ?_
      gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)

theorem norm_exp_pow_le (n : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : ‖exp ξ ^ n‖ ≤ Real.exp n := by
  rw [← exp_nat_mul, norm_exp]
  gcongr
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_natCast]
  exact mul_le_of_le_one_right n.cast_nonneg hξ

/-- Powers of the exponential function are Lipschitz on the unit disc. -/
theorem norm_exp_pow_sub_le (n : ℕ) {ξ ξ' : ℂ} (hξ : ‖ξ‖ ≤ 1) (hξ' : ‖ξ'‖ ≤ 1) :
    ‖exp ξ ^ n - exp ξ' ^ n‖ ≤ n * Real.exp n * ‖ξ - ξ'‖ := by
  refine (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ξ => exp ξ ^ n) (f' := fun ξ => n * exp (n * ξ)) (fun x _ => ?_) (fun x hx => ?_)
    (mem_closedBall_zero_iff.2 hξ') (mem_closedBall_zero_iff.2 hξ)
  · simp only [← exp_nat_mul]
    have h1 := ((hasDerivAt_id x).const_mul (n : ℂ)).cexp
    simp only [mul_one, id] at h1
    rw [mul_comm]
    exact h1.hasDerivWithinAt
  · rw [norm_mul, norm_natCast, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (norm_exp_pow_le n (mem_closedBall_zero_iff.1 hx))
      n.cast_nonneg

variable (ι v) in
/-- In the coordinate `κ` the derivative of the curve has the size `l`, and it changes slowly. -/
structure IsCurveBox (K l : ℝ) (κ : ℂ → v.Domain) : Prop where
  pos : 0 < l
  le_one : l ≤ 1
  differentiableAt {ξ : ℂ} : ‖ξ‖ < 1 → DifferentiableAt ℝ (fun ξ => ambientCurve ι v (κ ξ)) ξ
  norm_fderiv_le : ‖fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) 0‖ ≤ K * l
  le_norm_fderiv (a : ℂ) : l * ‖a‖ ≤ K * ‖fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) 0 a‖
  norm_fderiv_sub_le {ξ ξ' : ℂ} : ‖ξ‖ < 1 → ‖ξ'‖ < 1 →
    ‖fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) ξ -
      fderiv ℝ (fun ξ => ambientCurve ι v (κ ξ)) ξ'‖ ≤ K * l * ‖ξ - ξ'‖

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsCurveBox.mono {K K' l : ℝ} {κ : ℂ → v.Domain} (h : IsCurveBox ι v K l κ) (hK : K ≤ K') :
    IsCurveBox ι v K' l κ where
  pos := h.pos
  le_one := h.le_one
  differentiableAt := h.differentiableAt
  norm_fderiv_le := h.norm_fderiv_le.trans (mul_le_mul_of_nonneg_right hK h.pos.le)
  le_norm_fderiv a := (h.le_norm_fderiv a).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  norm_fderiv_sub_le hξ hξ' := (h.norm_fderiv_sub_le hξ hξ').trans (by
    have := h.pos
    gcongr)

variable (ι v) in
/-- The derivative of the map `D` is at most `η` times that of the curve. -/
def IsRelativelySmall (η : ℝ) (D : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ z ∈ v.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z ∧ ∀ a : ℂ,
    ‖(show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z) a‖ ≤
      η * ‖(show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (ambientCurve ι v) z) a‖

/-- **Boxes near a point** off the punctures. -/
theorem exists_isCurveBox (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
    (hv : v.IsCurve α J.1) {z₀ : v.Domain} (hz : z₀ ∈ v.interior) :
    ∃ R > 0, ∀ y : ℂ, ‖chartAt ℂ z₀ z₀ - y‖ < R → (z₀ ∈ immersedPart v ∨ chartAt ℂ z₀ z₀ = y) →
      ∃ (K : ℝ) (m : ℕ), ∀ᶠ z in 𝓝 z₀, chartAt ℂ z₀ z ≠ y →
        (IsCurveBox ι v K (‖chartAt ℂ z₀ z - y‖ ^ (m + 1)) fun ξ =>
          (chartAt ℂ z₀).symm (y + (chartAt ℂ z₀ z - y) * exp ξ)) ∧
        (chartAt ℂ z₀ z₀ = y → ∀ η D, 0 ≤ η → IsRelativelySmall ι v η D →
          ‖D z - D z₀‖ ≤ K * η * ‖chartAt ℂ z₀ z - y‖ ^ (m + 1)) := by
  obtain ⟨m, T, K, ε, hε, hm, h⟩ := exists_chartDeriv hι hι2 hα hv hz
  obtain ⟨-, hT2, -, hman, hvs, -⟩ := hv
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  set φ := chartAt ℂ z₀ with hφ
  set p := φ z₀ with hp
  have hzs := mem_chart_source ℂ z₀
  have hφp : ContinuousAt φ z₀ := φ.continuousAt hzs
  obtain ⟨R, hR, hR1, hRε⟩ : ∃ R > 0, 2 * R ≤ 1 ∧ 5 * R < ε :=
    ⟨min 1 ε / 6, by positivity, by linarith [min_le_left 1 ε, lt_min one_pos hε],
      by linarith [min_le_right 1 ε, lt_min one_pos hε]⟩
  refine ⟨R, hR, fun y hy hyz => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (h p (mem_ball_self hε)).2.2.2.1
  set e := Real.exp (m + 1 : ℕ) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  refine ⟨K * (3 * e + (m + 1 : ℕ) * e) + K, m, ?_⟩
  have h9 : ∀ᶠ z in 𝓝 z₀, φ z ∈ ball p R :=
    hφp.eventually (isOpen_ball.eventually_mem (mem_ball_self hR))
  filter_upwards [h9, φ.open_source.eventually_mem hzs] with z h9 hzs' hzy
  rw [mem_ball_iff_norm] at h9
  set x := φ z - y with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 hzy
  have hxR : ‖x‖ < 2 * R := by
    have h11 := norm_add_le (φ z - p) (p - y)
    rw [sub_add_sub_cancel] at h11
    linarith
  have hb {ξ : ℂ} (hξ : ‖ξ‖ < 1) : y + x * exp ξ ∈ ball p ε := by
    have h10 : y + x * exp ξ - p = (φ z - p) + x * (exp ξ - 1) := by rw [hx]; ring
    have h11 := mul_le_mul hxR.le (norm_exp_sub_one_le hξ.le) (norm_nonneg _) (by positivity)
    rw [mem_ball_iff_norm, h10]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul]
    nlinarith
  let P (ξ : ℂ) : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
    (T (y + x * exp ξ)).comp ((x * exp ξ) ^ (m + 1) • ContinuousLinearMap.id ℝ ℂ)
  have hF {ξ : ℂ} (hξ : ‖ξ‖ < 1) : HasFDerivAt (fun ξ => ambientCurve ι v
      (φ.symm (y + x * exp ξ))) (P ξ) ξ := by
    have h10 : HasFDerivAt (fun ξ => y + x * exp ξ)
        ((x * exp ξ) • ContinuousLinearMap.id ℝ ℂ) ξ := by
      refine ((((hasDerivAt_exp ξ).const_mul x).const_add y).hasFDerivAt.restrictScalars
        ℝ).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
      simp [mul_comm]
    refine ((h _ (hb hξ)).2.2.1.comp ξ h10).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    have h11 : (y + x * exp ξ - p) ^ m = (x * exp ξ) ^ m := by
      rcases hyz with hyz | hyz
      · rw [hm.2 hyz, pow_zero, pow_zero]
      · rw [hyz, add_sub_cancel_left]
    simp only [P, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, h11, pow_succ, mul_assoc]
  have hP (ξ a : ℂ) : P ξ a = T (y + x * exp ξ) ((x * exp ξ) ^ (m + 1) * a) := rfl
  have hl : 0 < ‖x‖ ^ (m + 1) := pow_pos (norm_pos_iff.2 hx0) _
  set l := ‖x‖ ^ (m + 1)
  have hn {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ‖(x * exp ξ) ^ (m + 1)‖ ≤ l * e := by
    rw [mul_pow, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_exp_pow_le _ hξ.le) hl.le
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hKK : 0 ≤ K * ((m + 1 : ℕ) * e) := by positivity
  have hKe : K ≤ K * e := le_mul_of_one_le_right hK he1
  constructor
  · refine ⟨hl, pow_le_one₀ (norm_nonneg _) (hxR.le.trans hR1), fun hξ => (hF hξ).differentiableAt,
      ?_, fun a => ?_, fun {ξ ξ'} hξ hξ' => ?_⟩
    · rw [(hF h0).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      calc ‖P 0 a‖ ≤ K * ‖(x * exp 0) ^ (m + 1) * a‖ :=
            (T _).le_of_opNorm_le (h _ (hb h0)).2.2.2.1 _
        _ ≤ K * (l * e * ‖a‖) := by rw [norm_mul]; gcongr; exact hn h0
        _ = K * e * (l * ‖a‖) := by ring
        _ ≤ (K * (3 * e + (m + 1 : ℕ) * e) + K) * (l * ‖a‖) := by gcongr; linarith
        _ = _ := by ring
    · rw [(hF h0).fderiv]
      have h10 := (h _ (hb h0)).2.2.2.2.1 ((x * exp 0) ^ (m + 1) * a)
      rw [norm_mul, norm_pow, exp_zero, mul_one] at h10
      refine h10.trans (mul_le_mul (by linarith) (le_of_eq ?_) (norm_nonneg _) (by positivity))
      rw [hP, exp_zero, mul_one]
    · rw [(hF hξ).fderiv, (hF hξ').fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
      have h10 := ContinuousLinearMap.le_of_opNorm_le _ ((h _ (hb hξ)).2.2.2.2.2 _ (hb hξ'))
        ((x * exp ξ) ^ (m + 1) * a)
      have h11 := (T _).le_of_opNorm_le (h _ (hb hξ')).2.2.2.1
        (((x * exp ξ) ^ (m + 1) - (x * exp ξ') ^ (m + 1)) * a)
      have h12 : (P ξ - P ξ') a = (T (y + x * exp ξ) - T (y + x * exp ξ'))
          ((x * exp ξ) ^ (m + 1) * a) + T (y + x * exp ξ')
            (((x * exp ξ) ^ (m + 1) - (x * exp ξ') ^ (m + 1)) * a) := by
        rw [sub_apply, sub_apply, hP, hP, sub_mul ((x * exp ξ) ^ (m + 1)), map_sub]
        abel
      have h13 : ‖y + x * exp ξ - (y + x * exp ξ')‖ ≤ 3 * ‖ξ - ξ'‖ := by
        have h14 := norm_exp_pow_sub_le 1 hξ.le hξ'.le
        rw [pow_one, pow_one, Nat.cast_one, one_mul] at h14
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
        calc ‖x‖ * ‖exp ξ - exp ξ'‖ ≤ 1 * (3 * ‖ξ - ξ'‖) := by
              gcongr
              · exact hxR.le.trans hR1
              · exact h14.trans (by gcongr; exact Real.exp_one_lt_three.le)
          _ = _ := one_mul _
      have h14 : ‖(x * exp ξ) ^ (m + 1) - (x * exp ξ') ^ (m + 1)‖ ≤
          l * ((m + 1 : ℕ) * e * ‖ξ - ξ'‖) := by
        rw [mul_pow, mul_pow, ← mul_sub, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (norm_exp_pow_sub_le _ hξ.le hξ'.le) hl.le
      rw [norm_mul] at h10 h11
      calc ‖(P ξ - P ξ') a‖ ≤ _ := h12 ▸ norm_add_le _ _
        _ ≤ K * (3 * ‖ξ - ξ'‖) * (l * e * ‖a‖) +
            K * (l * ((m + 1 : ℕ) * e * ‖ξ - ξ'‖) * ‖a‖) := by
          gcongr
          · exact h10.trans (by gcongr; exact hn hξ)
          · exact h11.trans (by gcongr)
        _ = K * (3 * e + (m + 1 : ℕ) * e) * (l * ‖ξ - ξ'‖ * ‖a‖) := by ring
        _ ≤ (K * (3 * e + (m + 1 : ℕ) * e) + K) * (l * ‖ξ - ξ'‖ * ‖a‖) := by gcongr; linarith
        _ = _ := by ring
  · intro hpy η D hη hD
    have hφs := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) z₀).symm
    have h10 (y' : ℂ) (hy' : y' ∈ closedBall p ‖x‖) : ∃ L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N),
        HasFDerivAt (fun y => D (φ.symm y)) L y' ∧ ‖L‖ ≤ K * η * ‖x‖ ^ m := by
      have h11 := h y' (closedBall_subset_ball (hxR.trans (by linarith)) hy')
      have h12 := (hφs.mdifferentiableAt h11.1).hasMFDerivAt
      obtain ⟨h13, h14⟩ := hD _ h11.2.1
      refine ⟨_, (h13.hasMFDerivAt.comp y' h12).hasFDerivAt,
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => (h14 _).trans ?_⟩
      have h15 := (hasMFDerivAt_ambientCurve hι ((hvs.contMDiffAt (isOpen_punctured.mem_nhds
        h11.2.1)).mdifferentiableAt (by simp))).mdifferentiableAt.hasMFDerivAt
      have h16 : HasFDerivAt (fun y => ambientCurve ι v (φ.symm y))
          (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) from
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (ambientCurve ι v) (φ.symm y')).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y')) y' := (h15.comp y' h12).hasFDerivAt
      have h17 := (T y').le_of_opNorm_le h11.2.2.2.1 ((y' - p) ^ m * a)
      rw [norm_mul, norm_pow] at h17
      have h18 : ‖y' - p‖ ≤ ‖x‖ := mem_closedBall_iff_norm.1 hy'
      calc _ ≤ η * (K * (‖x‖ ^ m * ‖a‖)) := by
            gcongr
            exact (congrArg norm (DFunLike.congr_fun (h16.unique h11.2.2.1) a)).trans_le
              (h17.trans (by gcongr))
        _ = _ := by ring
    choose! L hL hL' using h10
    have h11 := (convex_closedBall p ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y' hy' => (hL y' hy').hasFDerivWithinAt) hL' (mem_closedBall_self (norm_nonneg x))
      (y := φ z) (by rw [mem_closedBall_iff_norm, hpy])
    rw [φ.left_inv hzs', hp, φ.left_inv hzs, ← hp, hpy] at h11
    refine h11.trans (le_trans (le_of_eq (by simp only [l, pow_succ]; ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (?_ : K ≤ _) hη) hl.le))
    have : 0 ≤ K * (3 * e) := by positivity
    linarith

end FarFloer.Taubes
