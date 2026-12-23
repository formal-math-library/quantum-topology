/-
An unknot whose tangents run back along one path and which has a straight part.
-/
import Canon.Lemmas.Knot.RingKnot.SineHeight
import Canon.Lemmas.Knot.RingKnot.Twist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A retraced unknot

The curve with velocity `(1 + sin t / 2) • (c, c² - 1/2, c⁴ - 5c²/4 + 1/4)`, `c = cos t`, is
closed and unknotted.  If `cos t` and the factor are made constant near `t = 0` and the velocity
path is moved by the small constant that closes the curve again, one gets an unknot with a straight
part whose unit tangent is a function of one periodic real function.  As the vertical direction is
nowhere tangent, its normal part gives a frame that is a function of the same real function and
whose twist vanishes.

## Main results

* `Knot.exists_retraced_unknot`: the knot, its tangent path, its frame and its straight part.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Real MeasureTheory

noncomputable section

namespace Knot

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The path of the velocities. -/
def velocityPath (c : ℝ) : E3 :=
  !₂[c, c ^ 2 - 1 / 2, c ^ 4 - 5 / 4 * c ^ 2 + 1 / 4]

theorem contDiff_velocityPath : ContDiff ℝ ∞ velocityPath := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [velocityPath] <;> fun_prop

/-- The plane path of the model over the sine. -/
def modelPlanePath (s : ℝ) : ℂ :=
  ⟨s / 2 + (1 / 6 + s ^ 2 / 3) / 2, -s ^ 3 / 4 - (1 / 30 + s ^ 2 / 60 + s ^ 4 / 5) / 2⟩

theorem contDiff_modelPlanePath : ContDiff ℝ ∞ modelPlanePath := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Complex.equivRealProdCLM.symm
      (s / 2 + (1 / 6 + s ^ 2 / 3) / 2,
        -s ^ 3 / 4 - (1 / 30 + s ^ 2 / 60 + s ^ 4 / 5) / 2) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
  convert h using 1
  funext s
  exact Complex.ext (by simp [modelPlanePath]) (by simp [modelPlanePath])

/-- The two coordinates of the plane path have no common zero. -/
theorem modelPlanePath_ne_zero (s : ℝ) : modelPlanePath s ≠ 0 := by
  intro h
  have h1 : s / 2 + (1 / 6 + s ^ 2 / 3) / 2 = 0 := congrArg Complex.re h
  have h2 : -s ^ 3 / 4 - (1 / 30 + s ^ 2 / 60 + s ^ 4 / 5) / 2 = 0 := congrArg Complex.im h
  nlinarith [sq_nonneg s, sq_nonneg (s + 1 / 4)]

theorem contDiff_modelCurve : ContDiff ℝ ∞ (sineCurve 1 modelPlanePath) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => sineCurve 1 modelPlanePath p.2 :=
    contDiff_uncurry_sineCurve (k := fun _ => 1) (W := fun _ => modelPlanePath)
      (τ := fun _ t => t) contDiff_const (contDiff_modelPlanePath.comp contDiff_snd) contDiff_snd
  exact h.comp (g := fun p : ℝ × ℝ => sineCurve 1 modelPlanePath p.2) (f := fun t : ℝ => (0, t))
    (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_modelCurve (t : ℝ) :
    HasDerivAt (sineCurve 1 modelPlanePath) ((1 + sin t / 2) • velocityPath (cos t)) t := by
  have hd : DifferentiableAt ℝ (sineCurve 1 modelPlanePath) t :=
    contDiff_modelCurve.differentiable (by simp) t
  have hc : cos t ^ 2 = 1 - sin t ^ 2 := cos_sq' t
  have hc4 : cos t ^ 4 = (1 - sin t ^ 2) ^ 2 := by rw [← hc]; ring
  have hs := hasDerivAt_sin t
  refine hd.hasDerivAt.congr_deriv ?_
  ext i
  have hi : HasDerivAt (fun t => sineCurve 1 modelPlanePath t i)
      (deriv (sineCurve 1 modelPlanePath) t i) t :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  refine hi.unique ?_
  fin_cases i
  · have h := hs.add (((hs.pow 2).const_mul (1 : ℝ)).div_const 4)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve])
    simp [velocityPath]; ring
  · have h := (hasDerivAt_cos t).mul
      ((hs.div_const 2).add ((((hs.pow 2).div_const 3).const_add (1 / 6)).div_const 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve, modelPlanePath])
    simp [velocityPath]
    ring_nf
    rw [hc]
    ring
  · have h := (hasDerivAt_cos t).mul (((hs.pow 3).neg.div_const 4).sub
      (((((hs.pow 2).div_const 60).const_add (1 / 30)).add ((hs.pow 4).div_const 5)).div_const 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [sineCurve, modelPlanePath])
    simp [velocityPath]
    ring_nf
    rw [hc4, hc]
    ring

/-- The model of the retraced unknot. -/
theorem exists_modelKnot : ∃ K : Link 𝓘(ℝ, E3) E3 1, K.IsUnknot ∧
    ∀ t, HasDerivAt (K 0) ((1 + sin t / 2) • velocityPath (cos t)) t := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let K : Link 𝓘(ℝ, E3) E3 1 := Link.ofContDiff (fun _ => sineCurve 1 modelPlanePath)
    (fun _ => contDiff_modelCurve)
    (fun _ => periodic_sineCurve _ _)
    (fun _ t => deriv_sineCurve_ne_zero h1 (contDiff_modelPlanePath.differentiable (by simp))
      (fun s _ => modelPlanePath_ne_zero s) t)
    (fun i j a b h => ⟨Subsingleton.elim i j,
      sineCurve_injective h1 (fun s _ => modelPlanePath_ne_zero s) h⟩)
  exact ⟨K, isUnknot_of_eq_sineCurve h1 contDiff_modelPlanePath (fun s _ =>
    modelPlanePath_ne_zero s) fun _ => rfl, hasDerivAt_modelCurve⟩

/-- The cosine and the factor, made constant near zero. -/
theorem exists_flat_cos {ε : ℝ} (hε : 0 < ε) :
    ∃ (G C : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ C ∧
      Function.Periodic G (2 * π) ∧ Function.Periodic C (2 * π) ∧
      (∀ t, 1 / 2 ≤ G t ∧ G t ≤ 2 ∧ C t ∈ Icc (-1 : ℝ) 1 ∧
        |G t - (1 + sin t / 2)| ≤ ε ∧ |C t - cos t| ≤ ε) ∧
      ∀ t, |t| ≤ δ → G t = 1 ∧ C t = 1 := by
  set η := min (1 / 2) (min (ε / 2) (ε ^ 2))
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ε ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  set χ : ℝ → ℝ := fun t => smoothTransition ((cos t - 1) / η + 2)
  have hχs : ContDiff ℝ ∞ χ := smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => smoothTransition.nonneg _
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => smoothTransition.le_one _
  have hoff : ∀ t, χ t * (1 - cos t) ≤ 2 * η := fun t => by
    rcases le_total (cos t) (1 - 2 * η) with h | h
    · rw [show χ t = 0 from smoothTransition.zero_of_nonpos (by
        rw [div_add' _ _ _ hη0.ne', div_le_iff₀ hη0]; linarith), zero_mul]
      positivity
    · nlinarith [hχ0 t, hχ1 t, cos_le_one t]
  refine ⟨fun t => 1 + sin t / 2 * (1 - χ t), fun t => cos t + χ t * (1 - cos t), η, hη0,
    by linarith, by fun_prop, by fun_prop,
    fun t => by simp [χ, sin_add_two_pi, cos_add_two_pi],
    fun t => by simp [χ, cos_add_two_pi], fun t => ?_, fun t ht => ?_⟩
  · refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [hχ0 t, hχ1 t, neg_one_le_sin t, sin_le_one t]
    · nlinarith [hχ0 t, hχ1 t, neg_one_le_sin t, sin_le_one t]
    · nlinarith [hχ0 t, cos_le_one t, neg_one_le_cos t]
    · nlinarith [hχ1 t, cos_le_one t]
    · have h : (sin t * χ t) ^ 2 ≤ (2 * ε) ^ 2 := by
        calc (sin t * χ t) ^ 2 = χ t * (χ t * (1 - cos t)) * (1 + cos t) := by
              rw [mul_pow, sin_sq]; ring
          _ ≤ 1 * (2 * η) * 2 := mul_le_mul (mul_le_mul (hχ1 t) (hoff t)
              (mul_nonneg (hχ0 t) (sub_nonneg.2 (cos_le_one t))) zero_le_one)
              (by linarith [cos_le_one t]) (by linarith [neg_one_le_cos t]) (by positivity)
          _ ≤ (2 * ε) ^ 2 := by linarith
      have h' := abs_le_of_sq_le_sq h (by positivity)
      rw [show 1 + sin t / 2 * (1 - χ t) - (1 + sin t / 2) = -(sin t * χ t) / 2 by ring,
        abs_div, abs_neg, abs_two]
      linarith
    · rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (hχ0 t) (sub_nonneg.2 (cos_le_one t)))]
      linarith [hoff t]
  · have h : χ t = 1 := smoothTransition.one_of_one_le (by
      have : t ^ 2 ≤ η ^ 2 := sq_le_sq.2 (ht.trans (le_abs_self η))
      have h1 := one_sub_sq_div_two_le_cos (x := t)
      rw [div_add' _ _ _ hη0.ne', le_div_iff₀ hη0]
      nlinarith)
    simp [h]

/-- **A retraced unknot.**  An unknot with a straight part, a real function `φ` of which its unit
tangent is a function, and a unit normal field with twist zero that is a function of `φ` too. -/
theorem exists_retraced_unknot :
    ∃ (K : Link 𝓘(ℝ, E3) E3 1) (φ : ℝ → ℝ) (V N : ℝ → E3) (δ : ℝ),
      K.IsUnknot ∧ ContDiff ℝ ∞ φ ∧ Function.Periodic φ (2 * π) ∧ ContDiff ℝ ∞ V ∧
      ContDiff ℝ ∞ N ∧ (∀ x, ⟪V x, V x⟫_ℝ = 1 ∧ ⟪N x, N x⟫_ℝ = 1 ∧ ⟪N x, V x⟫_ℝ = 0) ∧
      (∀ t, unitTangent (K 0) t = V (φ t)) ∧ frameTwist (K 0) (fun t => N (φ t)) = 0 ∧
      (∀ t, 0 < ⟪deriv (K 0) t, cross (N (φ t)) (cross (V (φ t)) (N (φ t)))⟫_ℝ) ∧
      0 < δ ∧ δ < π ∧
      ∀ t, |t| ≤ δ → φ t = φ 0 ∧ K 0 t = K 0 0 + t • deriv (K 0) 0 := by
  have hπ := two_le_pi
  obtain ⟨K₀, hK₀, hd₀⟩ := exists_modelKnot
  obtain ⟨e, he, hnear⟩ := exists_pos_isotopic_of_deriv_near K₀
  set κ := min (e / 13) (1 / 100)
  have hκ0 : 0 < κ := lt_min (by positivity) (by norm_num)
  have hu : UniformContinuousOn (fun p : ℝ × ℝ => p.1 • velocityPath p.2)
      (Icc 0 2 ×ˢ Icc (-1) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_fst.smul (contDiff_velocityPath.continuous.comp continuous_snd)).continuousOn
  obtain ⟨ρ, hρ, huρ⟩ := Metric.uniformContinuousOn_iff.1 hu κ hκ0
  obtain ⟨G, C, δ, hδ, hδ1, hG, hC, hGp, hCp, hGC, hflat⟩ := exists_flat_cos (half_pos hρ)
  have hq : ∀ t, ‖G t • velocityPath (C t) - (1 + sin t / 2) • velocityPath (cos t)‖ ≤ κ :=
    fun t => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hGC t
      rw [← dist_eq_norm]
      refine (huρ (G t, C t) ⟨⟨by linarith, h2⟩, h3⟩ (1 + sin t / 2, cos t)
        ⟨⟨by linarith [neg_one_le_sin t], by linarith [sin_le_one t]⟩,
          neg_one_le_cos t, cos_le_one t⟩ ?_).le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith) (by linarith)
  -- the constant that closes the curve
  set q : ℝ → E3 := fun t => G t • velocityPath (C t)
  have hqc : Continuous q :=
    hG.continuous.smul (contDiff_velocityPath.continuous.comp hC.continuous)
  set q₀ : ℝ → E3 := fun t => (1 + sin t / 2) • velocityPath (cos t)
  have hq₀c : Continuous q₀ := (by fun_prop : Continuous fun t => 1 + sin t / 2).smul
    (contDiff_velocityPath.continuous.comp continuous_cos)
  have hI₀ : ∫ t in (0 : ℝ)..2 * π, q₀ t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd₀ t)
      (hq₀c.intervalIntegrable _ _), (K₀.periodic 0).eq, sub_self]
  have hI : ‖∫ t in (0 : ℝ)..2 * π, q t‖ ≤ κ * (2 * π) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (f := fun t => q t - q₀ t) fun t _ => hq t
    rwa [intervalIntegral.integral_sub (hqc.intervalIntegrable _ _)
      (hq₀c.intervalIntegrable _ _), hI₀, sub_zero, sub_zero,
      abs_of_pos (by positivity : 0 < 2 * π)] at h
  set L := ∫ t in (0 : ℝ)..2 * π, G t
  have hLπ : π ≤ L := by
    calc π = ∫ _ in (0 : ℝ)..2 * π, (1 / 2 : ℝ) := by simp; ring
      _ ≤ L := intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
          (hG.continuous.intervalIntegrable _ _) fun t _ => (hGC t).1
  have hL0 : 0 < L := pi_pos.trans_le hLπ
  set a : E3 := L⁻¹ • ∫ t in (0 : ℝ)..2 * π, q t with ha
  have haκ : ‖a‖ ≤ 2 * κ := by
    rw [ha, norm_smul, norm_inv, norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0]
    nlinarith
  set v : ℝ → E3 := fun t => G t • (velocityPath (C t) - a)
  have hvs : ContDiff ℝ ∞ v := hG.smul ((contDiff_velocityPath.comp hC).sub contDiff_const)
  have hvp : Function.Periodic v (2 * π) := fun t => by simp only [v, hGp t, hCp t]
  have hv0 : ∫ t in (0 : ℝ)..2 * π, v t = 0 := by
    simp only [v, smul_sub]
    change ∫ t in (0 : ℝ)..2 * π, q t - G t • a = 0
    rw [intervalIntegral.integral_sub (hqc.intervalIntegrable _ _)
      ((show Continuous fun t => G t • a from
        hG.continuous.smul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_smul_const, ha, smul_smul, mul_inv_cancel₀ hL0.ne', one_smul,
      sub_self]
  set γ : ℝ → E3 := fun t => ∫ x in (0 : ℝ)..t, v x
  have hγd : ∀ t, HasDerivAt γ (v t) t := fun t =>
    (hvs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hγs : ContDiff ℝ ∞ γ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hγd t).differentiableAt, (funext fun t => (hγd t).deriv) ▸ hvs⟩
  have hγp : Function.Periodic γ (2 * π) := fun t => by
    simp only [γ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (hvs.continuous.intervalIntegrable _ _) (hvs.continuous.intervalIntegrable _ _),
      hvp.intervalIntegral_add_eq t 0, zero_add, hv0, add_zero]
  obtain ⟨K, hK, hiso⟩ := hnear γ hγs hγp fun t => by
    rw [(hγd t).deriv, (hd₀ t).deriv]
    calc ‖v t - q₀ t‖ = ‖(q t - q₀ t) - G t • a‖ := by simp [v, q, smul_sub, sub_right_comm]
      _ ≤ κ + 2 * (2 * κ) := (norm_sub_le _ _).trans (add_le_add (hq t) (by
          rw [norm_smul, norm_of_nonneg (by linarith [(hGC t).1])]
          exact mul_le_mul (hGC t).2.1 haκ (norm_nonneg _) two_pos.le))
      _ ≤ e := by linarith [min_le_left (e / 13) (1 / 100 : ℝ)]
  have hKd : ∀ t, deriv (K 0) t = v t := fun t => by
    rw [show K 0 = γ from funext hK, (hγd t).deriv]
  -- the path misses zero and the vertical
  have ha2 : ‖a‖ ≤ 1 / 50 := haκ.trans (by linarith [min_le_right (e / 13) (1 / 100 : ℝ)])
  set u : E3 := !₂[0, 0, 1]
  have hvert : ∀ x r : ℝ, velocityPath x - a ≠ r • u := fun x r h => by
    have h0 := congrArg (fun w : E3 => w 0) h
    have h1 := congrArg (fun w : E3 => w 1) h
    simp [velocityPath, u] at h0 h1
    have := abs_le.1 ((PiLp.norm_apply_le a 0).trans ha2)
    have := abs_le.1 ((PiLp.norm_apply_le a 1).trans ha2)
    nlinarith
  have hne : ∀ x, velocityPath x - a ≠ 0 := fun x h => hvert x 0 (by rw [h, zero_smul])
  set V : ℝ → E3 := fun x => ‖velocityPath x - a‖⁻¹ • (velocityPath x - a)
  have hVs : ContDiff ℝ ∞ V :=
    (((contDiff_velocityPath.sub contDiff_const).norm ℝ hne).inv fun x =>
      norm_ne_zero_iff.2 (hne x)).smul (contDiff_velocityPath.sub contDiff_const)
  have hV1 : ∀ x, ⟪V x, V x⟫_ℝ = 1 := fun x => by
    rw [real_inner_self_eq_norm_sq]
    simp [V, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]
  have hV0 : ∀ x, V x ≠ 0 := fun x h => by simpa [h] using hV1 x
  have hn0 : ∀ x, normalPart (V x) u ≠ 0 := fun x => normalPart_ne_zero fun r h => by
    have hu : u ≠ 0 := fun e => by simpa [u] using congrArg (fun w : E3 => w 2) e
    have hr : r * ‖velocityPath x - a‖⁻¹ ≠ 0 := fun e => hu (by
      rw [h, smul_smul, e, zero_smul])
    refine hvert x (r * ‖velocityPath x - a‖⁻¹)⁻¹ ?_
    rw [h, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hr, one_smul]
  set N : ℝ → E3 := fun x => ‖normalPart (V x) u‖⁻¹ • normalPart (V x) u
  have hns := contDiff_normalPart (m := ∞) hVs (contDiff_const (c := u)) hV0
  have hNs : ContDiff ℝ ∞ N :=
    ((hns.norm ℝ hn0).inv fun x => norm_ne_zero_iff.2 (hn0 x)).smul hns
  have hN1 : ∀ x, ⟪N x, N x⟫_ℝ = 1 ∧ ⟪N x, V x⟫_ℝ = 0 := fun x => by
    constructor
    · rw [real_inner_self_eq_norm_sq]
      simp [N, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hn0 x))]
    · simp only [N, real_inner_smul_left, inner_normalPart (hV0 x), mul_zero]
  have hKv : ∀ t, deriv (K 0) t = (G t * ‖velocityPath (C t) - a‖) • V (C t) := fun t => by
    rw [hKd]
    simp only [v, V, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne (C t))),
      mul_one]
  have hspeed : ∀ t, 0 < G t * ‖velocityPath (C t) - a‖ := fun t =>
    mul_pos (by linarith [(hGC t).1]) (norm_pos_iff.2 (hne _))
  have hT : ∀ t, unitTangent (K 0) t = V (C t) := fun t => by
    rw [unitTangent, hKv, norm_smul, norm_of_nonneg (hspeed t).le,
      show ‖V (C t)‖ = 1 by rw [norm_eq_sqrt_real_inner, hV1, sqrt_one], mul_one,
      inv_smul_smul₀ (hspeed t).ne']
  refine ⟨K, C, V, N, δ, hiso.symm.trans hK₀, hC, hCp, hVs, hNs,
    fun x => ⟨hV1 x, hN1 x⟩, hT, frameTwist_eq_zero_of_factor hC hCp hVs hNs (funext hT)
      (funext fun t => ?_), fun t => ?_, hδ, by linarith, fun t ht => ⟨?_, ?_⟩⟩
  · have h : ⟪N (C t), deriv (K 0) t⟫_ℝ = 0 := by
      rw [hKv, real_inner_smul_right, (hN1 _).2, mul_zero]
    rw [unitNormalField, normalPart_of_inner_eq_zero h, norm_eq_sqrt_real_inner (N (C t)),
      (hN1 (C t)).1, sqrt_one, inv_one, one_smul]
  · rw [hKv, real_inner_smul_left]
    refine mul_pos (hspeed t) ?_
    have h : ⟪V (C t), cross (N (C t)) (cross (V (C t)) (N (C t)))⟫_ℝ =
        ⟪V (C t), V (C t)⟫_ℝ * ⟪N (C t), N (C t)⟫_ℝ - ⟪N (C t), V (C t)⟫_ℝ ^ 2 := by
      simp only [inner_eq_three]
      simp [cross]
      ring
    rw [h, hV1, (hN1 _).1, (hN1 _).2]
    norm_num
  · rw [(hflat t ht).2, (hflat 0 (by simpa using hδ.le)).2]
  · have hc : ∀ x ∈ uIcc (0 : ℝ) t, v x = v 0 := fun x hx => by
      have h := hflat x ((abs_sub_left_of_mem_uIcc hx).trans' (by simp) |>.trans
        (by simpa using ht))
      simp [v, h.1, h.2, (hflat 0 (by simpa using hδ.le)).1, (hflat 0 (by simpa using hδ.le)).2]
    rw [hKd, hK, hK]
    simp [γ, intervalIntegral.integral_congr hc]

end Knot

end
