/-
Lengths of curves in hyperboloid coordinates.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.LocalDevelop
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Lengths of curves in hyperboloid coordinates

The distance of the hyperboloid, the inverse hyperbolic cosine of the Lorentz product, is the
distance of the length structure of `Hyperbolic.HyperboloidCoord.metric`.

* `Hyperbolic.HyperboloidCoord.ofReal_arcosh_le_lintegral`: a `C¹` curve is at least as long as
  the distance of its ends.
* `Hyperbolic.HyperboloidCoord.exists_geodesic`: two points are joined by a curve of constant
  speed equal to their distance.
-/

open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section

namespace Hyperbolic.HyperboloidCoord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last coordinate of the hyperboloid is a smooth function. -/
theorem contDiff_time : ContDiff ℝ ∞ (time : E → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity

/-- The derivative of the last coordinate. -/
theorem hasFDerivAt_time (v : E) : HasFDerivAt time ((time v)⁻¹ • innerSL ℝ v) v := by
  have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_add 1).sqrt (by positivity)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp only [time, smul_apply, innerSL_apply_apply, smul_eq_mul, two_smul,
    add_apply]
  field_simp
  ring

/-- The Lorentz product of two points of the hyperboloid is at least one. -/
theorem one_le_lorentzProd_lift (v w : E) : 1 ≤ lorentzProd (lift v) (lift w) := by
  rw [lorentzProd_apply]
  show 1 ≤ time v * time w - ⟪v, w⟫
  have h : 1 + ⟪v, w⟫ ≤ time v * time w := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_pos (time_pos v) (time_pos w)).le).2
    rw [mul_pow, time_sq, time_sq]
    nlinarith [real_inner_mul_inner_self_le v w, real_inner_self_eq_norm_sq v,
      real_inner_self_eq_norm_sq w, real_inner_le_norm v w, sq_nonneg (‖v‖ - ‖w‖)]
  linarith

/-- The Lorentz product of a point of the hyperboloid with itself is one. -/
theorem lorentzProd_lift_self (v : E) : lorentzProd (lift v) (lift v) = 1 := by
  rw [lorentzProd_apply]
  show time v * time v - ⟪v, v⟫ = 1
  rw [real_inner_self_eq_norm_sq, ← sq, time_sq]
  ring

/-- The metric of the hyperboloid is positive semidefinite. -/
theorem metric_self_nonneg (v a : E) : 0 ≤ metric v a a := by
  rw [metric_apply, real_inner_self_eq_norm_sq]
  have h1 : ⟪v, a⟫ * ⟪v, a⟫ ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le v a
  rw [sub_nonneg, inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖a‖]

/-- The Lorentz product with a fixed point changes at most by its hyperbolic sine times the
speed. -/
theorem sq_deriv_lorentzProd_lift_le (p v a : E) :
    (time p * ((time v)⁻¹ * ⟪v, a⟫) - ⟪p, a⟫) ^ 2 ≤
      (lorentzProd (lift p) (lift v) ^ 2 - 1) * metric v a a := by
  set G := lorentzProd (lift p) (lift v) with hG
  have hG' : G = time p * time v - ⟪p, v⟫ := rfl
  set w := G • v - p with hw
  have hT := (time_pos v).ne'
  have hT2 : (time v ^ 2 : ℝ) = 1 + ‖v‖ ^ 2 := time_sq v
  have hp2 : ⟪p, p⟫ = time p ^ 2 - 1 := by rw [real_inner_self_eq_norm_sq, time_sq]; ring
  have hv2 : ⟪v, v⟫ = time v ^ 2 - 1 := by rw [real_inner_self_eq_norm_sq, time_sq]; ring
  have hsym : ∀ b c, metric v b c = metric v c b := fun b c => by
    rw [metric_apply, metric_apply, real_inner_comm c b, mul_comm ⟪v, b⟫]
  have haw : metric v a w = time p * ((time v)⁻¹ * ⟪v, a⟫) - ⟪p, a⟫ := by
    simp only [metric_apply, hw, inner_sub_right, real_inner_smul_right, hv2, ← hT2,
      real_inner_comm p v, real_inner_comm v a, real_inner_comm p a]
    rw [hG']
    field_simp
    ring
  have hww : metric v w w = G ^ 2 - 1 := by
    simp only [metric_apply, hw, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, hv2, hp2, ← hT2, real_inner_comm p v]
    rw [hG']
    field_simp
    ring
  have hq : ∀ s : ℝ, 0 ≤ metric v w w * (s * s) + 2 * metric v a w * s + metric v a a := fun s =>
    (metric_self_nonneg v (a + s • w)).trans_eq (by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym w a]
      ring)
  have := discrim_le_zero hq
  rw [discrim, hww, haw] at this
  nlinarith

/-- A `C¹` curve in hyperboloid coordinates is at least as long as the distance of its ends. -/
theorem ofReal_arcosh_le_lintegral {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContDiffOn ℝ 1 σ (Icc a b)) :
    ENNReal.ofReal (arcosh (lorentzProd (lift (σ a)) (lift (σ b)))) ≤
      ∫⁻ t in Icc a b, ENNReal.ofReal
        √(metric (σ t) (derivWithin σ (Icc a b) t) (derivWithin σ (Icc a b) t)) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [lorentzProd_lift_self]
  set p := σ a with hp
  let G : E → ℝ := fun v => lorentzProd (lift p) (lift v)
  have hGd : ∀ v, HasFDerivAt G (time p • ((time v)⁻¹ • innerSL ℝ v) - innerSL ℝ p) v := fun v =>
    ((hasFDerivAt_time v).const_mul (time p)).sub ((innerSL ℝ p).hasFDerivAt)
  have hGc : ContDiff ℝ 1 G :=
    ((contDiff_time.of_le (by simp)).const_smul (time p)).sub (innerSL ℝ p).contDiff
  set S := ∫⁻ t in Icc a b, ENNReal.ofReal
        √(metric (σ t) (derivWithin σ (Icc a b) t) (derivWithin σ (Icc a b) t))
  -- avoid the singularity of the inverse hyperbolic cosine at one
  have hε : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (arcosh (G (σ b)) - arcosh (1 + ε)) ≤ S := by
    intro ε hε
    let f : ℝ → ℝ := fun t => arcosh (G (σ t) + ε)
    have hgt : ∀ t, G (σ t) + ε ∈ Ioi (1 : ℝ) := fun t => by
      have := one_le_lorentzProd_lift p (σ t)
      exact mem_Ioi.2 (lt_add_of_le_of_pos this hε)
    have hf : ContDiffOn ℝ 1 f (Icc a b) := fun t ht =>
      ContDiffAt.comp_contDiffWithinAt (g := arcosh) (f := fun t => G (σ t) + ε) t
        (contDiffAt_arcosh (hgt t))
        (((hGc.comp_contDiffOn hσ) t ht).add contDiffWithinAt_const)
    have h1 := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hf hab
    refine le_trans ?_ (h1.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_))
    · rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      have h0 : f a = arcosh (1 + ε) := by
        show arcosh (lorentzProd (lift p) (lift p) + ε) = _
        rw [lorentzProd_lift_self]
      have h1 : arcosh (G (σ b)) ≤ f b :=
        (Real.arcosh_le_arcosh (lt_of_lt_of_le one_pos (one_le_lorentzProd_lift _ _))
          (by linarith [one_le_lorentzProd_lift p (σ b)])).2 (le_add_of_nonneg_right hε.le)
      linarith
    · have hd : HasDerivWithinAt σ (derivWithin σ (Icc a b) t) (Icc a b) t :=
        ((hσ t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
      have hd2 : HasDerivWithinAt f ((√((G (σ t) + ε) ^ 2 - 1))⁻¹ *
          (time p * ((time (σ t))⁻¹ * ⟪σ t, derivWithin σ (Icc a b) t⟫) -
            ⟪p, derivWithin σ (Icc a b) t⟫)) (Icc a b) t :=
        HasDerivAt.comp_hasDerivWithinAt (h₂ := arcosh) (h := fun t => G (σ t) + ε) t
          (hasDerivAt_arcosh (hgt t)) (by simpa [Function.comp_def] using
            (((hGd (σ t)).comp_hasDerivWithinAt t hd).add_const ε))
      rw [hd2.derivWithin (uniqueDiffOn_Icc hab' t ht), Real.enorm_eq_ofReal_abs, abs_mul,
        abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 0 < (G (σ t) + ε) ^ 2 - 1 := by nlinarith [mem_Ioi.1 (hgt t)]
      rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 h2), ← Real.sqrt_mul h2.le, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ((sq_deriv_lorentzProd_lift_le _ _ _).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (metric_self_nonneg _ _)
      have := one_le_lorentzProd_lift p (σ t)
      nlinarith
  have hlim : Tendsto (fun ε => ENNReal.ofReal (arcosh (G (σ b)) - arcosh (1 + ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (arcosh (G (σ b))))) := by
    have h : Tendsto (fun ε : ℝ => arcosh (1 + ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun ε : ℝ => arcosh (1 + ε)) (Ioi 0) 0 :=
        (continuousOn_arcosh 1 (mem_Ici.2 le_rfl)).comp_of_eq (by fun_prop)
          (fun ε hε => by simp only [mem_Ici, le_add_iff_nonneg_right]; exact (mem_Ioi.1 hε).le)
          (by simp)
      simpa using hc.tendsto
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub h)
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hε)

/-- Two points are joined by a curve of constant speed equal to their distance. -/
theorem exists_geodesic (v w : E) :
    ∃ σ : ℝ → E, ContDiff ℝ ∞ σ ∧ σ 0 = v ∧ σ 1 = w ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      metric (σ t) (deriv σ t) (deriv σ t) = arcosh (lorentzProd (lift v) (lift w)) ^ 2 ∧
        lorentzProd (lift v) (lift (σ t)) =
          cosh (t * arcosh (lorentzProd (lift v) (lift w))) := by
  set G := lorentzProd (lift v) (lift w) with hGdef
  set d := arcosh G with hd
  rcases eq_or_ne v w with rfl | hne
  · refine ⟨fun _ => v, contDiff_const, rfl, rfl, fun t _ => ?_⟩
    simp [hd, hGdef, lorentzProd_lift_self]
  have hG : cosh d = G := cosh_arcosh (one_le_lorentzProd_lift v w)
  have hwv : lorentzProd (lift w) (lift v) = G := by
    rw [hGdef, lorentzProd_apply, lorentzProd_apply, real_inner_comm, mul_comm]
  have hd0 : 0 < d := by
    refine lt_of_le_of_ne (arcosh_nonneg (one_le_lorentzProd_lift v w)) fun h0 => hne ?_
    rw [← h0, cosh_zero] at hG
    have h : time v * time w - ⟪v, w⟫ = 1 := hG.symm
    have h2 := norm_sub_sq_real v w
    have h3 : ‖v - w‖ = 0 := by
      nlinarith [norm_nonneg (v - w), time_sq v, time_sq w, sq_nonneg (time v - time w),
        one_le_time v, one_le_time w, real_inner_mul_inner_self_le v w,
        real_inner_self_eq_norm_sq v, real_inner_self_eq_norm_sq w]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hs : sinh d ≠ 0 := fun h => hd0.ne' (sinh_eq_zero.1 h)
  let A : ℝ → ℝ := fun t => sinh ((1 - t) * d) / sinh d
  let B : ℝ → ℝ := fun t => sinh (t * d) / sinh d
  let A' : ℝ → ℝ := fun t => -(d * cosh ((1 - t) * d)) / sinh d
  let B' : ℝ → ℝ := fun t => d * cosh (t * d) / sinh d
  have hA : ∀ t, HasDerivAt A (A' t) t := fun t => by
    have := ((((hasDerivAt_id t).const_sub 1).mul_const d).sinh).div_const (sinh d)
    refine this.congr_deriv ?_
    simp only [A', id]
    ring
  have hB : ∀ t, HasDerivAt B (B' t) t := fun t => by
    have := (((hasDerivAt_id t).mul_const d).sinh).div_const (sinh d)
    refine this.congr_deriv ?_
    simp only [B', id]
    ring
  let σ : ℝ → E := fun t => A t • v + B t • w
  have hσ : ∀ t, HasDerivAt σ (A' t • v + B' t • w) t := fun t =>
    ((hA t).smul_const v).add ((hB t).smul_const w)
  have hsum : ∀ t : ℝ, (1 - t) * d + t * d = d := fun t => by ring
  have hpyth : ∀ x : ℝ, cosh x ^ 2 = sinh x ^ 2 + 1 := cosh_sq
  have hv := lorentzProd_lift_self v
  have hw := lorentzProd_lift_self w
  rw [lorentzProd_apply] at hv hw hwv
  have hG' : time v * time w - ⟪v, w⟫ = G := rfl
  simp only [lift, real_inner_self_eq_norm_sq] at hv hw hwv
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, time (σ t) = A t * time v + B t * time w := fun t ht => by
    have hnn : 0 ≤ A t * time v + B t * time w := by
      have h1 : 0 ≤ A t := div_nonneg (sinh_nonneg_iff.2 (mul_nonneg (by linarith [ht.2]) hd0.le))
        (sinh_pos_iff.2 hd0).le
      have h2 : 0 ≤ B t := div_nonneg (sinh_nonneg_iff.2 (mul_nonneg ht.1 hd0.le))
        (sinh_pos_iff.2 hd0).le
      nlinarith [time_pos v, time_pos w]
    rw [time, Real.sqrt_eq_iff_eq_sq (by positivity) hnn, norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have key : A t ^ 2 + B t ^ 2 + 2 * (A t * B t) * G = 1 := by
      have := hsum t
      rw [← hG]
      simp only [A, B]
      generalize (1 - t) * d = s at *
      generalize t * d = r at *
      rw [← this] at hs ⊢
      field_simp
      rw [cosh_add, sinh_add]
      linear_combination (-(sinh s ^ 2)) * hpyth r + (-(sinh r ^ 2)) * hpyth s
    linear_combination (-(A t ^ 2)) * hv - B t ^ 2 * hw - 2 * (A t * B t) * hG' - key
  refine ⟨σ, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · exact ((((contDiff_const.sub contDiff_id).mul contDiff_const).sinh.div_const _).smul
      contDiff_const).add
        (((contDiff_id.mul contDiff_const).sinh.div_const _).smul contDiff_const)
  · simp [σ, A, B, hs]
  · simp [σ, A, B, hs]
  · rw [(hσ t).deriv, metric_apply, ← time_sq, htime t ht]
    have hpos : A t * time v + B t * time w ≠ 0 := by
      rw [← htime t ht]
      exact (time_pos _).ne'
    have k1 : A t * A' t + B t * B' t + (A t * B' t + A' t * B t) * G = 0 := by
      have := hsum t
      rw [← hG]
      simp only [A, B, A', B']
      generalize (1 - t) * d = s at *
      generalize t * d = r at *
      rw [← this] at hs ⊢
      field_simp
      rw [cosh_add]
      linear_combination ((s + r) * sinh s * cosh s) * hpyth r -
        ((s + r) * sinh r * cosh r) * hpyth s
    have k2 : A' t ^ 2 + B' t ^ 2 + 2 * (A' t * B' t) * G = -d ^ 2 := by
      have := hsum t
      rw [← hG]
      simp only [A', B']
      generalize (1 - t) * d = s at *
      generalize t * d = r at *
      rw [← this] at hs ⊢
      field_simp
      rw [cosh_add, sinh_add]
      linear_combination (-(s + r) ^ 2 * cosh s ^ 2) * hpyth r +
        (-(s + r) ^ 2 * cosh r ^ 2) * hpyth s
    have e1 : ⟪σ t, A' t • v + B' t • w⟫ =
        (A t * time v + B t * time w) * (A' t * time v + B' t * time w) := by
      simp only [σ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v w]
      linear_combination (-(A t * A' t)) * hv - B t * B' t * hw -
        (A t * B' t + A' t * B t) * hG' - k1
    rw [e1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v w, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    field_simp
    linear_combination (-(A' t ^ 2)) * hv - B' t ^ 2 * hw - 2 * (A' t * B' t) * hG' - k2
  · show time v * time (σ t) - ⟪v, σ t⟫ = _
    rw [htime t ht]
    simp only [σ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have key : A t + B t * G = cosh (t * d) := by
      have := hsum t
      rw [← hG]
      simp only [A, B]
      generalize (1 - t) * d = s at *
      generalize t * d = r at *
      rw [← this] at hs ⊢
      field_simp
      rw [cosh_add, sinh_add]
      linear_combination (-sinh s) * hpyth r
    linear_combination A t * hv + B t * hG' + key

end Hyperbolic.HyperboloidCoord

end
