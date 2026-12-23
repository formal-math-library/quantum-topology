/-
The Gauss integral of twisted circles.
-/
import Canon.Lemmas.Jacobi.Invariance.Derivative
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Knot.Standard

/-!
# The Gauss integral takes every real value on the unknots

The curve `θ ↦ ((1 + (r/n) cos nθ) cos θ, (1 + (r/n) cos nθ) sin θ, (r/n) sin nθ)` winds `n`
times around the round circle.  As `r = sin u` grows from `0` to `1` its unit tangent sweeps an
area proportional to `n`, so by the formula for the derivative of the Gauss integral along an
isotopy the integral moves by at least `|n|/16 - 8`, downwards for `n > 0` and upwards for
`n < 0`.

## Main definitions

* `Jacobi.ChordTwist.twistCurve`, `Jacobi.ChordTwist.twistKnot`: the twisted circles.

## Main results

* `Jacobi.ChordTwist.exists_isUnknot_integral_eq`: every real number is the Gauss integral of a
  knot isotopic to the round circle.
-/

open MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace Jacobi.ChordTwist

/-- The circle with `n` small turns around it, of size `sin u / n`. -/
def twistCurve (n : ℤ) (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + Real.sin u / n * Real.cos (n * θ)) * Real.cos θ,
    (1 + Real.sin u / n * Real.cos (n * θ)) * Real.sin θ,
    Real.sin u / n * Real.sin (n * θ)]

/-- Its velocity. -/
def twistVelocity (n : ℤ) (u θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(Real.sin u * Real.sin (n * θ)) * Real.cos θ -
      (1 + Real.sin u / n * Real.cos (n * θ)) * Real.sin θ,
    -(Real.sin u * Real.sin (n * θ)) * Real.sin θ +
      (1 + Real.sin u / n * Real.cos (n * θ)) * Real.cos θ,
    Real.sin u * Real.cos (n * θ)]

theorem contDiff_twistCurve (n : ℤ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => twistCurve n q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [twistCurve] <;> fun_prop

theorem periodic_twistCurve (n : ℤ) (u : ℝ) :
    Function.Periodic (twistCurve n u) (2 * Real.pi) := by
  intro θ
  simp [twistCurve, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

variable {n : ℤ}

theorem hasDerivAt_twistCurve (hn : (n : ℝ) ≠ 0) (u θ : ℝ) :
    HasDerivAt (twistCurve n u) (twistVelocity n u θ) θ := by
  have hm : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n θ := by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hc := (hm.cos.const_mul (Real.sin u / n)).const_add 1
  refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · refine (hc.mul (Real.hasDerivAt_cos θ)).congr_deriv ?_
    simp [twistVelocity]
    field_simp
    ring
  · refine (hc.mul (Real.hasDerivAt_sin θ)).congr_deriv ?_
    simp [twistVelocity]
    field_simp
    try simp
  · refine (hm.sin.const_mul (Real.sin u / n)).congr_deriv ?_
    simp [twistVelocity]
    field_simp

/-- The speed is at least one half, as the curve goes round the axis. -/
theorem norm_twistVelocity_sq (u θ : ℝ) :
    ‖twistVelocity n u θ‖ ^ 2 =
      Real.sin u ^ 2 + (1 + Real.sin u / n * Real.cos (n * θ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [twistVelocity]
  linear_combination ((Real.sin u * Real.sin (n * θ)) ^ 2 +
    (1 + Real.sin u / n * Real.cos (n * θ)) ^ 2) * Real.sin_sq_add_cos_sq θ +
    Real.sin u ^ 2 * Real.sin_sq_add_cos_sq (n * θ)

theorem abs_turn_le (hn : 2 ≤ |(n : ℝ)|) (u θ : ℝ) :
    |Real.sin u / n * Real.cos (n * θ)| ≤ 1 / 2 := by
  rw [abs_mul, abs_div]
  calc |Real.sin u| / |(n : ℝ)| * |Real.cos (n * θ)| ≤ 1 / |(n : ℝ)| * 1 := by
        gcongr
        · exact Real.abs_sin_le_one u
        · exact Real.abs_cos_le_one _
    _ ≤ 1 / 2 := by rw [mul_one]; exact one_div_le_one_div_of_le two_pos hn

theorem radius_mem (hn : 2 ≤ |(n : ℝ)|) (u θ : ℝ) :
    1 + Real.sin u / n * Real.cos (n * θ) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_turn_le hn u θ)
  constructor <;> linarith

theorem norm_twistVelocity_mem (hn : 2 ≤ |(n : ℝ)|) (u θ : ℝ) :
    ‖twistVelocity n u θ‖ ∈ Icc (1 / 2 : ℝ) 2 := by
  have h := norm_twistVelocity_sq (n := n) u θ
  obtain ⟨h1, h2⟩ := radius_mem hn u θ
  have h3 : Real.sin u ^ 2 ≤ 1 := Real.sin_sq_le_one u
  constructor <;> nlinarith [norm_nonneg (twistVelocity n u θ), sq_nonneg (Real.sin u)]

theorem deriv_twistCurve_ne_zero (hn : 2 ≤ |(n : ℝ)|) (u θ : ℝ) :
    deriv (twistCurve n u) θ ≠ 0 := by
  intro h
  have hn0 : (n : ℝ) ≠ 0 := fun e => by simp [e] at hn; linarith
  rw [(hasDerivAt_twistCurve hn0 u θ).deriv] at h
  have := (norm_twistVelocity_mem hn u θ).1
  rw [h, norm_zero] at this
  linarith

theorem twistCurve_injective (hn : 2 ≤ |(n : ℝ)|) (u θ θ' : ℝ)
    (h : twistCurve n u θ = twistCurve n u θ') : ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [twistCurve] at h0 h1
  have ρpos := (radius_mem hn u θ).1
  have ρpos' := (radius_mem hn u θ').1
  set ρ := 1 + Real.sin u / n * Real.cos (n * θ)
  set ρ' := 1 + Real.sin u / n * Real.cos (n * θ')
  have e : ρ = ρ' := by
    refine (pow_left_inj₀ (n := 2) (by linarith) (by linarith) two_ne_zero).1 ?_
    linear_combination (ρ * Real.cos θ + ρ' * Real.cos θ') * h0 +
      (ρ * Real.sin θ + ρ' * Real.sin θ') * h1 -
      ρ ^ 2 * Real.sin_sq_add_cos_sq θ + ρ' ^ 2 * Real.sin_sq_add_cos_sq θ'
  rw [← e] at h0 h1
  have hc : Real.cos θ = Real.cos θ' := mul_left_cancel₀ (by linarith : ρ ≠ 0) h0
  have hs : Real.sin θ = Real.sin θ' := mul_left_cancel₀ (by linarith : ρ ≠ 0) h1
  have hd : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, hc, hs]
    linear_combination Real.sin_sq_add_cos_sq θ'
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hd
  exact ⟨k, hk.symm⟩

/-- The family of the twisted circles, as a family of embedded curves. -/
def twistFamily (n : ℤ) (hn : 2 ≤ |(n : ℝ)|) : Invariance.CurveFamily where
  curve := twistCurve n
  smooth := contDiff_twistCurve n
  periodic := periodic_twistCurve n
  immersion := deriv_twistCurve_ne_zero hn
  embedded := twistCurve_injective hn

/-- The twisted circle as a knot. -/
def twistKnot (n : ℤ) (hn : 2 ≤ |(n : ℝ)|) (u : ℝ) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => twistCurve n u) (fun _ => (twistFamily n hn).contDiff_curve u)
    (fun _ => periodic_twistCurve n u) (fun _ => deriv_twistCurve_ne_zero hn u)
    (fun i j s t h => ⟨Subsingleton.elim i j, twistCurve_injective hn u s t h⟩)

/-- Without turns the curve is the round circle. -/
theorem twistCurve_zero (n : ℤ) : twistCurve n 0 = Knot.unknotCurve := by
  funext θ
  simp [twistCurve, Knot.unknotCurve]

/-- Every twisted circle is isotopic to the round circle. -/
theorem twistKnot_isUnknot (hn : 2 ≤ |(n : ℝ)|) (u : ℝ) :
    (twistKnot n hn u).IsotopicB Knot.unknot := by
  refine ⟨fun v => twistKnot n hn ((1 - v) * u), fun _ => ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((1 : ℝ) - p.1) * u, p.2) := by fun_prop
    have h2 := (contDiff_twistCurve n).comp h
    simp only [Function.comp_def] at h2
    exact h2
  · simp
  · refine Knot.Link.ext fun i θ => ?_
    show twistCurve n ((1 - 1) * u) θ = Knot.unknotCurve θ
    rw [sub_self, zero_mul, twistCurve_zero]

/-- The area density swept by the tangent: the determinant of velocity, acceleration and change of
velocity. -/
theorem tangentForm_twistFamily (hn : 2 ≤ |(n : ℝ)|) (u θ : ℝ) :
    Invariance.tangentForm (twistFamily n hn) u θ =
      (4 * Real.pi * ‖twistVelocity n u θ‖ ^ 3)⁻¹ * (Real.cos u *
        (n * Real.sin u + Real.cos (n * θ) + Real.sin u * Real.cos (n * θ) ^ 2 / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := fun e => by simp [e] at hn; linarith
  have hd : ∀ v, deriv (twistCurve n v) = twistVelocity n v := fun v =>
    funext fun x => (hasDerivAt_twistCurve hn0 v x).deriv
  have hm : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n θ := by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hρ := (hm.cos.const_mul (Real.sin u / n)).const_add 1
  have hacc : HasDerivAt (twistVelocity n u)
      !₂[-(Real.sin u * n * Real.cos (n * θ)) * Real.cos θ +
          2 * (Real.sin u * Real.sin (n * θ)) * Real.sin θ -
          (1 + Real.sin u / n * Real.cos (n * θ)) * Real.cos θ,
        -(Real.sin u * n * Real.cos (n * θ)) * Real.sin θ -
          2 * (Real.sin u * Real.sin (n * θ)) * Real.cos θ -
          (1 + Real.sin u / n * Real.cos (n * θ)) * Real.sin θ,
        -(Real.sin u * n * Real.sin (n * θ))] θ := by
    refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · refine (((hm.sin.const_mul (Real.sin u)).neg.mul (Real.hasDerivAt_cos θ)).sub
        (hρ.mul (Real.hasDerivAt_sin θ))).congr_deriv ?_
      simp
      field_simp
      ring
    · refine (((hm.sin.const_mul (Real.sin u)).neg.mul (Real.hasDerivAt_sin θ)).add
        (hρ.mul (Real.hasDerivAt_cos θ))).congr_deriv ?_
      simp
      field_simp
      ring
    · refine (hm.cos.const_mul (Real.sin u)).congr_deriv ?_
      simp
      ring
  have hvar : HasDerivAt (fun v => twistVelocity n v θ)
      (Real.cos u • !₂[-Real.sin (n * θ) * Real.cos θ - Real.cos (n * θ) / n * Real.sin θ,
        -Real.sin (n * θ) * Real.sin θ + Real.cos (n * θ) / n * Real.cos θ,
        Real.cos (n * θ)]) u := by
    have hs := Real.hasDerivAt_sin u
    have hr := ((hs.div_const (n : ℝ)).mul_const (Real.cos (n * θ))).const_add 1
    refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · refine (((hs.mul_const (Real.sin (n * θ))).neg.mul_const (Real.cos θ)).sub
        (hr.mul_const (Real.sin θ))).congr_deriv ?_
      simp
      ring
    · refine (((hs.mul_const (Real.sin (n * θ))).neg.mul_const (Real.sin θ)).add
        (hr.mul_const (Real.cos θ))).congr_deriv ?_
      simp
      ring
    · refine (hs.mul_const (Real.cos (n * θ))).congr_deriv ?_
      simp
  show Manifold.solidAngleForm (deriv (twistCurve n u) θ)
    ![deriv (deriv (twistCurve n u)) θ, deriv (fun v => deriv (twistCurve n v) θ) u] = _
  simp only [hd, hacc.deriv, hvar.deriv, Diagram.solidAngleForm_det]
  congr 1
  have e1 := Real.sin_sq_add_cos_sq θ
  have e2 := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
  simp [twistVelocity]
  generalize Real.sin (↑n * θ) = s, Real.cos (↑n * θ) = c, Real.sin θ = S, Real.cos θ = C at *
  field_simp
  linear_combination (Real.cos u * n * ((n : ℝ) ^ 2 * Real.sin u * (c ^ 2 + s ^ 2) + n * c +
    Real.sin u * c ^ 2)) * e1 + (Real.cos u * (n : ℝ) ^ 3 * Real.sin u) * e2

/-- The Gauss integral of the twisted circle. -/
def twistIntegral (n : ℤ) (u : ℝ) : ℝ :=
  Diagram.singleChord.knotConfigurationIntegral (twistCurve n u)

theorem hasDerivAt_twistIntegral (hn : 2 ≤ |(n : ℝ)|) (u : ℝ) :
    HasDerivAt (twistIntegral n)
      (-2 * ∫ θ in Ico 0 (2 * Real.pi), Invariance.tangentForm (twistFamily n hn) u θ) u :=
  Invariance.hasDerivAt_singleChord (Γ := twistFamily n hn)

/-- **The Gauss integral moves by at least `|n| / 16 - 8` as the turns open.** -/
theorem twistIntegral_le {σ : ℝ} (hn : 2 ≤ |(n : ℝ)|) (hσ : σ * n = |(n : ℝ)|) :
    σ * twistIntegral n (Real.pi / 2) ≤ σ * twistIntegral n 0 - |(n : ℝ)| / 16 + 8 := by
  have hn0 : (n : ℝ) ≠ 0 := fun e => by simp [e] at hn; linarith
  have hσ1 : σ ^ 2 = 1 := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hn0) ?_
    rw [← mul_pow, hσ, sq_abs, one_mul]
  have hσabs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  let F : ℝ → ℝ := fun u =>
    -(σ * twistIntegral n u) - (|(n : ℝ)| / 16 * Real.sin u ^ 2 - 8 * Real.sin u)
  have hF : ∀ u, HasDerivAt F
      (-(σ * (-2 * ∫ θ in Ico 0 (2 * Real.pi), Invariance.tangentForm (twistFamily n hn) u θ)) -
        Real.cos u * (|(n : ℝ)| / 8 * Real.sin u - 8)) u := fun u => by
    have hs := Real.hasDerivAt_sin u
    refine (((hasDerivAt_twistIntegral hn u).const_mul σ).neg.sub
      (((hs.pow 2).const_mul (|(n : ℝ)| / 16)).sub (hs.const_mul 8))).congr_deriv ?_
    simp
    ring
  have hmono : MonotoneOn F (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u _ => (hF u).continuousAt.continuousWithinAt)
      (fun u _ => (hF u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hc : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩
    have hr : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, Real.pi_pos])
    set B := Real.cos u * (|(n : ℝ)| / 8 * Real.sin u - 8) / (4 * Real.pi)
    have hpoint : ∀ θ, B ≤ σ * Invariance.tangentForm (twistFamily n hn) u θ := fun θ => by
      rw [tangentForm_twistFamily]
      obtain ⟨hN1, hN2⟩ := norm_twistVelocity_mem hn u θ
      set N := ‖twistVelocity n u θ‖ ^ 3
      have hN : (1 / 8 : ℝ) ≤ N ∧ N ≤ 8 :=
        ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hN1 3),
          le_trans (pow_le_pow_left₀ (norm_nonneg _) hN2 3) (by norm_num)⟩
      have hNpos : 0 < N := by linarith [hN.1]
      set c := Real.cos ((n : ℝ) * θ)
      set r := Real.sin u
      have hE : |(n : ℝ)| * r - 1 ≤ σ * (n * r + c + r * c ^ 2 / n) := by
        have e : σ * (r * c ^ 2 / n) = r * c ^ 2 / |(n : ℝ)| := by
          have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ1
          rw [← hσ]
          field_simp
          linear_combination (r * c ^ 2) * hσ1
        have h0 : 0 ≤ r * c ^ 2 / |(n : ℝ)| := by positivity
        have h1 : -1 ≤ σ * c := by
          have h := abs_le.1 (show |σ * c| ≤ 1 by
            rw [abs_mul, hσabs, one_mul]; exact Real.abs_cos_le_one _)
          exact h.1
        rw [mul_add, mul_add, e, ← mul_assoc, hσ]
        linarith
      have hkey : |(n : ℝ)| / 8 * r - 8 ≤ σ * (n * r + c + r * c ^ 2 / n) / N := by
        rw [le_div_iff₀ hNpos]
        have hnr : 0 ≤ |(n : ℝ)| * r := mul_nonneg (abs_nonneg _) hr
        nlinarith [hN.1, hN.2]
      calc B = Real.cos u * (|(n : ℝ)| / 8 * r - 8) / (4 * Real.pi) := rfl
        _ ≤ Real.cos u * (σ * (n * r + c + r * c ^ 2 / n) / N) / (4 * Real.pi) := by gcongr
        _ = σ * ((4 * Real.pi * N)⁻¹ * (Real.cos u * (n * r + c + r * c ^ 2 / n))) := by
          field_simp
    have hcont : Continuous fun θ => σ * Invariance.tangentForm (twistFamily n hn) u θ := by
      have hv : Continuous (twistVelocity n u) := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      simp only [tangentForm_twistFamily]
      refine continuous_const.mul (((continuous_const.mul (hv.norm.pow 3)).inv₀ fun θ => ?_).mul
        (by fun_prop))
      have hv0 : 0 < ‖twistVelocity n u θ‖ := by linarith [(norm_twistVelocity_mem hn u θ).1]
      exact mul_ne_zero (by positivity) (pow_ne_zero 3 hv0.ne')
    have hint : B * (2 * Real.pi) ≤
        σ * ∫ θ in Ico 0 (2 * Real.pi), Invariance.tangentForm (twistFamily n hn) u θ := by
      rw [← integral_const_mul]
      refine le_trans (le_of_eq ?_) (setIntegral_mono_on
        (integrableOn_const (by
          rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        ((hcont.continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self)
        measurableSet_Ico fun θ _ => hpoint θ)
      simp [Real.pi_nonneg]
      ring
    have hB : B * (2 * Real.pi) = Real.cos u * (|(n : ℝ)| / 8 * Real.sin u - 8) / 2 := by
      simp only [B]
      field_simp
      ring
    linarith
  have h := hmono (left_mem_Icc.2 (by positivity)) (right_mem_Icc.2 (by positivity))
    (by positivity)
  simp [F] at h
  linarith

/-- **Every real number is the Gauss integral of a knot isotopic to the round circle.** -/
theorem exists_isUnknot_integral_eq (r : ℝ) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB Knot.unknot ∧ Diagram.singleChord.knotConfigurationIntegral (K 0) = r := by
  set w := Diagram.singleChord.knotConfigurationIntegral Knot.unknotCurve
  have h0 : ∀ n, twistIntegral n 0 = w := fun n => by rw [twistIntegral, twistCurve_zero]
  obtain ⟨N, hN⟩ := exists_nat_ge (16 * (|w - r| + 8) + 2)
  have hN2 : (2 : ℝ) ≤ N := by linarith [abs_nonneg (w - r)]
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have key : ∀ n : ℤ, ∀ hn : 2 ≤ |(n : ℝ)|,
      r ∈ uIcc (twistIntegral n 0) (twistIntegral n (Real.pi / 2)) →
        ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB Knot.unknot ∧
            Diagram.singleChord.knotConfigurationIntegral (K 0) = r := fun n hn hr => by
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc
      (f := twistIntegral n) (fun u _ => (hasDerivAt_twistIntegral hn u).continuousAt.continuousWithinAt) hr
    exact ⟨twistKnot n hn u, twistKnot_isUnknot hn u, hu⟩
  rcases le_total r w with h | h
  · have hn : 2 ≤ |((N : ℤ) : ℝ)| := by push_cast; rwa [abs_of_nonneg hN0]
    refine key N hn ?_
    have hb := twistIntegral_le (σ := 1) hn (by push_cast; rw [one_mul, abs_of_nonneg hN0])
    push_cast at hb
    rw [abs_of_nonneg hN0, h0] at hb
    rw [h0, mem_uIcc]
    exact Or.inr ⟨by linarith [abs_of_nonneg (sub_nonneg.2 h)], h⟩
  · have hn : 2 ≤ |((-N : ℤ) : ℝ)| := by push_cast; rwa [abs_neg, abs_of_nonneg hN0]
    refine key (-N) hn ?_
    have hb := twistIntegral_le (σ := -1) hn (by push_cast; rw [abs_neg, abs_of_nonneg hN0]; ring)
    push_cast at hb
    rw [abs_neg, abs_of_nonneg hN0, h0] at hb
    rw [h0, mem_uIcc]
    exact Or.inl ⟨h, by linarith [abs_of_nonpos (sub_nonpos.2 h)]⟩

end Jacobi.ChordTwist

end
