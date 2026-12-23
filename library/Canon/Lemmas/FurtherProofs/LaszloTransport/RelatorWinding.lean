/-
The relator polygon of a point of Teichmüller space, and small circles in the half-plane, wind once
round a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.One
import Canon.Lemmas.Topology.LogChange
import Canon.Lemmas.Topology.LogPieces

/-!
# Winding numbers in the half-plane

The logarithm of `γ z - ζ`, summed over the group of a marked compact surface, changes by `2πi`
along the polygon that the relator spans.  So it does round a small circle about a point of the
orbit of `ζ`.

## Main results

* `LaszloTransport.sum_logChange_relatorEdge`.
* `LaszloTransport.logChange_moebius_circle`.
-/

open Complex Set MeasureTheory Filter Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups unitInterval

noncomputable section

namespace LaszloTransport

/-- Along a smooth path off `ζ` the logarithm of `z - ζ` changes by the integral of its
derivative. -/
theorem logChange_sub_eq_integral {e e' : ℝ → ℂ} (he : IsEdge e e') {ζ : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, e t ≠ ζ) :
    logChange (fun t : I => e t - ζ) = ∫ t in (0 : ℝ)..1, e' t / (e t - ζ) := by
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have hc : ContinuousOn (fun t => e' t / (e t - ζ)) (Icc 0 1) :=
    he.continuous_deriv.continuousOn.div (hec.sub continuous_const).continuousOn fun t ht =>
      sub_ne_zero.2 (h t ht)
  have h0 : e 0 - ζ ≠ 0 := sub_ne_zero.2 (h 0 (left_mem_Icc.2 zero_le_one))
  have hp := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1)
    (f := fun t => e' t / (e t - ζ)) (by rw [uIcc_of_le zero_le_one]; exact hc.integrableOn_Icc)
  rw [uIcc_of_le zero_le_one] at hp
  have hcont : Continuous fun t : I => log (e 0 - ζ) + ∫ s in (0 : ℝ)..t, e' s / (e s - ζ) :=
    continuous_const.add (hp.comp_continuous continuous_subtype_val fun t => t.2)
  rw [logChange_eq hcont fun s => ?_]
  · simp
  · have hs : IsEdge (fun t => e (s * t)) fun t => s * e' (s * t) :=
      { continuous_deriv := continuous_const.mul
          (he.continuous_deriv.comp (continuous_const.mul continuous_id))
        hasDerivAt := fun t => by
          have := (he.hasDerivAt (s * t)).scomp t ((hasDerivAt_id t).const_mul (s : ℝ))
          simpa [Function.comp_def] using this
        mem := fun t => he.mem _ }
    have e1 := exp_integral_div_sub hs (ζ := ζ) fun t ht => h _ (unitInterval.mul_mem s.2 ht)
    have e2 : ∫ t in (0 : ℝ)..1, (s : ℂ) * e' (s * t) / (e (s * t) - ζ) =
        ∫ t in (0 : ℝ)..s, e' t / (e t - ζ) := by
      have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun t => e' t / (e t - ζ)) (s : ℝ)
      rw [mul_zero, mul_one] at this
      rw [← this, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun t _ => by
        simp only [Complex.real_smul, mul_div_assoc]
    rw [exp_add, exp_log h0, ← e2, e1]
    simp only [mul_one, mul_zero]
    field_simp

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {j : RelatorGroup g →* SL(2, ℝ)}

/-- **The relator polygon of a point of Teichmüller space winds once round the surface.** -/
theorem sum_logChange_relatorEdge (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall ζ r ⊆ upperHalfPlaneSet)
    (hfar : ∀ γ l, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (j γ) (relatorEdge h j l t)) ζ)
    {S : Finset (RelatorGroup g)} (hS : ∀ l, ∀ z ∈ coneSet Complex.I (relatorEdge h j l), ∀ γ,
      moebius (j γ) z ∈ Metric.closedBall ζ r → γ ∈ S) :
    ∑ l, ∑ γ ∈ S, logChange (fun t : I => moebius (j γ) (relatorEdge h j l t) - ζ) =
      2 * Real.pi * Complex.I := by
  have hI : Complex.I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have he := fun l => isEdge_relatorEdge h j l
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1⟩ := hp.exists_cutoff
  have hχ' : IsCutoff j χ := ⟨hχ, hχc, hχU, hχ0, hχ1⟩
  obtain ⟨k, hk, hkr, hks, hki⟩ := exists_smoothPole ζ hr
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hkd : ContDiff ℝ 1 (dzbar k) := by
    have := (StableMappingClass.Moduli.contDiffOn_wirtinger isOpen_univ hk.contDiffOn).2
    rw [← dzbar_eq_wirtingerBar] at this
    exact (contDiffOn_univ.1 this).of_le (by norm_num)
  have hkc : HasCompactSupport (dzbar k) :=
    (isCompact_closedBall ζ r).of_isClosed_subset (isClosed_tsupport _) hks
  obtain ⟨h1, h2, h3⟩ := hχ'.densitySum_spec hp hkd hkc (hks.trans hball)
  have hdeg := sum_coneIntegral_eq_integral hg hh hj hp hχ' h1 h2
  rw [h3, hki, ← coneFunctional_eq he hI hS hkd.continuous hks, coneFunctional,
    Finset.sum_comm] at hdeg
  rw [Finset.sum_comm, show (2 * Real.pi * Complex.I : ℂ) = 2 * Complex.I * Real.pi by ring, ← hdeg,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  -- Stokes' formula for the translate of the pole
  set q : ℂ → ℂ := fun w => deriv (moebius (j γ)) w * k (moebius (j γ) w) with hq
  have hqd : ContDiffOn ℝ 1 q upperHalfPlaneSet :=
    ((((differentiableOn_halfPlane_moebius (j γ)).deriv isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet).restrict_scalars ℝ).mul
      (hk1.comp_contDiffOn ((contDiffOn_moebius (j γ)).of_le (by norm_num)))
  rw [Finset.mul_sum, ← add_zero (∑ l, logChange _), ← sum_relatorCorner_sub (ι := j) (g := g)
    (rayIntegral Complex.I q), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← coneIntegral_congr fun z hz => dzbar_deriv_mul_comp (j γ)
    (hk1.differentiable one_ne_zero) ((he l).coneSet_subset hI hz), (he l).cone_stokes hI hqd,
    (relatorEdge_ends hj l).1, (relatorEdge_ends hj l).2, add_sub_assoc]
  congr 1
  refine (logChange_sub_eq_integral ((he l).moved (j γ)) fun t ht =>
    dist_pos.1 (hr.trans (hfar γ l t ht))).trans (intervalIntegral.integral_congr fun t ht => ?_)
  rw [uIcc_of_le zero_le_one] at ht
  simp only [hq, hkr _ (hfar γ l t ht).le, movedPath, movedPathDeriv]
  ring

/-- The points of a circle. -/
theorem circle_mem_closedBall (c : ℂ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    c + s * exp (2 * Real.pi * t * Complex.I) ∈ Metric.closedBall c s := by
  rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs,
    show (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; rfl,
    norm_exp_ofReal_mul_I, mul_one]

/-- The logarithm of a function without zeros on a disc does not change round its boundary. -/
theorem logChange_circle_eq_zero {c : ℂ} {s : ℝ} (hs : 0 ≤ s) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall c s)) (hF0 : ∀ z ∈ Metric.closedBall c s, F z ≠ 0) :
    logChange (fun t : I => F (c + s * exp (2 * Real.pi * (t : ℝ) * Complex.I))) = 0 := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_continuousOn_log_of_starConvex
    ((convex_closedBall c s).starConvex (Metric.mem_closedBall_self hs))
    (Metric.mem_closedBall_self hs) hF hF0
  rw [logChange_eq (hℓ.comp_continuous (by fun_prop) fun t : I => circle_mem_closedBall c hs t)
    fun t => h _ (circle_mem_closedBall c hs t)]
  simp [exp_two_pi_mul_I]

/-- Round a small circle about `c` the logarithm of `a z - ζ`, for a Moebius transformation `a`,
changes by `2πi` if `a c = ζ` and by `0` otherwise. -/
theorem logChange_moebius_circle (a : SL(2, ℝ)) {c ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (hU : Metric.closedBall c s ⊆ upperHalfPlaneSet)
    (h : ∀ z ∈ Metric.closedBall c s, moebius a z = ζ → z = c) :
    logChange (fun t : I => moebius a (c + s * exp (2 * Real.pi * (t : ℝ) * Complex.I)) - ζ) =
      if moebius a c = ζ then 2 * Real.pi * Complex.I else 0 := by
  have hc := hU (Metric.mem_closedBall_self hs.le)
  split_ifs with hac
  · set D : ℂ → ℂ := fun z => (((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) * ((a 1 0 : ℂ) * c + (a 1 1 : ℂ)))⁻¹
    have hD : ∀ z ∈ Metric.closedBall c s,
        ((a 1 0 : ℂ) * z + (a 1 1 : ℂ)) * ((a 1 0 : ℂ) * c + (a 1 1 : ℂ)) ≠ 0 := fun z hz =>
      mul_ne_zero (denom_moebius_ne_zero a (hU hz)) (denom_moebius_ne_zero a hc)
    have hDc : ContinuousOn D (Metric.closedBall c s) :=
      ContinuousOn.inv₀ (by fun_prop) hD
    have e1 : (fun t : I => moebius a (c + s * exp (2 * Real.pi * (t : ℝ) * Complex.I)) - ζ) =
        fun t : I => s * exp (2 * Real.pi * Complex.I * (t : ℝ)) *
          D (c + s * exp (2 * Real.pi * (t : ℝ) * Complex.I)) := funext fun t => by
      rw [← hac, moebius_sub a (denom_moebius_ne_zero a (hU (circle_mem_closedBall c hs.le t)))
          (denom_moebius_ne_zero a hc),
        add_sub_cancel_left, div_eq_mul_inv, mul_right_comm (2 * Real.pi : ℂ) Complex.I]
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hDt : Continuous fun t : I => D (c + s * exp (2 * Real.pi * (t : ℝ) * Complex.I)) :=
      hDc.comp_continuous (by fun_prop) fun t => circle_mem_closedBall c hs.le t
    have h1 := logChange_mul (γ := fun t : I => s * exp (2 * Real.pi * Complex.I * (t : ℝ)))
      (by fun_prop) (fun t => mul_ne_zero hs' (exp_ne_zero _)) hDt
      fun t => inv_ne_zero (hD _ (circle_mem_closedBall c hs.le t))
    rw [e1, h1, logChange_circle_eq_zero hs.le hDc fun z hz => inv_ne_zero (hD z hz), add_zero,
      logChange_const_mul hs' (by fun_prop) fun t => exp_ne_zero _, logChange_exp_two_pi]
  · exact logChange_circle_eq_zero hs.le
      (((differentiableOn_halfPlane_moebius a).continuousOn.mono hU).sub continuousOn_const)
      fun z hz e => hac (h z hz (sub_eq_zero.1 e) ▸ sub_eq_zero.1 e)

end LaszloTransport
