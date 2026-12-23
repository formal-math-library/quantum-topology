/-
The complex border of a class frames the switched operator between two scalars.
-/
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.AxisEnd
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Injective
import Canon.Lemmas.FloerApplications.Taubes.CanonicalFraming
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# The scalar end

A gauge `exp w` with bounded `w` carries the switched operator between the scalars `q` and `σ` to
one whose potential depends on the axis alone.  So its cokernel is no larger, and its kernel no
smaller, than the added unknowns and equations of the border, which is injective.

## Main results

* `GaugeAnalysis.isSwitched_switchedPotential`.
* `GaugeAnalysis.isFraming_endBorder_scalar`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter SingularInstanton FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

variable {q σ : ℝ → ℝ}

/-- The switched potential to a scalar has the properties of a switched potential. -/
theorem isSwitched_switchedPotential {S : ℝ → ℂ →L[ℝ] ℂ} (hS : ContDiff ℝ ∞ S)
    (hSp : Function.Periodic S 1) (hSs : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (hσ : ContDiff ℝ ∞ σ) (hσp : Function.Periodic σ 1) :
    IsSwitched (switchedPotential S fun t => (σ t : ℂ) • ContinuousLinearMap.id ℝ ℂ) S σ where
  smooth := by
    have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (-q.1) :=
      Real.smoothTransition.contDiff.comp contDiff_fst.neg
    exact ((contDiff_const.sub hχ).smul (hS.comp contDiff_snd)).add
      (hχ.smul ((Complex.ofRealCLM.contDiff.comp (hσ.comp contDiff_snd)).smul contDiff_const))
  periodic s t := by simp only [switchedPotential, hSp t, hσp t]
  symm s t v w := by
    simp only [switchedPotential, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hSs,
      smul_eq_mul, ← Complex.real_smul]
  pos s hs t := ContinuousLinearMap.ext fun z => by
    simp [switchedPotential, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
  neg s hs t := ContinuousLinearMap.ext fun z => by
    simp [switchedPotential, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -s by linarith)]

/-- A primitive of a periodic function less its mean is periodic. -/
theorem periodic_primitive_sub_mean (hq : Continuous q) (hp : Function.Periodic q 1) :
    Function.Periodic (fun t => (∫ x in (0 : ℝ)..t, q x) - mean q * t) 1 := fun t => by
  show (∫ x in (0 : ℝ)..(t + 1), q x) - mean q * (t + 1) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 t)
    (hq.intervalIntegrable t (t + 1)), hp.intervalIntegral_add_eq t 0, zero_add, mean]
  ring

/-- The potential of the axis to which the gauge leads. -/
def axisPotential (q σ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (-s)) * mean q + Real.smoothTransition (-s) * mean σ

/-- The gauge of a scalar end: a bounded field that takes the potential to one of the axis. -/
theorem exists_gauge (hq : ContDiff ℝ ∞ q) (hqp : Function.Periodic q 1) (hσ : ContDiff ℝ ∞ σ)
    (hσp : Function.Periodic σ 1) :
    ∃ w : CylinderField, IsPeriodicField w ∧ (∃ C, ∀ s t, ‖w s t‖ ≤ C) ∧
      ∀ s t, dbarField w s t = (axisPotential q σ s : ℂ) -
        (((1 - Real.smoothTransition (-s)) * q t + Real.smoothTransition (-s) * σ t : ℝ) : ℂ) := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (-s)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp contDiff_neg
  set A : ℝ → ℝ := fun t => (∫ x in (0 : ℝ)..t, q x) - mean q * t
  set B : ℝ → ℝ := fun t => (∫ x in (0 : ℝ)..t, σ x) - mean σ * t
  have hA : ContDiff ℝ ∞ A := (contDiff_primitive hq).sub (contDiff_const.mul contDiff_id)
  have hB : ContDiff ℝ ∞ B := (contDiff_primitive hσ).sub (contDiff_const.mul contDiff_id)
  have hAd : ∀ t, HasDerivAt A (q t - mean q) t := fun t =>
    ((hq.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.fun_sub
      ((hasDerivAt_id t).const_mul (mean q))).congr_deriv (by simp)
  have hBd : ∀ t, HasDerivAt B (σ t - mean σ) t := fun t =>
    ((hσ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.fun_sub
      ((hasDerivAt_id t).const_mul (mean σ))).congr_deriv (by simp)
  have hper : ∀ t, A (t + 1) = A t ∧ B (t + 1) = B t := fun t =>
    ⟨periodic_primitive_sub_mean hq.continuous hqp t,
      periodic_primitive_sub_mean hσ.continuous hσp t⟩
  let G : CylinderField := fun s t => Complex.I * (((1 - χ s) * A t + χ s * B t : ℝ) : ℂ)
  have hG : IsPeriodicField G :=
    ⟨contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.sub (hχ.comp contDiff_fst)).mul (hA.comp contDiff_snd)).add
        ((hχ.comp contDiff_fst).mul (hB.comp contDiff_snd)))),
      fun s t => by simp only [G, (hper t).1, (hper t).2]⟩
  let F : CylinderField := fun s t => -timeDerivative G s t
  have hFp : IsPeriodicField F :=
    ⟨hG.timeDerivative.smooth.neg, fun s t => by simp only [F, hG.timeDerivative.periodic s t]⟩
  have hG1 : ∀ s t, timeDerivative G s t =
      Complex.I * ((deriv χ s * (B t - A t) : ℝ) : ℂ) := fun s t =>
    (((((hχ.differentiable (by simp) s).hasDerivAt.const_sub 1).mul_const (A t)).fun_add
      ((hχ.differentiable (by simp) s).hasDerivAt.mul_const (B t))).ofReal_comp.const_mul
        Complex.I).deriv.trans (by push_cast; ring)
  have hF0 : ∀ s, 0 < s ∨ s < -1 → ∀ t, F s t = 0 := fun s hs t => by
    have h : deriv χ s = 0 := by
      rcases hs with hs | hs
      · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hs] with y hy
            using Real.smoothTransition.zero_of_nonpos (by linarith [mem_Ioi.1 hy]))).deriv
      · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Iio_mem_nhds hs] with y hy
            using Real.smoothTransition.one_of_one_le (by linarith [mem_Iio.1 hy]))).deriv
    simp only [F, hG1, h, zero_mul, Complex.ofReal_zero, mul_zero, neg_zero]
  have hF : F ∈ cylinderFields :=
    mem_cylinderFields_of_ends hFp 2 one_pos (C := 0)
      (fun s hs t => by simp [hF0 s (Or.inl (by linarith)) t])
      fun η hη => ⟨0, fun s hs t => by simp [hF0 s (Or.inr (by linarith)) t]⟩
  obtain ⟨W, ⟨hW, hWe⟩, -⟩ := existsUnique_cylinderFields 0 hF
  have hWp := isPeriodicField_of_mem hW
  have hWd : ∀ s t, dbarField W s t = F s t := fun s t => by
    have := congrFun (congrFun hWe s) t
    rw [cylinderOperator_scalar, Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this
  obtain ⟨h, hh, hWh⟩ := exists_disc_of_left (σ := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
    hWp (a := -1) (fun s hs t => by simp [hWd, hF0 s (Or.inr hs) t]) fun η hη => by
      obtain ⟨C, hC⟩ := hW.2.2.2 η hη
      exact ⟨C, fun s hs t => hC s (by linarith) t⟩
  have hdeg : leftDegree (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [leftDegree, mean]
  refine ⟨fun s t => G s t + W s t, ⟨hG.smooth.add hWp.smooth,
    fun s t => by simp only [hG.periodic s t, hWp.periodic s t]⟩, ?_, fun s t => ?_⟩
  · obtain ⟨CG, hCG⟩ := hG.exists_bound 1
    obtain ⟨CW, hCW⟩ := hWp.exists_bound 2
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ)
      (Real.exp (2 * Real.pi * -2))).exists_bound_of_continuousOn (hh.continuousOn.mono
        (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))))
    obtain ⟨-, -, ⟨δ, hδ, D, hD⟩, -⟩ := id hW
    refine ⟨CG + max (max CW K) D, fun s t => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rcases le_or_gt |s| 1 with hs | hs
      · exact hCG s t hs
      · rcases lt_abs.1 hs with hs | hs
        · have e : G s t = G 1 t := by
            simp [G, χ, Real.smoothTransition.zero_of_nonpos (show -s ≤ 0 by linarith),
              Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
          rw [e]
          exact hCG 1 t (by simp)
        · have e : G s t = G (-1) t := by
            simp [G, χ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -s by linarith)]
          rw [e]
          exact hCG (-1) t (by simp)
    · rcases le_or_gt |s| 2 with hs | hs
      · exact (hCW s t hs).trans (le_max_of_le_left (le_max_left _ _))
      · rcases lt_abs.1 hs with hs | hs
        · refine (hD s (by linarith) t).trans (le_max_of_le_right ?_)
          exact mul_le_of_le_one_right
            (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD 0 le_rfl 0)) (Real.exp_pos _))
            (Real.exp_le_one_iff.2 (by nlinarith))
        · refine le_max_of_le_left (le_max_of_le_right ?_)
          have hz : discPoint s t ∈ Metric.closedBall (0 : ℂ) (Real.exp (2 * Real.pi * -2)) := by
            rw [mem_closedBall_zero_iff, norm_discPoint]
            exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
          rw [hWh s (by linarith) t, hdeg, leftMode_const]
          simpa using hK _ hz
  · rw [dbarField_add hG hWp, hWd]
    have e : circleDerivative G s t =
        Complex.I * (((1 - χ s) * (q t - mean q) + χ s * (σ t - mean σ) : ℝ) : ℂ) :=
      ((((hAd t).const_mul (1 - χ s)).fun_add
        ((hBd t).const_mul (χ s))).ofReal_comp.const_mul Complex.I).deriv
    simp only [F, dbarField, e, axisPotential, χ]
    push_cast
    linear_combination ((1 - (Real.smoothTransition (-s) : ℂ)) * ((q t : ℂ) - (mean q : ℂ)) +
      (Real.smoothTransition (-s) : ℂ) * ((σ t : ℂ) - (mean σ : ℂ))) * Complex.I_mul_I

/-- Complex combinations as a real linear map into fields. -/
def fieldCombination {a : ℕ} (e : Fin a → CylinderField) : (Fin a → ℂ) →ₗ[ℝ] CylinderField where
  toFun c s t := ∑ j, c j * e j s t
  map_add' c d := by funext s t; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by funext s t; simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- Combinations of admitted fields are admitted. -/
theorem fieldCombination_mem {a : ℕ} {e : Fin a → CylinderField}
    (he : ∀ j, e j ∈ cylinderFields) (c : Fin a → ℂ) :
    fieldCombination e c ∈ cylinderSubmodule := by
  have h : fieldCombination e c = ∑ j, fun s t => c j * e j s t := by
    funext s t; simp [fieldCombination, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ =>
    mul_mem_cylinderFields (g := fun _ _ => c j) ⟨contDiff_const, fun _ _ => rfl⟩
      (fun _ _ => le_rfl) (he j)

/-- A periodic field on a bounded part of the axis is admitted. -/
theorem cutoff_mem {f : CylinderField} (hf : IsPeriodicField f) :
    (fun s t => ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) * f s t)
      ∈ cylinderFields := by
  have hθ : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (s + 3) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have h0 : ∀ s, -2 < s ∨ s < -3 → deriv (fun s' => Real.smoothTransition (s' + 3)) s = 0 := by
    rintro s (hs | hs)
    · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hs] with y hy
          using Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hy]))).deriv
    · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hs] with y hy
          using Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hy]))).deriv
  exact mem_cylinderFields_of_ends (isPeriodicField_axis_mul
    (contDiff_infty_iff_deriv.1 hθ).2 hf) 4 one_pos (C := 0)
    (fun s hs t => by simp [h0 s (Or.inl (by linarith))])
    fun η hη => ⟨0, fun s hs t => by simp [h0 s (Or.inr (by linarith))]⟩

private theorem divNat_part {n : ℕ} (a : Fin n) (x : Fin 2) :
    (finProdFinEquiv (a, x)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

/-- The complex border of the class of `q` frames the switched operator between `q` and `σ`. -/
theorem isFraming_endBorder_scalar (hq : ContDiff ℝ ∞ q) (hqp : Function.Periodic q 1)
    (hσ : ContDiff ℝ ∞ σ) (hσp : Function.Periodic σ 1)
    (hn : ∀ n : ℤ, mean q ≠ 2 * Real.pi * n)
    (hk : RotatesBelow (fun t => (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      ⌊mean q / (2 * Real.pi)⌋) :
    (endBorder σ ⌊mean q / (2 * Real.pi)⌋).IsFraming
      (cylinderOperator (switchedPotential (fun t => (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ)
        fun t => (σ t : ℂ) • ContinuousLinearMap.id ℝ ℂ))
      cylinderFields cylinderFields cylinderForms := by
  set k := ⌊mean q / (2 * Real.pi)⌋
  set V := switchedPotential (fun t => (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ)
    fun t => (σ t : ℂ) • ContinuousLinearMap.id ℝ ℂ
  set a := (leftDegree σ - (k + 1)).toNat with ha
  set b := (k + 1 - leftDegree σ).toNat with hb
  have hV : IsSwitched V (fun t => (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ) σ :=
    isSwitched_switchedPotential ((Complex.ofRealCLM.contDiff.comp hq).smul contDiff_const)
      (fun t => by simp only [hqp t]) (fun t v w => by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← Complex.real_smul,
          real_inner_smul_left, real_inner_smul_right]) hσ hσp
  have hD : IsLinearMap ℝ fun u : cylinderSubmodule => cylinderOperator V u :=
    IsLinearOn.isLinearMap (U0 := cylinderSubmodule) (isLinearOn_cylinderOperator V)
  obtain ⟨w, hw, ⟨C, hC⟩, hwd⟩ := exists_gauge hq hqp hσ hσp
  set ρ := axisPotential q σ
  have hρ : ContDiff ℝ ∞ ρ :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_neg)).mul
      contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_neg).mul contDiff_const)
  have hρp : ∀ s ≥ 0, ρ s = mean q := fun s hs => by
    simp [ρ, axisPotential, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hs)]
  have hρm : ∀ s ≤ -1, ρ s = mean σ := fun s hs => by
    simp [ρ, axisPotential, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -s by linarith)]
  let g : CylinderField := fun s t => Complex.exp (w s t)
  have hg : IsPeriodicField g :=
    ⟨hw.smooth.cexp, fun s t => by simp only [g, hw.periodic s t]⟩
  have hgb : ∀ s t, ‖g s t‖ ≤ Real.exp C := fun s t => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hC s t))
  let g' : CylinderField := fun s t => Complex.exp (-w s t)
  have hg' : IsPeriodicField g' :=
    ⟨hw.smooth.neg.cexp, fun s t => by simp only [g', hw.periodic s t]⟩
  have hgb' : ∀ s t, ‖g' s t‖ ≤ Real.exp C := fun s t => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_neg _).trans_le (hC s t)))
  have hgauge : ∀ v, IsPeriodicField v → ∀ s t, cylinderOperator V (fun s t => g s t * v s t) s t =
      g s t * (dbarField v s t + (ρ s : ℂ) * v s t) := fun v hv s t => by
    show dbarField (fun s t => g s t * v s t) s t + V s t (g s t * v s t) = _
    have h1 := (hw.hasDerivAt_fst s t).differentiableAt.hasDerivAt.cexp
    have h2 := (hw.hasDerivAt_snd s t).differentiableAt.hasDerivAt.cexp
    have e : dbarField g s t = g s t * dbarField w s t := by
      simp only [g, dbarField, timeDerivative, circleDerivative, h1.deriv, h2.deriv]
      ring
    rw [dbarField_mul h1.differentiableAt h2.differentiableAt
      (hv.hasDerivAt_fst s t).differentiableAt (hv.hasDerivAt_snd s t).differentiableAt, e, hwd,
      show V s t (g s t * v s t) =
        (((1 - Real.smoothTransition (-s)) * q t + Real.smoothTransition (-s) * σ t : ℝ) : ℂ) *
          (g s t * v s t) by
        simp only [V, switchedPotential, add_apply, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, Complex.real_smul]
        push_cast
        ring]
    ring
  let e₁ : Fin a → CylinderField := fun j s t =>
    ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) *
      leftMode σ (k + 1 + (j : ℕ)) s t
  have he₁ : ∀ j, e₁ j ∈ cylinderFields := fun j =>
    cutoff_mem (isPeriodicField_leftMode hσ hσp _)
  let e₂ : Fin a → CylinderField := fun j s t =>
    g s t * (((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) *
      axisMode ρ (k + 1 + (j : ℕ)) s t)
  have he₂ : ∀ j, e₂ j ∈ cylinderFields := fun j =>
    mul_mem_cylinderFields hg hgb (cutoff_mem (isPeriodicField_axisMode hρ _))
  have hχc : ∀ s, deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s =
      ((deriv (fun s' => Real.smoothTransition (s' + 3)) s : ℝ) : ℂ) := fun s =>
    (((Real.smoothTransition.contDiff (n := 1).comp (contDiff_id.add contDiff_const)).differentiable
      one_ne_zero s).hasDerivAt.ofReal_comp).deriv
  have hψ : ∀ p : Fin (endBorder σ k).m → ℝ, (∑ i, p i • (endBorder σ k).ψ i) =
      fieldCombination e₁ (pairNumber (a := a) p) := fun p => funext₂ fun s t =>
    (sum_endBorder_ψ p s t).trans (by
      rw [hχc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
  have hinj := endBorder_injective hV hk
  have hzero : ∀ u ∈ cylinderFields, ∀ c : Fin a → ℂ,
      cylinderOperator V u + fieldCombination e₁ c = 0 → (∀ i : Fin b, u (-3) ((i : ℕ) / (b : ℝ)) = 0) →
      u = 0 ∧ c = 0 := fun u hu c h1 h2 => by
    let p : Fin (endBorder σ k).m → ℝ := fun i : Fin (a * 2) =>
      if (i.modNat : ℕ) = 0 then (c i.divNat).re else (c i.divNat).im
    have hpc : pairNumber (a := a) p = c := funext fun j => by
      simp [pairNumber, p, divNat_part, Complex.re_add_im]
    have h := hinj (u, p) hu (Prod.ext ?_ ?_)
    · refine ⟨congrArg Prod.fst h, hpc ▸ ?_⟩
      rw [show p = 0 from congrArg Prod.snd h]
      exact funext pairNumber_zero
    · show cylinderOperator V u + ∑ i, p i • (endBorder σ k).ψ i = 0
      rw [hψ, hpc, h1]
    · show (endBorder σ k).Q u + (endBorder σ k).M.mulVec p = 0
      rw [mulVec_endBorder, add_zero, endBorder_Q_eq_iff]
      exact fun i => (h2 i).trans (pairNumber_zero i).symm
  -- the cokernel
  let L : cylinderSubmodule →ₗ[ℝ] CylinderField := IsLinearMap.mk' _ hD
  let R : Submodule ℝ CylinderField := LinearMap.range L
  have hcok : ∀ f ∈ cylinderFields, ∃ u ∈ cylinderFields, ∃ c : Fin a → ℂ,
      cylinderOperator V u + fieldCombination e₂ c = f := fun f hf => by
    obtain ⟨v, hv, c, hvc⟩ := exists_solution_add_axisMode hρ hρp hρm hn
      (mul_mem_cylinderFields hg' hgb' hf)
    refine ⟨fun s t => g s t * v s t, mul_mem_cylinderFields hg hgb hv, -c, funext₂ fun s t => ?_⟩
    show _ + ∑ j : Fin a, -c j * e₂ j s t = _
    have hgg : g s t * g' s t = 1 := by simp [g, g', ← Complex.exp_add]
    rw [hgauge v (isPeriodicField_of_mem hv), hvc, mul_add, ← mul_assoc, hgg, one_mul, add_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine add_eq_left.2 ?_
    exact (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin a)))).symm.trans
      (Finset.sum_eq_zero fun j _ => by simp only [e₂]; ring)
  let π := R.mkQ
  have hsurj₂ : ∀ f ∈ cylinderFields, ∃ c, π (fieldCombination e₂ c) = π f := fun f hf => by
    obtain ⟨u, hu, c, e⟩ := hcok f hf
    refine ⟨c, ((Submodule.Quotient.eq R).2 ?_).symm⟩
    exact ⟨⟨u, hu⟩, (eq_sub_of_add_eq e)⟩
  have hsurj₁ : ∀ f ∈ cylinderFields, ∃ c, π (fieldCombination e₁ c) = π f := fun f hf => by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · obtain ⟨c, hc⟩ := hsurj₂ f hf
      have hz : ∀ (e : Fin a → CylinderField), fieldCombination e c = 0 := fun e =>
        funext₂ fun s t => Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin a)))
          fun j _ => absurd j.2 (by omega)
      exact ⟨c, by rw [hz] at hc ⊢; exact hc⟩
    · let P₂ := π ∘ₗ fieldCombination e₂
      let T := LinearMap.range P₂
      let P₁ : (Fin a → ℂ) →ₗ[ℝ] T := LinearMap.codRestrict T (π ∘ₗ fieldCombination e₁)
        fun c => (hsurj₂ _ (fieldCombination_mem he₁ c)).imp fun _ h => h
      have hP₁ : Function.Injective P₁ := (injective_iff_map_eq_zero _).2 fun c hc => by
        obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero R).1 (congrArg Subtype.val hc :)
        refine (hzero (-(u : CylinderField)) (cylinderSubmodule.neg_mem u.2) c ?_ fun i =>
          absurd i.2 (by omega)).2
        show L (-u) + _ = 0
        rw [map_neg, hu]
        exact neg_add_cancel _
      have hT : Module.finrank ℝ (Fin a → ℂ) = Module.finrank ℝ T :=
        le_antisymm (LinearMap.finrank_le_finrank_of_injective hP₁) P₂.finrank_range_le
      obtain ⟨c, hc⟩ := hsurj₂ f hf
      obtain ⟨c', hc'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hT).1 hP₁
        ⟨P₂ c, ⟨c, rfl⟩⟩
      exact ⟨c', (congrArg Subtype.val hc').trans hc⟩
  -- the kernel
  have hker : ∀ y : Fin b → ℂ, ∃ u ∈ cylinderFields, cylinderOperator V u = 0 ∧
      ∀ i : Fin b, u (-3) ((i : ℕ) / (b : ℝ)) = y i := fun y => by
    let e₃ : Fin b → CylinderField := fun j s t => g s t * axisMode ρ (leftDegree σ + (j : ℕ)) s t
    have he₃ : ∀ j, e₃ j ∈ cylinderFields := fun j =>
      mul_mem_cylinderFields hg hgb (axisMode_mem hρ hρp hρm hn
        (le_add_of_nonneg_right (Int.natCast_nonneg _)) (by
          have := j.2
          omega))
    have h0 : ∀ d, cylinderOperator V (fieldCombination e₃ d) = 0 := fun d => funext₂ fun s t => by
      obtain ⟨hp, hd⟩ := sum_axisMode hρ d fun j : Fin b => leftDegree σ + (j : ℕ)
      have e : fieldCombination e₃ d =
          fun s t => g s t * ∑ j : Fin b, d j * axisMode ρ (leftDegree σ + (j : ℕ)) s t :=
        funext₂ fun s t => by
          simp only [fieldCombination, LinearMap.coe_mk, AddHom.coe_mk, e₃, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hgauge _ hp, hd]
      simp
    let N : (Fin b → ℂ) →ₗ[ℝ] Fin b → ℂ :=
      LinearMap.pi fun i => (LinearMap.proj ((i : ℕ) / (b : ℝ))).comp
        ((LinearMap.proj (-3)).comp (fieldCombination e₃))
    have hN : Function.Injective N := (injective_iff_map_eq_zero _).2 fun d hd => by
      have he := (hzero _ (fieldCombination_mem he₃ d) 0 (by rw [h0, map_zero, add_zero])
        fun i => congrFun hd i).1
      refine funext (coeff_eq_zero_of_pow_mul_eq d (h := fun _ => 0) continuousAt_const ?_)
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      obtain ⟨s, t, rfl⟩ : ∃ s t, discPoint s t = z := by
        refine ⟨Real.log ‖z‖ / (2 * Real.pi), Complex.arg z / (2 * Real.pi), ?_⟩
        rw [discPoint_eq_exp]
        conv_rhs => rw [← Complex.exp_log hz]
        congr 1
        rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]
        push_cast
        field_simp
      have e := congrFun (congrFun he s) t
      have hne : g s t * axisMode ρ (leftDegree σ) s t ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
          (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (zpow_ne_zero _ hz))
      rw [mul_zero]
      refine ((mul_eq_zero.1 (?_ : g s t * axisMode ρ (leftDegree σ) s t *
        ∑ j : Fin b, d j * discPoint s t ^ (j : ℕ) = 0)).resolve_left hne).symm
      rw [show fieldCombination e₃ d s t = ∑ j, d j * e₃ j s t from rfl,
        show (0 : CylinderField) s t = 0 from rfl] at e
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e₃, axisMode_add (leftDegree σ), zpow_natCast]
      ring
    obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.1 hN y
    exact ⟨_, fieldCombination_mem he₃ d, h0 d, fun i => congrFun hd i⟩
  have hval : ∀ i : Fin (b * 2), ∃ (t : ℝ) (l : ℂ →L[ℝ] ℝ),
      ∀ u, (endBorder σ k).Q u i = l (u (-3) t) := fun i => by
    by_cases h : (i.modNat : ℕ) = 0
    · exact ⟨(i.divNat : ℕ) / (b : ℝ), Complex.reCLM, fun u => if_pos h⟩
    · exact ⟨(i.divNat : ℕ) / (b : ℝ), Complex.imCLM, fun u => if_neg h⟩
  have hadd : ∀ u ∈ cylinderFields, ∀ v ∈ cylinderFields,
      (endBorder σ k).Q (u + v) = (endBorder σ k).Q u + (endBorder σ k).Q v := fun u _ v _ =>
    funext fun i => by
      obtain ⟨t, l, hl⟩ := hval i
      simp [hl]
  refine ⟨fun i => ?_, fun i => ?_, hadd, fun c u _ => funext fun i => ?_, fun f hf y => ?_⟩
  · by_cases h : ((i : Fin (a * 2)).modNat : ℕ) = 0
    · rw [show (endBorder σ k).ψ i = e₁ (i : Fin (a * 2)).divNat from
        (if_pos h).trans (funext₂ fun s t => by simp only [e₁, hχc])]
      exact he₁ _
    · rw [show (endBorder σ k).ψ i = rotateField (e₁ (i : Fin (a * 2)).divNat) from
        (if_neg h).trans (funext₂ fun s t => by simp only [e₁, hχc]; rfl)]
      exact rotateField_mem (he₁ _)
  · obtain ⟨t, l, hl⟩ := hval i
    exact ⟨-3, t, l, funext hl⟩
  · obtain ⟨t, l, hl⟩ := hval i
    simp only [Pi.smul_apply, hl, map_smul, smul_eq_mul]
  · obtain ⟨c, hc⟩ := hsurj₁ f hf
    obtain ⟨u₀, hu₀⟩ := (Submodule.Quotient.eq R).1 hc.symm
    obtain ⟨u₁, hu₁, h₁, h₁'⟩ := hker fun i =>
      pairNumber (a := b) y i - (u₀ : CylinderField) (-3) ((i : ℕ) / (b : ℝ))
    let p : Fin (endBorder σ k).m → ℝ := fun i : Fin (a * 2) =>
      if (i.modNat : ℕ) = 0 then (c i.divNat).re else (c i.divNat).im
    have hpc : pairNumber (a := a) p = c := funext fun j => by
      simp [pairNumber, p, divNat_part, Complex.re_add_im]
    refine ⟨((u₀ : CylinderField) + u₁, p), ⟨cylinderSubmodule.add_mem u₀.2 hu₁, ?_⟩,
      fun x ⟨hx, hxe⟩ => ?_⟩
    · refine Prod.ext ?_ ?_
      · show cylinderOperator V ((u₀ + ⟨u₁, hu₁⟩ : cylinderSubmodule) : CylinderField) +
          ∑ i, p i • (endBorder σ k).ψ i = f
        rw [hD.map_add, hψ, hpc, show cylinderOperator V ((⟨u₁, hu₁⟩ : cylinderSubmodule) :
          CylinderField) = 0 from h₁, add_zero,
          show cylinderOperator V (u₀ : CylinderField) = f - fieldCombination e₁ c from hu₀,
          sub_add_cancel]
      · show (endBorder σ k).Q ((u₀ : CylinderField) + u₁) + (endBorder σ k).M.mulVec p = y
        rw [mulVec_endBorder, add_zero, endBorder_Q_eq_iff]
        intro i
        show (u₀ : CylinderField) (-3) ((i : ℕ) / (b : ℝ)) + u₁ (-3) ((i : ℕ) / (b : ℝ)) = _
        rw [h₁' i, add_sub_cancel]
    · obtain ⟨u, p'⟩ := x
      have key : cylinderOperator V ((u₀ : CylinderField) + u₁) = f - fieldCombination e₁ c := by
        show cylinderOperator V ((u₀ + ⟨u₁, hu₁⟩ : cylinderSubmodule) : CylinderField) = _
        rw [hD.map_add, show cylinderOperator V ((⟨u₁, hu₁⟩ : cylinderSubmodule) :
          CylinderField) = 0 from h₁, add_zero]
        exact hu₀
      have h := hinj (u - ((u₀ : CylinderField) + u₁), p' - p)
        (cylinderSubmodule.sub_mem hx (cylinderSubmodule.add_mem u₀.2 hu₁)) (Prod.ext ?_ ?_)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
      · have e : cylinderOperator V u + ∑ i, p' i • (endBorder σ k).ψ i = f := congrArg Prod.fst hxe
        show cylinderOperator V (u - ((u₀ : CylinderField) + u₁)) +
          ∑ i, (p' - p) i • (endBorder σ k).ψ i = 0
        rw [show cylinderOperator V (u - ((u₀ : CylinderField) + u₁)) = _ from
          (IsLinearMap.mk' _ hD).map_sub ⟨u, hx⟩ (u₀ + ⟨u₁, hu₁⟩)]
        simp only [IsLinearMap.mk'_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [show cylinderOperator V ((u₀ + ⟨u₁, hu₁⟩ : cylinderSubmodule) : CylinderField) = _
          from key, hψ p, hpc, eq_sub_of_add_eq e]
        abel
      · show (endBorder σ k).Q (u - ((u₀ : CylinderField) + u₁)) +
          (endBorder σ k).M.mulVec (p' - p) = 0
        have e : (endBorder σ k).Q u + (endBorder σ k).M.mulVec p' = y := congrArg Prod.snd hxe
        rw [mulVec_endBorder, add_zero, endBorder_Q_eq_iff] at e ⊢
        intro i
        show u (-3) ((i : ℕ) / (b : ℝ)) - ((u₀ : CylinderField) (-3) ((i : ℕ) / (b : ℝ)) +
          u₁ (-3) ((i : ℕ) / (b : ℝ))) = _
        rw [h₁' i, e i, add_sub_cancel]
        exact (sub_self _).trans (pairNumber_zero i).symm

end GaugeAnalysis

end
