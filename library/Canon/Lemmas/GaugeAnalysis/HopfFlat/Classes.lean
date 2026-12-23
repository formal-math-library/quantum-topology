/-
The flat singular connections on the complement of the Hopf link with its arc form one gauge
class.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Monodromy
import Canon.Lemmas.GaugeAnalysis.InstantonChain.ChainClasses
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.InstantonFloer.HopfModel.Exists

/-!
# One gauge class of flat connections on the Hopf link with its arc

For the cone metric and without perturbation every critical point in the configuration space of
the flat model of the Hopf link with its arc is gauge equivalent to the model.  The holonomy of
such a connection around a small circle that links the arc is close to that of the model, which
is `-1`, and it is conjugate to the commutator of the monodromy, so the commutator is `-1`.  Two
unit quaternions with commutator `-1` are orthogonal imaginary units, and all such pairs are
conjugate.

## Main results

* `GaugeAnalysis.HopfFlat.gaugeRel_of_re_commutator`: connections with commutator `-1` are gauge
  equivalent.
* `GaugeAnalysis.HopfFlat.hopfModel_mem_criticalSet`: the model is a critical point.
* `GaugeAnalysis.HopfFlat.gaugeRel_of_mem_criticalSet`: any two critical points are gauge equivalent.
* `GaugeAnalysis.HopfFlat.gaugeRel_greatDisk`: the same for the disk of the unknot, whose `K♮` is the
  Hopf link.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace GaugeAnalysis.HopfFlat

variable {B B' : Form} {K₁ K₂ L₁ L₂ : ℍ[ℝ]}

/-- A unit imaginary quaternion has square `-1`. -/
theorem mul_self_of_re_eq_zero {K : ℍ[ℝ]} (hK : ‖K‖ = 1) (h : K.re = 0) : K * K = -1 := by
  have e := mul_star_of_norm_eq_one hK
  rw [Quaternion.star_eq_neg.2 h, mul_neg] at e
  rw [← neg_neg (K * K), e]

/-- Two unit quaternions that anticommute are imaginary. -/
theorem re_eq_zero_of_anticomm {K L : ℍ[ℝ]} (hL : ‖L‖ = 1) (h : K * L = -(L * K)) :
    K.re = 0 := by
  have e := mul_star_of_norm_eq_one hL
  have h1 : K = -(L * K * star L) := by rw [← neg_mul, ← h, mul_assoc, e, mul_one]
  have h2 := congrArg QuaternionAlgebra.re h1
  rw [Quaternion.re_neg, re_mul_comm (L * K), ← mul_assoc, star_mul_of_norm_eq_one hL,
    one_mul] at h2
  linarith

/-- Two pairs of anticommuting unit quaternions are conjugate. -/
theorem exists_conj (hK₁ : ‖K₁‖ = 1) (hK₂ : ‖K₂‖ = 1) (hL₁ : ‖L₁‖ = 1) (hL₂ : ‖L₂‖ = 1)
    (hK : K₁ * K₂ = -(K₂ * K₁)) (hL : L₁ * L₂ = -(L₂ * L₁)) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ K₁ * q = q * L₁ ∧ K₂ * q = q * L₂ := by
  have sK₁ := mul_self_of_re_eq_zero hK₁ (re_eq_zero_of_anticomm hK₂ hK)
  have sK₂ := mul_self_of_re_eq_zero hK₂ (re_eq_zero_of_anticomm hK₁ (by rw [hK, neg_neg]))
  have sL₁ := mul_self_of_re_eq_zero hL₁ (re_eq_zero_of_anticomm hL₂ hL)
  have sL₂ := mul_self_of_re_eq_zero hL₂ (re_eq_zero_of_anticomm hL₁ (by rw [hL, neg_neg]))
  obtain ⟨p, hp, hp₁⟩ : ∃ p : ℍ[ℝ], p ≠ 0 ∧ K₁ * p = p * L₁ := by
    by_cases h : K₁ * L₁ = 1
    · refine ⟨K₂, norm_ne_zero_iff.1 (by rw [hK₂]; exact one_ne_zero), ?_⟩
      have e : L₁ = -K₁ := by
        have := congrArg (fun x => K₁ * x) h
        simp only [← mul_assoc, sK₁, mul_one, neg_mul, one_mul] at this
        rw [← this, neg_neg]
      rw [e, mul_neg, hK]
    · refine ⟨1 - K₁ * L₁, sub_ne_zero.2 (Ne.symm h), ?_⟩
      rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, sK₁, mul_assoc, sL₁]
      simp only [neg_mul, one_mul, mul_neg, mul_one]
      abel
  set M := p * L₂ * p⁻¹
  have hM : M * M = -1 := by
    show p * L₂ * p⁻¹ * (p * L₂ * p⁻¹) = -1
    rw [show p * L₂ * p⁻¹ * (p * L₂ * p⁻¹) = p * (L₂ * L₂) * p⁻¹ by
      simp only [mul_assoc, inv_mul_cancel_left₀ hp], sL₂, mul_neg, mul_one, neg_mul,
      mul_inv_cancel₀ hp]
  have hK₁' : K₁ = p * L₁ * p⁻¹ := by rw [← hp₁, mul_assoc, mul_inv_cancel₀ hp, mul_one]
  have hKM : K₁ * M = -(M * K₁) := by
    rw [hK₁']
    simp only [M, mul_assoc, inv_mul_cancel_left₀ hp]
    rw [← mul_assoc L₁, hL, ← mul_assoc L₂]
    simp only [neg_mul, mul_neg]
  obtain ⟨q, hq, hq₁, hq₂⟩ : ∃ q : ℍ[ℝ], q ≠ 0 ∧ K₁ * q = q * K₁ ∧ K₂ * q = q * M := by
    by_cases h : K₂ * M = 1
    · refine ⟨K₁, norm_ne_zero_iff.1 (by rw [hK₁]; exact one_ne_zero), rfl, ?_⟩
      have e : M = -K₂ := by
        have := congrArg (fun x => K₂ * x) h
        simp only [← mul_assoc, sK₂, mul_one, neg_mul, one_mul] at this
        rw [← this, neg_neg]
      rw [e, mul_neg, hK, neg_neg]
    · refine ⟨1 - K₂ * M, sub_ne_zero.2 (Ne.symm h), ?_, ?_⟩
      · rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hK, neg_mul, mul_assoc, hKM,
          mul_neg, neg_neg, mul_assoc]
        simp only [M, mul_assoc]
      · rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, sK₂, mul_assoc, hM]
        simp only [neg_mul, one_mul, mul_neg, mul_one]
        abel
  have hn : ‖q * p‖ ≠ 0 := norm_ne_zero_iff.2 (mul_ne_zero hq hp)
  refine ⟨‖q * p‖⁻¹ • (q * p), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hq₁, mul_assoc, hp₁, mul_assoc]
  · rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hq₂]
    simp only [M, mul_assoc, inv_mul_cancel₀ hp, mul_one]

/-- Unit quaternions whose commutator has real part `-1` anticommute. -/
theorem anticomm_of_commutator (h₁ : ‖K₁‖ = 1) (h₂ : ‖K₂‖ = 1)
    (h : (star K₂ * star K₁ * K₂ * K₁).re = -1) : K₁ * K₂ = -(K₂ * K₁) := by
  have e : star K₂ * star K₁ * K₂ * K₁ = -1 :=
    eq_neg_one_of_re_eq (by simp [h₁, h₂]) h
  have e' := congrArg (fun x => K₁ * (K₂ * x)) e
  simp only [← mul_assoc] at e'
  rw [mul_assoc K₁ K₂, mul_star_of_norm_eq_one h₂, mul_one, mul_star_of_norm_eq_one h₁, one_mul,
    mul_neg, mul_one] at e'
  rw [e', neg_neg]

/-- Connections whose monodromies have commutator `-1` are gauge equivalent. -/
theorem gaugeRel_of_re_commutator (hre' : ∀ a, ∀ x ∈ greatHopf.complement, (B' a x).re = 0)
    {F F' : Fin 3 → ℍ[ℝ] → ℍ[ℝ]} (hF : IsMonodromy B F K₁ K₂) (hF' : IsMonodromy B' F' L₁ L₂)
    (h : (star K₂ * star K₁ * K₂ * K₁).re = -1) (h' : (star L₂ * star L₁ * L₂ * L₁).re = -1) :
    GaugeRel greatHopf.complement B B' := by
  obtain ⟨q, hq, h₁, h₂⟩ := exists_conj hF.norm_one hF.norm_two hF'.norm_one hF'.norm_two
    (anticomm_of_commutator hF.norm_one hF.norm_two h)
    (anticomm_of_commutator hF'.norm_one hF'.norm_two h')
  exact exists_gauge_of_conj hre' hF hF' hq h₁ h₂

/-- The standard loop around the arc is the circle of radius one. -/
theorem arcCircle_one : arcCircle 1 = fun τ => ‖arcLoop 1 τ‖⁻¹ • arcLoop 1 τ := by
  funext τ
  have e : ‖arcLoop 1 τ‖ = √(2 + 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (arcLoop 1 τ)), sq ‖_‖,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    congr 1
    simp [arcLoop, re_imUnit, imUnit_coords]
    linear_combination Real.sin_sq_add_cos_sq τ
  rw [e, arcCircle, arcLoop]
  simp only [one_mul, one_smul]

/-- The monodromy of the model has commutator `-1`. -/
theorem re_commutator_hopfModel {F : Fin 3 → ℍ[ℝ] → ℍ[ℝ]}
    (hF : IsMonodromy hopfModel F K₁ K₂) : (star K₂ * star K₁ * K₂ * K₁).re = -1 := by
  rw [← hF.re_holonomyAround_arcCircle smoothOn_hopfModel (fun a x _ => re_hopfModel a x)
    one_pos, arcCircle_one]
  exact re_holonomyAround_arcLoop (Or.inl rfl)

/-- The velocity of a circle around the arc has length at most its radius. -/
theorem norm_deriv_arcCircle_le {r : ℝ} (hr : 0 ≤ r) (τ : ℝ) : ‖deriv (arcCircle r) τ‖ ≤ r := by
  set k := (√(2 + r ^ 2))⁻¹
  have hk : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
  have h : HasDerivAt (arcCircle r)
      (k • ((r * -Real.sin τ) • imUnit 0 + (r * Real.cos τ) • imUnit 2)) τ := by
    have h1 := (((Real.hasDerivAt_cos τ).const_mul r).smul_const (imUnit 0)).const_add (1 : ℍ[ℝ])
    exact (((h1.add_const (imUnit 1)).add
      (((Real.hasDerivAt_sin τ).const_mul r).smul_const (imUnit 2))).const_smul k)
  rw [h.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
  have e : ‖(r * -Real.sin τ) • imUnit 0 + (r * Real.cos τ) • imUnit 2‖ = r := by
    rw [← Real.sqrt_sq (norm_nonneg (_ : ℍ[ℝ])), sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    conv_rhs => rw [← Real.sqrt_sq hr]
    congr 1
    simp [re_imUnit, imUnit_coords]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq τ
  rw [e]
  exact mul_le_of_le_one_left hr hk1

/-- The diagonal of the cone metric of the Hopf link is at most two on the circles around the
arc of radius at most one. -/
theorem coneMetric_arcCircle_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (τ : ℝ) (a : Fin 3) :
    coneMetric hopfFn (arcCircle r τ) a a ≤ 2 := by
  set x := arcCircle r τ
  have hx : ‖x‖ = 1 := ((isHopfLoop_arcCircle hr.ne').mem τ).1
  set k := (√(2 + r ^ 2))⁻¹ with hkdef
  have hk : 0 < k := by positivity
  have hk2 : 1 / 3 ≤ k ^ 2 := by
    rw [hkdef, inv_pow, Real.sq_sqrt (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hc : (coordOne x, coordTwo x) =
      k • ((⟨1, r * Real.cos τ⟩ : ℂ), (⟨1, r * Real.sin τ⟩ : ℂ)) :=
    (coordPair_apply x).symm.trans (coordPair_arcCircle r τ)
  rw [Prod.smul_mk, Prod.mk.injEq] at hc
  have hge : ∀ y : ℝ, k ≤ ‖k • (⟨1, y⟩ : ℂ)‖ := fun y => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact le_mul_of_one_le_right hk.le (by simpa using Complex.re_le_norm (⟨1, y⟩ : ℂ))
  have hz : 1 / 3 ≤ ‖hopfFn x‖ := by
    rw [hopfFn, norm_mul, hc.1, hc.2]
    refine hk2.trans ?_
    rw [sq]
    exact mul_le_mul (hge _) (hge _) hk.le (norm_nonneg _)
  have hd : ‖frameDeriv a hopfFn x‖ ≤ 1 := by
    have hsq : ‖coordOne x ^ 2‖ + ‖coordTwo x ^ 2‖ = 1 := by
      rw [norm_pow, norm_pow, ← norm_sq_eq_coord, hx, one_pow]
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [frameDeriv_hopfFn_zero, norm_zero]
      norm_num
    · rw [frameDeriv_hopfFn_one]
      exact (norm_sub_le _ _).trans hsq.le
    · rw [frameDeriv_hopfFn_two, norm_mul, Complex.norm_I, one_mul]
      exact (norm_add_le _ _).trans hsq.le
  have hval : coneMetric hopfFn x a a = 1 + ‖frameDeriv a hopfFn x‖ ^ 2 / (4 * ‖hopfFn x‖) := by
    simp only [coneMetric, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ‖frameDeriv a hopfFn x‖ ^ 2 / (4 * ‖hopfFn x‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [pow_le_one₀ (n := 2) (norm_nonneg _) hd]
  linarith

/-- The components of a connection of the configuration space are smooth with imaginary values. -/
theorem smoothOn_of_mem_configurationSpace
    (hB : B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel) :
    (∀ a, SmoothOn (B a) greatHopf.complement) ∧
      ∀ a, ∀ x ∈ greatHopf.complement, (B a x).re = 0 := by
  obtain ⟨-, hb, hbre, -⟩ := hB
  refine ⟨fun a => ?_, fun a x hx => ?_⟩
  · have e : B a = fun x => (B - hopfModel) a x + hopfModel a x := by
      funext x
      simp
    rw [e]
    exact ContDiffOn.add (hb a) (smoothOn_hopfModel a)
  · have h := (hbre x hx).2 a
    simp only [Pi.sub_apply, Quaternion.re_sub, re_hopfModel, sub_zero] at h
    exact h

/-- The monodromy of a flat connection of the configuration space has commutator `-1`. -/
theorem re_commutator_of_mem
    (hB : B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel)
    {F : Fin 3 → ℍ[ℝ] → ℍ[ℝ]} (hF : IsMonodromy B F K₁ K₂) :
    (star K₂ * star K₁ * K₂ * K₁).re = -1 := by
  obtain ⟨hs, hre⟩ := smoothOn_of_mem_configurationSpace hB
  obtain ⟨-, hb, -, hbd⟩ := hB
  obtain ⟨C, hC⟩ := hbd 0
  obtain ⟨F₀, M₁, M₂, hF₀⟩ := exists_isMonodromy smoothOn_hopfModel (fun a x _ => re_hopfModel a x)
    fun a x hx => curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 a
  have hclose : ∀ r ∈ Set.Ioc (0 : ℝ) 1, |(star K₂ * star K₁ * K₂ * K₁).re - -1| ≤
      3 * (√2 * |C|) * r * (2 * π) := by
    intro r hr
    have hc := isHopfLoop_arcCircle hr.1.ne'
    suffices h : |(holonomyAround B (arcCircle r)).re -
        (holonomyAround hopfModel (arcCircle r)).re| ≤ 3 * (√2 * |C|) * r * (2 * π) by
      rwa [hF.re_holonomyAround_arcCircle hs hre hr.1, hF₀.re_holonomyAround_arcCircle
        smoothOn_hopfModel (fun a x _ => re_hopfModel a x) hr.1, re_commutator_hopfModel hF₀] at h
    obtain ⟨u, hu0, hu, hhu⟩ := hc.exists_solution (hc.continuous_alongCurve hs)
    obtain ⟨v, hv0, hv, hhv⟩ := hc.exists_solution hc.alongCurve_bounded.1
    have hre₁ : ∀ t, (alongCurve hopfModel (arcCircle r) t).re = 0 := fun t => by
      simp [alongCurve, re_hopfModel]
    have hre₂ : ∀ t, (alongCurve B (arcCircle r) t).re = 0 := fun t => by
      simp [alongCurve, hre _ _ (hc.mem t)]
    have hL : ∀ t, ‖alongCurve B (arcCircle r) t - alongCurve hopfModel (arcCircle r) t‖ ≤
        3 * (√2 * |C|) * r := fun t => by
      have e : alongCurve B (arcCircle r) t - alongCurve hopfModel (arcCircle r) t =
          alongCurve (B - hopfModel) (arcCircle r) t := by
        simp only [alongCurve, Pi.sub_apply, smul_sub]
        abel
      rw [e]
      refine (norm_alongCurve_le (hc.mem t).1 (C := √2 * |C|) fun a => ?_).trans ?_
      · refine (norm_snd_le_pairNorm (posDef_coneMetric hopfFn _) (0, B - hopfModel) a).trans ?_
        exact mul_le_mul (Real.sqrt_le_sqrt (coneMetric_arcCircle_le hr.1 hr.2 t a))
          ((hC _ (hc.mem t)).trans (le_abs_self C)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_deriv_arcCircle_le hr.1.le t) (by positivity)
    rw [hhu, hhv, ← Quaternion.re_sub]
    refine le_trans ?_ (norm_solution_sub_le hre₁ hre₂ hv0 hv hu0 hu hL)
    have h := abs_real_inner_le_norm (1 : ℍ[ℝ]) (u (2 * π) - v (2 * π))
    simpa [Quaternion.inner_def] using h
  by_contra hne
  set d := |(star K₂ * star K₁ * K₂ * K₁).re - -1|
  have hd : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  set L := 3 * (√2 * |C|) * (2 * π)
  have hL : 0 ≤ L := by positivity
  have hr : min 1 (d / (2 * (L + 1))) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have h1 := hclose _ hr
  have h2 : L * min 1 (d / (2 * (L + 1))) ≤ L * (d / (2 * (L + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hL
  have h3 : L * (d / (2 * (L + 1))) < d := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [show 3 * (√2 * |C|) * min 1 (d / (2 * (L + 1))) * (2 * π) =
    L * min 1 (d / (2 * (L + 1))) by ring] at h1
  linarith

/-- The flat model is a critical point of the unperturbed functional. -/
theorem hopfModel_mem_criticalSet :
    hopfModel ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0 := by
  refine ⟨⟨contDiffOn_const, fun a => ?_, fun x _ => ⟨rfl, fun a => by simp⟩,
    fun l => ⟨0, fun x _ => ?_⟩⟩, fun a x hx => ?_⟩
  · show SmoothOn ((hopfModel - hopfModel) a) _
    rw [sub_self]
    exact contDiffOn_const
  · rw [sub_self, show ((0, 0) : Pair) = 0 from rfl,
      Function.iterate_fixed (extendedHessian_zero _ _), pairNorm_zero]
  · rw [variation_zero isOpen_hopfCone complement_greatHopf_eq,
      curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2]
    simp

/-- Every critical point of the unperturbed functional on the complement of the Hopf link with
its arc is gauge equivalent to the flat model. -/
theorem gaugeRel_hopfModel
    (hB : B ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0) :
    GaugeRel greatHopf.complement hopfModel B := by
  obtain ⟨hs, hre⟩ := smoothOn_of_mem_configurationSpace hB.1
  have hflat : ∀ a, ∀ x ∈ greatHopf.complement, curvatureForm B a x = 0 := fun a x hx => by
    simpa [variation_zero isOpen_hopfCone complement_greatHopf_eq] using hB.2 a x hx
  obtain ⟨F₀, M₁, M₂, hF₀⟩ := exists_isMonodromy smoothOn_hopfModel (fun a x _ => re_hopfModel a x)
    fun a x hx => curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 a
  obtain ⟨F, K₁, K₂, hF⟩ := exists_isMonodromy hs hre hflat
  exact gaugeRel_of_re_commutator hre hF₀ hF (re_commutator_hopfModel hF₀)
    (re_commutator_of_mem hB.1 hF)

/-- **One gauge class**: any two critical points of the unperturbed functional on the complement
of the Hopf link with its arc are gauge equivalent. -/
theorem gaugeRel_of_mem_criticalSet
    (hB : B ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0)
    (hB' : B' ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0) :
    GaugeRel greatHopf.complement B B' :=
  (gaugeRel_equivalence isOpen_hopfCone complement_greatHopf_eq).trans
    ((gaugeRel_equivalence isOpen_hopfCone complement_greatHopf_eq).symm (gaugeRel_hopfModel hB))
    (gaugeRel_hopfModel hB')

/-- For the disk of the unknot, whose `K♮` is the Hopf link with an arc, the model is a critical
point and any two critical points are gauge equivalent. -/
theorem gaugeRel_greatDisk :
    hopfModel ∈ criticalSet greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel
        (fun _ => 0) ∧
      ∀ β ∈ criticalSet greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel (fun _ => 0),
      ∀ γ ∈ criticalSet greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel (fun _ => 0),
        GaugeRel greatDisk.arcLink.complement β γ := by
  rw [greatDisk_complement]
  exact ⟨hopfModel_mem_criticalSet, fun _ hβ _ hγ => gaugeRel_of_mem_criticalSet hβ hγ⟩

end GaugeAnalysis.HopfFlat
