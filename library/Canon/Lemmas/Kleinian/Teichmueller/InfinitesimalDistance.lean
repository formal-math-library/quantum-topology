/-
The distance of a parametrised class is, to first order, the norm of the functional on
differentials.
-/
import Canon.Lemmas.Kleinian.QuadraticDifferential.Invariant
import Canon.Lemmas.Kleinian.Teichmueller.SecondOrderDistance

/-!
# The infinitesimal distance

An invariant coefficient `v` at `x` defines a functional on the invariant quadratic differentials
of the deformed domain integrable on a fundamental set.  If its norm is at most `b`, the
functional is the pairing with an invariant coefficient bounded by `b`; the two coefficients have
the same pairings with the integrable holomorphic functions of each quasidisc of the domain, so
the classes are at distance `O(‖v‖²)`, and the class of `v` is within `b + η ‖v‖` of that of `x`
for small `v`.

## Main results

* `Kleinian.Teichmueller.exists_coefficient_of_functional_le`: the coefficient of the functional.
* `Kleinian.Teichmueller.setIntegral_eq_of_pairing`: the pairings on each quasidisc.
* `Kleinian.Teichmueller.eventually_dist_param_le`: the bound on the distance.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open MeasurableRiemann Kleinian.Deformation Kleinian.PoincareSeries
open Kleinian.QuadraticDifferential
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

variable {A : Frame} {x : Deformation A} {Γ : Type*} [Group Γ] {T : Γ → ℂ → ℂ} {F : Set ℂ}

/-- An invariant coefficient satisfies the equation of an invariant line field for the maps of
the deformed group. -/
theorem mul_conj_deriv_of_mem_coefficientSpace (h : IsTiling T x.domain F)
    (hT : ∀ γ, ∃ a ∈ A.group, ∃ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
        EqOn (T γ) (moebiusMap g) x.domain)
    (v : coefficientSpace x) (γ : Γ) :
    ∀ᵐ z, z ∈ x.domain → (v : Lp ℂ ⊤ (volume : Measure ℂ)) (T γ z) * conj (deriv (T γ) z) =
      (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * deriv (T γ) z := by
  obtain ⟨a, ha, g, hg, he⟩ := hT γ
  filter_upwards [v.2 a ha g hg, ae_denom_ne_zero g] with z hz hden hzD
  rw [hz, beltramiPullback, he hzD, (he.eventuallyEq_of_mem (h.isOpen.mem_nhds hzD)).deriv_eq,
    (hasDerivAt_moebiusMap hden).deriv, mul_assoc, div_mul_cancel₀ _ (moebiusDeriv_ne_zero hden)]

/-- **The coefficient of the functional.**  A functional of norm at most `b` given by an invariant
coefficient is given by one of norm at most `b`. -/
theorem exists_coefficient_of_functional_le [Countable Γ] (h : IsTiling T x.domain F)
    (hnull : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0)
    (hT' : ∀ a ∈ A.group, ∀ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
        ∃ γ, EqOn (T γ) (moebiusMap g) x.domain)
    (v : coefficientSpace x) {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ φ ∈ invariantDifferentials T x.domain F,
      ‖∫ z in F, (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z‖ ≤ b * mass φ F) :
    ∃ w : coefficientSpace x, ‖w‖ ≤ b ∧ ∀ φ ∈ invariantDifferentials T x.domain F,
      ∫ z in F, (w : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z =
        ∫ z in F, (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z := by
  set μ : ℂ → ℂ := fun z => (v : Lp ℂ ⊤ (volume : Measure ℂ)) z
  have hi : ∀ φ : invariantDifferentials T x.domain F,
      IntegrableOn (fun z => μ z * (φ : ℂ → ℂ) z) F := fun φ =>
    φ.2.2.1.bdd_mul (Lp.aestronglyMeasurable _).restrict (ae_restrict_of_ae (ae_norm_coeFn_le _))
  let ℓ : invariantDifferentials T x.domain F →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ z in F, μ z * (φ : ℂ → ℂ) z
      map_add' := fun φ ψ => by
        rw [← integral_add (hi φ) (hi ψ)]
        simp [mul_add]
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp [mul_left_comm] }
  obtain ⟨ν, hν, hνb, -, hinv, hpair⟩ :=
    exists_invariant_coefficient_of_norm_le h ℓ hb fun φ => hv φ φ.2
  have hmem : MemLp ν ⊤ volume := memLp_top_of_bound hν _ (ae_of_all _ hνb)
  have hw : hmem.toLp ν ∈ coefficientSpace x := fun a ha g hg => by
    obtain ⟨γ, hγ⟩ := hT' a ha g hg
    filter_upwards [hmem.coeFn_toLp, beltramiPullback_congr_ae g hmem.coeFn_toLp,
      x.ae_mem_domain hnull, ae_denom_ne_zero g, hinv γ] with z h1 h2 hzD hden h3
    have e := h3 hzD
    rw [hγ hzD, (hγ.eventuallyEq_of_mem (h.isOpen.mem_nhds hzD)).deriv_eq,
      (hasDerivAt_moebiusMap hden).deriv] at e
    rw [h1, h2, beltramiPullback, ← mul_div_assoc, e,
      mul_div_cancel_right₀ _ (moebiusDeriv_ne_zero hden)]
  refine ⟨⟨_, hw⟩, ?_, fun φ hφ => ?_⟩
  · rw [← Submodule.norm_coe, Lp.norm_toLp, eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (ae_of_all _ hνb))).trans_eq (ENNReal.toReal_ofReal hb)
  · refine (integral_congr_ae ?_).trans (hpair ⟨φ, hφ⟩)
    exact (ae_restrict_of_ae hmem.coeFn_toLp).mono fun z hz => congrArg (· * φ z) hz

/-- **The pairings on each quasidisc.**  Invariant coefficients with the same pairings on the
invariant differentials have the same pairings with the integrable holomorphic functions of each
open piece of the deformed domain. -/
theorem setIntegral_eq_of_pairing [Countable Γ] {ι : Type*} {U : ι → Set ℂ}
    (hUo : ∀ i, IsOpen (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hU : ⋃ i, U i = x.domain) (h : IsTiling T x.domain F)
    (hT : ∀ γ, ∃ a ∈ A.group, ∃ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
        EqOn (T γ) (moebiusMap g) x.domain)
    (v w : coefficientSpace x)
    (hpair : ∀ φ ∈ invariantDifferentials T x.domain F,
      ∫ z in F, (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z =
        ∫ z in F, (w : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z)
    (i : ι) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (U i)) (hi : IntegrableOn f (U i)) :
    ∫ z in U i, (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * f z =
      ∫ z in U i, (w : Lp ℂ ⊤ (volume : Measure ℂ)) z * f z := by
  set μ : ℂ → ℂ := fun z => (v : Lp ℂ ⊤ (volume : Measure ℂ)) z
  set ν : ℂ → ℂ := fun z => (w : Lp ℂ ⊤ (volume : Measure ℂ)) z
  have hμm : AEStronglyMeasurable μ volume := Lp.aestronglyMeasurable _
  have hνm : AEStronglyMeasurable ν volume := Lp.aestronglyMeasurable _
  have hb : ∀ᵐ z, ‖μ z - ν z‖ ≤ ‖v‖ + ‖w‖ := by
    filter_upwards [ae_norm_coeFn_le (v : Lp ℂ ⊤ (volume : Measure ℂ)),
      ae_norm_coeFn_le (w : Lp ℂ ⊤ (volume : Measure ℂ))] with z h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hfD : DifferentiableOn ℂ ((U i).indicator f) x.domain := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm.subset hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases eq_or_ne j i with rfl | hji
    · refine (hf.differentiableAt ((hUo j).mem_nhds hj)).congr_of_eventuallyEq ?_
      filter_upwards [(hUo j).mem_nhds hj] with u hu using indicator_of_mem hu f
    · refine (differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hUo j).mem_nhds hj] with u hu
      exact indicator_of_notMem (Set.disjoint_left.1 (hd hji) hu) f
  have hfi : IntegrableOn ((U i).indicator f) x.domain :=
    ((integrable_indicator_iff (hUo i).measurableSet).2 hi).integrableOn
  have hzero := h.setIntegral_mul_eq_zero (ν := fun z => μ z - ν z) (hμm.sub hνm) hb
    (fun γ => by
      filter_upwards [mul_conj_deriv_of_mem_coefficientSpace h hT v γ,
        mul_conj_deriv_of_mem_coefficientSpace h hT w γ] with z h1 h2 hz
      rw [sub_mul, sub_mul, h1 hz, h2 hz])
    (fun ψ hψ hψi hψinv => by
      have e := setIntegral_eq_of_forall_invariantDifferentials h hpair hψ hψi hψinv
      simp only [sub_mul]
      rw [integral_sub (hψi.bdd_mul hμm.restrict (ae_restrict_of_ae (ae_norm_coeFn_le _)))
        (hψi.bdd_mul hνm.restrict (ae_restrict_of_ae (ae_norm_coeFn_le _))), e, sub_self])
    hfD hfi
  have e : (fun z => (μ z - ν z) * (U i).indicator f z) =
      (U i).indicator fun z => μ z * f z - ν z * f z := funext fun z => by
    by_cases hz : z ∈ U i <;> simp [hz, sub_mul]
  rw [e, setIntegral_indicator (hUo i).measurableSet,
    inter_eq_right.2 ((subset_iUnion U i).trans hU.subset)] at hzero
  rw [← sub_eq_zero, ← integral_sub
    (hi.bdd_mul hμm.restrict (ae_restrict_of_ae (ae_norm_coeFn_le _)))
    (hi.bdd_mul hνm.restrict (ae_restrict_of_ae (ae_norm_coeFn_le _)))]
  exact hzero

/-- **The infinitesimal distance.**  For small `v`, if the functional of `v` has norm at most `b`
then the class of `v` is within `b + η ‖v‖` of that of `x`. -/
theorem eventually_dist_param_le [Countable Γ] {ι : Type*} [Countable ι] {U : ι → Set ℂ}
    (c : ∀ i, QuasidiscChart (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hU : ⋃ i, U i = x.domain) (hnull : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0)
    (h : IsTiling T x.domain F)
    (hT : ∀ γ, ∃ a ∈ A.group, ∃ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
        EqOn (T γ) (moebiusMap g) x.domain)
    (hT' : ∀ a ∈ A.group, ∀ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
        ∃ γ, EqOn (T γ) (moebiusMap g) x.domain)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in 𝓝 (0 : coefficientSpace x), ∀ b : ℝ, 0 ≤ b →
      (∀ φ ∈ invariantDifferentials T x.domain F,
        ‖∫ z in F, ((v : coefficientSpace x) : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z‖ ≤
          b * mass φ F) →
      dist (param x v) (Space.mk x) ≤ b + η * ‖v‖ := by
  obtain ⟨C, hC, hsq⟩ := exists_dist_param_le_sq c hd hU hnull
  have hδ : 0 < min (1 / 4) (η / (4 * (C + 2) * (η + 1))) := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds _ hδ] with v hv b hb hvb
  rw [mem_ball_zero_iff, lt_min_iff] at hv
  obtain ⟨hs4, hsη⟩ := hv
  set s := ‖v‖
  rcases (norm_nonneg v).eq_or_lt' with hs0 | hs
  · have hv0 : v = 0 := norm_eq_zero.1 hs0
    have : 0 ≤ η * s := by positivity
    rw [hv0, param_zero, dist_self]
    positivity
  rw [lt_div_iff₀ (by positivity)] at hsη
  have hCη : (C + 2) * s ≤ η := by nlinarith [mul_nonneg (mul_nonneg hC hs.le) hη.le]
  have hC1 : C * s < 1 / 2 := by nlinarith [mul_nonneg (mul_nonneg hC hs.le) hη.le]
  have hvs : Real.artanh s ≤ s + 2 * s ^ 2 := artanh_le_add_sq hs.le (by linarith)
  have hsq2 : (C + 2) * s ^ 2 ≤ η * s := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCη hs.le
  rcases le_or_gt s b with hsb | hbs
  · refine (dist_param_le v (by linarith)).trans (hvs.trans ?_)
    nlinarith [mul_nonneg hC (sq_nonneg s)]
  obtain ⟨w, hwb, hw⟩ := exists_coefficient_of_functional_le h hnull hT' v hb hvb
  have h1 := hsq v w hs (by linarith) hC1 le_rfl (hwb.trans hbs.le) fun i g hg hgi =>
    setIntegral_eq_of_pairing (fun i => (c i).isOpen) hd hU h hT v w
      (fun φ hφ => (hw φ hφ).symm) i hg hgi
  have h2 : dist (param x w) (Space.mk x) ≤ b + 2 * s ^ 2 := by
    refine (dist_param_le w (by linarith)).trans ?_
    refine (artanh_le_add_sq (norm_nonneg w) (by linarith)).trans ?_
    gcongr
    exact hwb.trans hbs.le
  calc dist (param x v) (Space.mk x)
      ≤ dist (param x v) (param x w) + dist (param x w) (Space.mk x) := dist_triangle _ _ _
    _ ≤ C * s ^ 2 + (b + 2 * s ^ 2) := add_le_add h1 h2
    _ ≤ b + η * s := by linarith

end Kleinian.Teichmueller
