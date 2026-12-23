/-
Families of operators on the cylinder in L².
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedCylinder
import Canon.Lemmas.FloerApplications.Taubes.Systems.ExistsRegular

/-!
# Families of operators on the cylinder in L²

The potentials of operators on exponentially decaying functions may depend on a parameter. After the
product with an exponential these are continuous families of Fredholm operators from `L²_1` to `L²`,
and their solutions depend continuously on the parameter at each point.

## Main results

* `FarFloer.Taubes.IsEndPotential.periodicMap_mem`: the limits of the operators.
* `FarFloer.Taubes.realisesFamily_weightedSquare`: families of operators.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (norm_sq_eq_integral)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- **The limits of the operator** with a potential that has limits. -/
theorem IsEndPotential.periodicMap_mem {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ}
    (h : IsEndPotential S A B) {r : ℝ} {A' B' : Loop} (hA : A'.1 = fun t => A t - r • .id ℝ ℂ)
    (hB : B'.1 = fun t => B t - r • .id ℝ ℂ) :
    periodicMap (fun p => S p.1 p.2 - r • .id ℝ ℂ) ∈ loopOperators A' B' := by
  have h1 := h.sub_smul r
  have h2 (s : ℝ) : ContDiff ℝ ∞ fun t => S s t - r • .id ℝ ℂ :=
    h1.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨b, hb, e⟩ := exists_cylinderLine_eq h1.smooth.continuous h2 (fun s t => h1.periodic s t)
    h1.bounded
  have key {A : ℝ → ℂ →L[ℝ] ℂ} {A' : Loop} (hA : A'.1 = fun t => A t - r • .id ℝ ℂ) {s ε : ℝ}
      (hε : ∀ t, ‖S s t - A t‖ ≤ ε) : dist (b s) (loopTerm A'.1) ≤ ε := by
    rw [hb, dist_eq_norm (E := CircleTerm)]
    refine exists_loopTerm.choose_spec.2.1 _ _ (h2 s) (h1.periodic s) A'.2.1.contDiff
      A'.2.1.periodic ε fun t => ?_
    rw [hA, sub_sub_sub_cancel_right]
    exact hε t
  refine ⟨b, (Metric.tendsto_nhds (α := CircleTerm)).2 fun ε hε => ?_,
    (Metric.tendsto_nhds (α := CircleTerm)).2 fun ε hε => ?_, e⟩
  · obtain ⟨R, hR⟩ := h.exists_right (half_pos hε)
    filter_upwards [eventually_le_atBot (-R)] with t ht
    rw [circleEnd_sign_mul]
    exact (key hA (hR _ (le_neg_of_le_neg ht))).trans_lt (half_lt_self hε)
  · obtain ⟨R, hR⟩ := h.exists_left (half_pos hε)
    filter_upwards [eventually_ge_atTop (-R)] with t ht
    rw [circleEnd_sign_mul]
    exact (key hB (hR _ (neg_le_of_neg_le ht))).trans_lt (half_lt_self hε)

variable {Λ : Type*} [TopologicalSpace Λ] {I : Set Λ}

/-- The operators depend continuously on their terms. -/
theorem continuousOn_periodicMap {a : Λ → ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (ha : ∀ t ∈ I, MemLp (onCylinder (a t)) ∞ circleMetric.cylinder.volume)
    (hc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ p, ‖a t p - a t₀ p‖ ≤ ε) :
    ContinuousOn (fun t => periodicMap (a t)) I := fun t₀ ht₀ => by
  set j := (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hj : 0 < ‖j‖ + 1 := by positivity
  filter_upwards [hc t₀ ht₀ (ε / 2 / (‖j‖ + 1)) (by positivity), self_mem_nhdsWithin] with t ht htI
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_).trans_lt
    (half_lt_self hε)
  have h1 : ‖(periodicMap (a t) - periodicMap (a t₀)) u‖ ≤ ε / 2 / (‖j‖ + 1) * ‖j u‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_periodicMap (ha t htI) u, coeFn_periodicMap (ha t₀ ht₀) u,
      Lp.coeFn_sub (periodicMap (a t) u) (periodicMap (a t₀) u)] with p h1 h2 h3
    rw [sub_apply, h3, Pi.sub_apply, h1, h2, add_sub_add_left_eq_sub, ← sub_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (ht _) _
  refine h1.trans ?_
  have h2 := j.le_opNorm u
  rw [div_mul_eq_mul_div, div_le_iff₀ hj]
  have h3 := norm_nonneg u
  nlinarith [half_pos hε]

variable {S : Λ → ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : Λ → ℝ → ℂ →L[ℝ] ℂ} {r δ : ℝ}
  (hS : ∀ t ∈ I, IsEndPotential (S t) (A t) (B t))
  (hc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ x y, ‖S t x y - S t₀ x y‖ ≤ ε)

include hS hc

/-- **Solutions depend continuously on the parameter** at each point. -/
private theorem continuousOn_apply (hr : 0 < r) (hrδ : r < δ) {J : Set Λ} (hJ : J ⊆ I) {n : ℕ}
    {f : Fin n → decayingFields δ} {c : Λ → Fin n → ℝ} {u : Λ → decayingFields δ}
    {x : Λ → CylinderSobolev} (hcJ : ContinuousOn c J) (hx : ContinuousOn x J)
    (hu : ∀ t ∈ J, (weightedSquare hr hrδ).incl (x t) = (weightedSquare hr hrδ).value (u t))
    (hD : ∀ t ∈ J, cylinderOperator (S t) (u t) = ∑ j, c t j • (f j : CylinderField)) (p q : ℝ) :
    ContinuousOn (fun t => (u t).1 p q) J := fun t₀ ht₀ => by
  obtain ⟨C, hC⟩ := ((hS t₀ (hJ ht₀)).sub_smul r).bounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨K, hK⟩ := exists_norm_le_of_integral (C := C + 1) (by positivity)
  choose F hF using fun j => exists_norm_exp_mul_le ⟨hr, hrδ.le⟩ (f j).2
  obtain ⟨U, hU⟩ := exists_norm_exp_mul_le ⟨hr, hrδ.le⟩ (u t₀).2
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  -- the difference of two solutions is small
  have key (η : ℝ) (hη : 0 < η) : ∀ᶠ t in 𝓝[J] t₀,
      ‖(Real.exp (r * p) : ℂ) * ((u t).1 p q - (u t₀).1 p q)‖ ≤ K * η := by
    have h1 : ∀ᶠ t in 𝓝[J] t₀, ∑ j, |c t j - c t₀ j| * F j ≤ η / 2 := by
      have h1 : ContinuousWithinAt (fun t => ∑ j, |c t j - c t₀ j| * F j) J t₀ :=
        tendsto_finsetSum _ fun j _ => ((((continuous_apply j).continuousAt.comp_continuousWithinAt
          (hcJ t₀ ht₀)).sub continuousWithinAt_const).abs.mul continuousWithinAt_const)
      exact h1.eventually_le_const (by simpa using half_pos hη)
    have h2 : ∀ᶠ t in 𝓝[J] t₀, ‖(weightedSquare hr hrδ).incl (x t - x t₀)‖ ≤ η := by
      have h2 : ContinuousWithinAt (fun t => ‖(weightedSquare hr hrδ).incl (x t - x t₀)‖) J t₀ :=
        ((weightedSquare hr hrδ).incl.continuous.continuousAt.comp_continuousWithinAt
          ((hx t₀ ht₀).sub continuousWithinAt_const)).norm
      exact h2.eventually_le_const (by simpa using hη)
    have h3 : 0 < min 1 (η / 2 / (U + 1)) := by positivity
    filter_upwards [h1, h2, nhdsWithin_mono t₀ hJ (hc t₀ (hJ ht₀) _ h3), self_mem_nhdsWithin]
      with t h1 h2 h3 ht
    let v : decayingFields δ := u t - u t₀
    have hv (s y : ℝ) : onCylinder (fun p => (Real.exp (r * p.1) * v.1 p.1 p.2 : ℂ))
        (s, Circle.exp (2 * Real.pi * y)) = Real.exp (r * s) * v.1 s y :=
      onCylinder_expWeight v.2 r s y
    have h4 (s y : ℝ) : ‖(Real.exp (r * s) : ℂ) * cylinderOperator (S t) v s y‖ ≤ η := by
      have h4 : cylinderOperator (S t) v s y = ∑ j, (c t j - c t₀ j) • (f j).1 s y -
          (S t s y - S t₀ s y) ((u t₀).1 s y) := by
        have h5 := congrFun₂ ((isLinearMap_cylinderOperator (S t)).map_sub (u t) (u t₀)) s y
        have h6 := congrFun₂ (hD t ht) s y
        have h7 := congrFun₂ (hD t₀ ht₀) s y
        simp only [Finset.sum_apply, Pi.smul_apply] at h6 h7
        rw [cylinderOperator_eq_dbarField] at h7
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← h6, ← h7, sub_apply]
        refine h5.trans ?_
        rw [Pi.sub_apply, Pi.sub_apply, cylinderOperator_eq_dbarField _ (u t₀).1]
        ring
      rw [h4, mul_sub, Finset.mul_sum]
      refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_halves η))
      · refine (norm_sum_le_of_le _ fun j _ => ?_).trans h1
        rw [mul_smul_comm, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hF j (s, y)) (abs_nonneg _)
      · rw [← real_smul, ← map_smul, real_smul]
        refine (ContinuousLinearMap.le_of_opNorm_le _
          ((h3 s y).trans (min_le_right _ _)) _).trans ?_
        refine (mul_le_mul_of_nonneg_left (hU (s, y)) (by positivity)).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
    have h5 := hK (isPeriodicField_comp_exp (contMDiff_expWeight v.2 r)) (σ := p) hη.le
      (fun s _ y => ?_) ?_ q
    · rwa [hv] at h5
    · have h6 := cylinderOperator_sub_smul (S t) v.2.1 r s y
      rw [cylinderOperator_eq_dbarField] at h6
      rw [funext₂ hv, hv, eq_sub_of_add_eq h6]
      refine (norm_sub_le _ _).trans (add_le_add (h4 s y)
        (ContinuousLinearMap.le_of_opNorm_le _ ?_ _))
      have h7 : S t s y - r • .id ℝ ℂ = (S t s y - S t₀ s y) + (S t₀ s y - r • .id ℝ ℂ) := by abel
      rw [h7, add_comm C]
      exact (norm_add_le _ _).trans (add_le_add ((h3 s y).trans (min_le_left _ _)) (hC (s, y)))
    · obtain ⟨h6, h7⟩ := integral_norm_loop_sq (contMDiff_expWeight v.2 r)
        (memLp_expWeight hr hrδ v.2)
      refine (setIntegral_le_integral h6 (ae_of_all _ fun s => sq_nonneg _)).trans ?_
      rw [h7, ← norm_sq_eq_integral (memLp_expWeight hr hrδ v.2).coeFn_toLp]
      refine pow_le_pow_left₀ (norm_nonneg _) (le_of_eq_of_le (congrArg norm ?_) h2) 2
      rw [map_sub, hu t ht, hu t₀ ht₀, ← map_sub]
      rfl
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := Real.exp_pos (r * p)
  filter_upwards [key (Real.exp (r * p) * ε / (|K| + 1)) (by positivity)] with t ht
  rw [dist_eq_norm]
  rw [norm_mul, norm_real, Real.norm_of_nonneg h1.le] at ht
  refine lt_of_mul_lt_mul_left (ht.trans_lt ?_) h1.le
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self K, mul_pos h1 hε]

/-- **Families of operators** in `L²`. -/
theorem realisesFamily_weightedSquare (hn : ∀ t ∈ I, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun y => A t y - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun y => B t y - c • .id ℝ ℂ) (hr : 0 < r) (hrδ : r < δ) :
    (weightedSquare hr hrδ).RealisesFamily cylinderForms I (fun t => cylinderOperator (S t))
      fun t => periodicMap fun p => S t p.1 p.2 - r • .id ℝ ℂ where
  realises t ht := (hS t ht).realises_weightedSquare (hn t ht) hr hrδ
  isFredholm t ht := by
    obtain ⟨h1, h2⟩ := hn t ht r ⟨hr, hrδ.le⟩
    exact CylinderSystem.isFredholm_of_mem ((hS t ht).periodicMap_mem
      (A' := ⟨_, isSymmetricLoop_sub_smul (hS t ht).right r, h1⟩)
      (B' := ⟨_, isSymmetricLoop_sub_smul (hS t ht).left r, h2⟩) rfl rfl)
  continuousOn := continuousOn_periodicMap (fun t ht => by
      have h1 := (hS t ht).sub_smul r
      obtain ⟨C, hC⟩ := h1.bounded
      exact memLp_top_of_bound (aestronglyMeasurable_onCylinder h1.smooth.continuous) C
        (.of_forall fun _ => hC _))
    fun t₀ ht₀ ε hε => (hc t₀ ht₀ ε hε).mono fun t ht p =>
      (congrArg norm (sub_sub_sub_cancel_right _ _ _)).trans_le (ht p.1 p.2)
  isLinearMap_form := by
    rintro _ ⟨s, t, w, rfl⟩
    exact ⟨fun f g => map_add w _ _, fun c f => map_smul w _ _⟩
  continuousOn_form := by
    rintro _ ⟨p, q, w, rfl⟩ J hJ n f c u x hcJ hx hu hD
    exact w.continuous.comp_continuousOn (continuousOn_apply hS hc hr hrδ hJ hcJ hx hu hD p q)

end FarFloer.Taubes
