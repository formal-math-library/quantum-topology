/-
The derivative `∂̄` of the parametrix paired with holomorphic one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrix
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes

/-!
# The reproducing property of the parametrix

The integral over the surface of the derivative `∂̄` of the parametrix against a holomorphic
one-form is the value of the form at the pole, with the opposite sign.

## Main results

* `FurtherTheory.Faithful.integral_cutPoleBar_mul`: the Cauchy formula for the cut-off pole.
* `FurtherTheory.Faithful.IsCutoff.integral_parametrixBar`: the reproducing property.
-/

open Complex MeasureTheory Set Filter Topology LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {w : ℂ}

/-- **The Cauchy formula** for the cut-off pole. -/
theorem integral_cutPoleBar_mul (hw : w ∈ upperHalfPlaneSet) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) : ∫ z, cutPoleBar z w * f z = -f w := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hw
  have hθL : ∀ {u}, u ∉ L → diagCutoff u w = 0 := fun {u} => not_imp_comm.1 (hev.self_of_nhds u)
  set θ : ℂ → ℂ := fun u => (diagCutoff u w : ℂ) with hθ
  have hθs : ContDiff ℝ ∞ θ := contDiff_iff_contDiffAt.2 fun u =>
    ofRealCLM.contDiff.contDiffAt.comp u ((contDiffAt_diagCutoff hw).comp u
      (f := fun u : ℂ => (u, w)) (by fun_prop))
  have hθ0 : ∀ {u}, u ∉ upperHalfPlaneSet → θ =ᶠ[𝓝 u] fun _ => 0 := fun hu => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hu (hLU h)] with v hv
    simp only [hθ, hθL hv, ofReal_zero]
  have hfs : ∀ {u}, u ∈ upperHalfPlaneSet → DifferentiableAt ℂ f u := fun hu =>
    hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hu)
  set g : ℂ → ℂ := fun u => θ u * f u with hg
  have hgs : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u ∈ upperHalfPlaneSet
    · have h1 : ContDiffAt ℂ 1 f u :=
        (hf.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hu)).contDiffAt
      exact (hθs.contDiffAt.of_le (by simp)).mul (h1.restrict_scalars ℝ)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hθ0 hu).mono fun v hv => by simp [hg, hv])
  have hgb : ∀ u, wirtingerBar g u = dzbar θ u * f u := fun u => by
    by_cases hu : u ∈ upperHalfPlaneSet
    · rw [(wirtinger_mul ((hθs.differentiable (by simp)) u) ((hfs hu).restrictScalars ℝ)).2,
        (wirtinger_of_differentiableAt (hfs hu)).2, mul_zero, add_zero, dzbar_eq_wirtingerBar]
    · have e : g =ᶠ[𝓝 u] fun _ => 0 := (hθ0 hu).mono fun v hv => by simp [hg, hv]
      rw [← dzbar_eq_wirtingerBar, (dz_congr e).2, (dz_congr (hθ0 hu)).2]
      simp [dzbar]
  have hgc : HasCompactSupport g := HasCompactSupport.intro hL fun u hu => by
    simp only [hg, hθ, hθL hu, ofReal_zero, zero_mul]
  have h := integral_wirtingerBar_div (φ := fun z => g (z + w))
    (hgs.comp (contDiff_id.add contDiff_const)) (hgc.comp_homeomorph (Homeomorph.addRight w))
  have h1 : θ w = 1 := by
    simp only [hθ, (eventually_diagCutoff_eq_one hw).self_of_nhds, ofReal_one]
  have h2 : ∀ z, cutPoleBar (z + w) w * f (z + w) =
      (Real.pi : ℂ)⁻¹ * (wirtingerBar (fun z => g (z + w)) z / z) := fun z => by
    have e : wirtingerBar (fun z => g (z + w)) z = wirtingerBar g (z + w) := by
      simp only [wirtingerBar, fderiv_comp_add_right]
    rw [e, hgb, cutPoleBar, add_sub_cancel_right, mul_inv]
    ring
  rw [← integral_add_right_eq_self _ w]
  simp only [h2]
  rw [integral_const_mul, h, zero_add]
  simp only [hg, h1, one_mul]
  have h4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- **The reproducing property**: the integral of the derivative of the parametrix against a
holomorphic one-form with values in functionals is the value of the form at the pole. -/
theorem IsCutoff.integral_parametrixBar (hχ : IsCutoff ι χ) (h : IsProperCocompact ι)
    {α : ℂ → V →L[ℂ] ℂ} (hα : DifferentiableOn ℂ α upperHalfPlaneSet)
    (hαγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ Y,
      deriv (moebius (ι γ)) z * α (moebius (ι γ) z) (R γ Y) = α z Y)
    (hw : w ∈ upperHalfPlaneSet) (Y : V) :
    ∫ z, χ z • α z (parametrixBar ι R z w Y) = -α w Y := by
  obtain ⟨L, hL, hLU, hev⟩ := exists_isCompact_diagCutoff hw
  set q : ℂ → ℂ := fun u => cutPoleBar u w * α u Y with hq
  have hqL : ∀ {u}, u ∉ L → q u = 0 := fun {u} hu => by
    simp only [hq, (cutPole_eq_zero hw (not_imp_comm.1 (hev.self_of_nhds u) hu)).2, zero_mul]
  have hαY : DifferentiableOn ℂ (fun u => α u Y) upperHalfPlaneSet := fun u hu =>
    (hα u hu).clm_apply (differentiableWithinAt_const Y)
  have hqs : tsupport q ⊆ L :=
    closure_minimal (fun u hu => by_contra fun hn => hu (hqL hn)) hL.isClosed
  have hqc : Continuous q := by
    refine ContinuousOn.continuous_of_tsupport_subset (ContinuousOn.mul (fun u _ => ?_)
      hαY.continuousOn) isOpen_upperHalfPlaneSet (hqs.trans hLU)
    exact ((contDiffAt_cutPoleBar hw).comp u (f := fun u : ℂ => (u, w))
      (by fun_prop)).continuousAt.continuousWithinAt
  rw [← integral_cutPoleBar_mul hw hαY, ← h.integral_cutoff_periodize hχ.contDiff.continuous
    hχ.hasCompactSupport hχ.tsupport_subset hχ.periodize_eq hqc (.intro hL fun u hu => hqL hu)
    (hqs.trans hLU)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : χ z = 0
  · simp [hz]
  have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
  have hfin := (finite_support_cutPole h hzU hw).2
  have hS : ∀ γ, conj (deriv (moebius (ι γ)) z) * cutPoleBar (moebius (ι γ) z) w ≠ 0 →
      γ ∈ hfin.toFinset := fun γ hγ => hfin.mem_toFinset.2 hγ
  have hterm : ∀ γ, α z ((R γ⁻¹ : V →L[ℂ] V) Y) =
      deriv (moebius (ι γ)) z * α (moebius (ι γ) z) Y := fun γ => by
    have e : R γ (R γ⁻¹ Y) = Y := by
      rw [map_inv]
      exact (R γ).apply_symm_apply Y
    exact (hαγ γ z hzU (R γ⁻¹ Y)).symm.trans (by rw [e])
  have hnorm : ∀ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 • q (moebius (ι γ) z) =
      (conj (deriv (moebius (ι γ)) z) * cutPoleBar (moebius (ι γ) z) w) •
        (deriv (moebius (ι γ)) z * α (moebius (ι γ) z) Y) := fun γ => by
    rw [Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self, smul_eq_mul]
    ring
  simp only [parametrixBar, weightedSum_eq_sum hS, hnorm]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun γ hγ => hS γ fun h0 => hγ (by
    simp only [h0, zero_smul])]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, _root_.smul_apply, map_smul, hterm]

end FurtherTheory.Faithful
