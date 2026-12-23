/-
Functions on the cylinder as paths of terms over the circle.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldTerm

/-!
# Terms of order zero on the cylinder

A continuous function `a` on the cylinder with values in the endomorphisms of the plane is a path of
terms of order zero over the circle, if it is smooth on the circles and bounded. So the operator
`∂/∂s + i ∂/∂t + a` belongs to such a path.

## Main results

* `FarFloer.Taubes.continuous_loopTerm`: families of loops give families of terms.
* `FarFloer.Taubes.periodicMap_eq_cylinderLine`: the operator of a path.
* `FarFloer.Taubes.exists_cylinderLine_eq`: functions are paths.
* `FarFloer.Taubes.periodicMap_mem_loopOperators`: operators with constant ends.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot UniformSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- Continuous functions are measurable on the cylinder. -/
theorem aestronglyMeasurable_onCylinder {W : Type*} [TopologicalSpace W]
    [TopologicalSpace.PseudoMetrizableSpace W] {f : ℝ × ℝ → W} (hf : Continuous f) :
    AEStronglyMeasurable (onCylinder f) circleMetric.cylinder.volume := by
  have h1 : Continuous fun z : Circle => (z : ℂ) := continuous_induced_dom
  exact (hf.stronglyMeasurable.comp_measurable (measurable_fst.prodMk ((measurable_arg.comp
    (h1.measurable.comp measurable_snd)).div_const _))).aestronglyMeasurable

variable {a : ℝ × ℝ → ℂ →L[ℝ] ℂ}

/-- The terms over the circle of a family of loops depend continuously on the parameter. -/
theorem continuous_loopTerm {X : Type*} [TopologicalSpace X] {a : X × ℝ → ℂ →L[ℝ] ℂ}
    (ha : Continuous a) (has : ∀ s, ContDiff ℝ ∞ fun t => a (s, t))
    (hap : ∀ s t, a (s, t + 1) = a (s, t)) : Continuous fun s => loopTerm fun t => a (s, t) := by
  refine continuous_iff_continuousAt.2 fun s =>
    (Metric.tendsto_nhds (α := CircleTerm)).2 fun ε hε => ?_
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, ‖a (s', t) - a (s, t)‖ ≤ ε / 2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
      have h1 : Continuous fun x : X × ℝ => ‖a (x.1, x.2) - a (s, x.2)‖ := by fun_prop
      exact h1.continuousAt.eventually_le_const (by simpa using half_pos hε)
  filter_upwards [h1] with s' hs'
  refine ((dist_eq_norm (E := CircleTerm) _ _).trans_le (exists_loopTerm.choose_spec.2.1 _ _
    (has s') (hap s') (has s) (hap s) (ε / 2) fun t => ?_)).trans_lt (half_lt_self hε)
  have h2 : Periodic (fun t => a (s', t) - a (s, t)) 1 := fun t => by simp only [hap]
  obtain ⟨t', ht', e⟩ := h2.exists_mem_Ico₀ one_pos t
  exact (congrArg (‖·‖) e).trans_le (hs' t' (Ico_subset_Icc_self ht'))

/-- The product with a loop of endomorphisms, on the circle. -/
theorem exists_loopTerm_eq {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Periodic A 1)
    (u : SmoothSection circleBundle) : ∃ w : SmoothSection circleBundle,
      loopTerm A u = w ∧ ∀ z : Circle, w z = A (arg z / (2 * Real.pi)) (u z) := by
  have h1 (t : ℝ) : sectionLoop.symm (loopProd hA hp (sectionLoop u))
      (Circle.exp (2 * Real.pi * t)) = A t (u (Circle.exp (2 * Real.pi * t))) := by
    rw [← sectionLoop_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  refine ⟨_, exists_loopTerm.choose_spec.1 A hA hp u _ h1, fun z => ?_⟩
  have h2 := h1 (arg z / (2 * Real.pi))
  rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg] at h2

/-- **The operator of a path** of loops of endomorphisms. -/
theorem periodicMap_eq_cylinderLine (ha : Continuous a) (has : ∀ s, ContDiff ℝ ∞ fun t => a (s, t))
    (hap : ∀ s t, a (s, t + 1) = a (s, t)) {C : ℝ} (hC : ∀ p, ‖a p‖ ≤ C) {b : ℝ →ᵇ CircleTerm}
    (hb : ∀ s, b s = loopTerm fun t => a (s, t)) : periodicMap a = cylinderLine b := by
  have hm : MemLp (onCylinder a) ∞ circleMetric.cylinder.volume :=
    memLp_top_of_bound (aestronglyMeasurable_onCylinder ha) C (.of_forall fun _ => hC _)
  have h1 : fieldMulL _ _ hm = circleBundle.sliceTerm b :=
    MetricBundle.fieldMulL_eq_sliceTerm hm fun s u => hb s ▸ exists_loopTerm_eq (has s) (hap s) u
  have h2 (f : CylinderSquare) : (ContinuousLinearMap.id ℝ ℂ).compLpL 2 _ f = f :=
    Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  rw [periodicMap, dif_pos hm, h1]
  exact congrArg (MetricBundle.diracOperator _ _) (ContinuousLinearMap.ext fun f =>
    ((h2 _).trans (congrArg (circleBundle.sliceTerm b) (h2 f))).symm)

/-- **Bounded functions on the cylinder** are paths of terms over the circle. -/
theorem exists_cylinderLine_eq (ha : Continuous a) (has : ∀ s, ContDiff ℝ ∞ fun t => a (s, t))
    (hap : ∀ s t, a (s, t + 1) = a (s, t)) (hb : ∃ C, ∀ p, ‖a p‖ ≤ C) :
    ∃ b : ℝ →ᵇ CircleTerm, (∀ s, b s = loopTerm fun t => a (s, t)) ∧
      periodicMap a = cylinderLine b := by
  obtain ⟨C, hC⟩ := hb
  let b : ℝ →ᵇ CircleTerm := .ofNormedAddCommGroup (fun s => loopTerm fun t => a (s, t))
    (continuous_loopTerm ha has hap) (C + ‖loopTerm 0‖) fun s => by
      refine (norm_le_norm_sub_add _ (loopTerm 0)).trans (add_le_add_left ?_ _)
      exact exists_loopTerm.choose_spec.2.1 _ 0 (has s) (hap s) (contDiff_const (c := 0))
        (fun _ => rfl) C fun t => (congrArg norm (sub_zero (a (s, t)))).trans_le (hC _)
  exact ⟨b, fun _ => rfl, periodicMap_eq_cylinderLine ha has hap hC fun _ => rfl⟩

/-- Functions on the cylinder which are constant for large and for small times are bounded. -/
theorem exists_forall_norm_le_of_ends (ha : Continuous a) (hap : ∀ s t, a (s, t + 1) = a (s, t))
    {R : ℝ} (h1 : ∀ s t, R ≤ s → a (s, t) = a (R, t))
    (h2 : ∀ s t, s ≤ -R → a (s, t) = a (-R, t)) : ∃ C, ∀ p, ‖a p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) ha.continuousOn
  refine ⟨C, fun ⟨s, t⟩ => ?_⟩
  have h3 (t : ℝ) (s : ℝ) (hs : s ∈ Icc (-|R|) |R|) : ‖a (s, t)‖ ≤ C := by
    have h4 : Periodic (fun t => a (s, t)) 1 := hap s
    obtain ⟨t', ht', e⟩ := h4.exists_mem_Ico₀ one_pos t
    exact (congrArg (‖·‖) e).trans_le (hC _ ⟨hs, Ico_subset_Icc_self ht'⟩)
  rcases le_total R s with h | h
  · exact (congrArg (‖·‖) (h1 s t h)).trans_le (h3 t R ⟨neg_abs_le R, le_abs_self R⟩)
  rcases le_total s (-R) with h' | h'
  · exact (congrArg (‖·‖) (h2 s t h')).trans_le (h3 t (-R) ⟨neg_le_neg (le_abs_self R),
      neg_le_abs R⟩)
  · exact h3 t s ⟨(neg_le_neg (le_abs_self R)).trans h', h.trans (le_abs_self R)⟩

/-- The time of the circle runs backwards. -/
theorem circleEnd_sign_mul (t : ℝ) : (circleEnd (-1)).sign * t = -t := by
  have h1 : (circleEnd (-1)).sign = (((-1 : ℤˣ) : ℤ) : ℝ) := rfl
  simp [h1]

/-- **Operators with constant ends** have the limits at the ends. -/
theorem periodicMap_mem_loopOperators (ha : Continuous a)
    (has : ∀ s, ContDiff ℝ ∞ fun t => a (s, t)) (hap : ∀ s t, a (s, t + 1) = a (s, t)) {A B : Loop}
    {R : ℝ} (hA : ∀ s t, R ≤ s → a (s, t) = A.1 t) (hB : ∀ s t, s ≤ -R → a (s, t) = B.1 t) :
    periodicMap a ∈ loopOperators A B := by
  obtain ⟨b, hb, e⟩ := exists_cylinderLine_eq ha has hap (exists_forall_norm_le_of_ends ha hap
    (R := R) (fun s t h => (hA s t h).trans (hA R t le_rfl).symm)
      fun s t h => (hB s t h).trans (hB (-R) t le_rfl).symm)
  have h2 {A : ℝ → ℂ →L[ℝ] ℂ} {t : ℝ} (h : ∀ x, a (-t, x) = A x) :
      loopTerm A = b ((circleEnd (-1)).sign * t) :=
    (congrArg loopTerm (funext fun x => (h x).symm)).trans
      ((hb (-t)).symm.trans (congrArg b (circleEnd_sign_mul t).symm))
  exact ⟨b, tendsto_const_nhds.congr' ((eventually_le_atBot (-R)).mono fun t ht =>
    h2 fun x => hA _ x (le_neg_of_le_neg ht)), tendsto_const_nhds.congr'
      ((eventually_ge_atTop R).mono fun t ht => h2 fun x => hB _ x (neg_le_neg ht)), e⟩

end FarFloer.Taubes
