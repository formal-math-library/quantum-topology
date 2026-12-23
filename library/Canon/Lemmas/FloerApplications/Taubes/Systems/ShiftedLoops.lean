/-
Linear equations on the cylinder whose terms differ from a loop by numbers.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Loops and numbers

We add a real function of the time to a symmetric loop of endomorphisms. If none of its values gives
a degenerate loop, then the equation on the cylinder is uniquely solvable. For the values lie in an
interval without eigenvalues of the operator of the circle.

## Main results

* `FarFloer.Taubes.mul_norm_jetValue_le`: operators that do not depend on the time.
* `FarFloer.Taubes.CylinderSystem.isRegular_add`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot SpectralFlow
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {A : ℝ → ℂ →L[ℝ] ℂ}

/-- The operator of the circle is bounded below off its eigenvalues. -/
private theorem exists_lt_norm_loopOperator (hA : IsSymmetricLoop A) {c r : ℝ}
    (h : ∀ μ ∈ Icc (c - r) (c + r), IsNondegeneratePotential fun t => A t + μ • .id ℝ ℂ) :
    ∃ m, r < m ∧ ∀ f, m * ‖f‖ ≤ ‖loopOperator (hA.add_smul_id c) f‖ := by
  obtain ⟨m, hm, -, hb⟩ := (regularOperator_loopOperator hA).exists_lt_norm_sub_of_orthogonal c r
  refine ⟨m, hm, fun f => ?_⟩
  have h1 : spectralSubspace ((loopOperator hA).toPMap ⊤) (Icc (c - r) (c + r)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun μ hμ => (Submodule.eq_bot_iff _).2 fun f hf => Subtype.ext ?_
    refine h μ hμ f (differentiable_loop f) (periodic_loop f) fun t => ?_
    have h2 := congrArg (fun g : loops => (g : ℝ → ℂ) t) (mem_eigenspace_toPMap_iff.1 hf)
    rw [loopOperator_apply] at h2
    have h3 : -I * deriv (f : ℝ → ℂ) t - A t ((f : ℝ → ℂ) t) = μ • (f : ℝ → ℂ) t := h2
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ← h3]
    ring
  have h2 : loopOperator (hA.add_smul_id c) f = loopOperator hA f - c • f :=
    Subtype.ext (funext fun t => (loopOperator_apply _ f t).trans (sub_sub _ _ _).symm)
  rw [h2]
  exact hb f (by rw [h1]; simp)

/-- Along a smooth function with compact support the operator of the cylinder is bounded below. -/
private theorem mul_integral_norm_sq_le (hA : IsSymmetricLoop A) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ f, m * ‖f‖ ≤ ‖loopOperator hA f‖) {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u)
    (hs : HasCompactSupport hu.loop) : m ^ 2 * ∫ s, ‖hu.loop s‖ ^ 2 ≤
      ∫ s, ‖(hu.cylinderOperator hA).loop s‖ ^ 2 := by
  have hc {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) : Continuous hu.loop :=
    continuous_iff_continuousAt.2 fun s => (hu.hasDerivAt_loop s).continuousAt
  have h1 (s : ℝ) : (hu.cylinderOperator hA).loop s =
      hu.timeDerivative.loop s - loopOperator hA (hu.loop s) :=
    eq_sub_of_add_eq (loop_timeDerivative hA hu s).symm
  obtain ⟨hi, h2⟩ := integral_norm_sub_sq_eq (isSymmetric_loopOperator hA) hu.hasDerivAt_loop
    (hc hu.timeDerivative) (((hc hu.timeDerivative).sub (hc (hu.cylinderOperator hA))).congr
      fun s => (congrArg (_ - ·) (h1 s)).trans (sub_sub_cancel _ _)) hs
  simp only [h1]
  rw [h2, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun s => by positivity) hi (.of_forall fun s => ?_)
  have h3 := pow_le_pow_left₀ (by positivity) (h (hu.loop s)) 2
  rw [mul_pow] at h3
  exact h3.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- **Operators that do not depend on the time** are bounded below. -/
theorem mul_norm_jetValue_le (hA : IsSymmetricLoop A) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ f, m * ‖f‖ ≤ ‖loopOperator hA f‖) (J : CylinderSobolev) :
    m * ‖(MetricBundle.trivial circleMetric.cylinder ℂ).jetValue J‖ ≤
      ‖periodicMap (fun p => A p.2) J‖ := by
  refine MetricBundle.jets_induction (P := fun J : CylinderSobolev =>
    m * ‖(MetricBundle.trivial circleMetric.cylinder ℂ).jetValue J‖ ≤
      ‖periodicMap (fun p => A p.2) J‖) (isClosed_le (by fun_prop) (by fun_prop))
        (fun J w hc hJ => ?_) J
  have hw := MetricBundle.isSmooth_trivial.1 hJ.isSmooth
  have hu := isPeriodicField_comp_exp hw
  have hG := hu.cylinderOperator hA
  have hg := contMDiff_onCylinder hG.smooth hG.periodic
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hA.contDiff.continuous hA.periodic
  have ha : MemLp (onCylinder fun p => A p.2) ∞ circleMetric.cylinder.volume :=
    memLp_top_of_bound (aestronglyMeasurable_onCylinder
      (hA.contDiff.continuous.comp continuous_snd)) C (.of_forall fun _ => hC _)
  let G (q : ℝ × ℝ) : ℂ := cylinderOperator (fun _ => A)
    (fun s t => w (s, Circle.exp (2 * Real.pi * t))) q.1 q.2
  have hGg (s t : ℝ) : onCylinder G (s, Circle.exp (2 * Real.pi * t)) = G (s, t) :=
    onCylinder_exp (f := G) hG.periodic s t
  have h1 : periodicMap (fun p => A p.2) J =ᵐ[circleMetric.cylinder.volume]
      onCylinder G := by
    filter_upwards [coeFn_periodicMap ha J, hJ.coeFn_diracOperator ![.id ℝ ℂ, mulI], hJ.fst_ae_eq]
      with p h1 h2 h3
    obtain ⟨ζ, rfl⟩ := circularPoint_surjective p
    rw [h1, h2, Fin.sum_univ_two, MetricBundle.deriv_trivial, MetricBundle.deriv_trivial]
    refine Eq.trans ?_ ((cylinderOperator_comp_exp hw (a := fun p => A p.2)
      (fun _ t => hA.periodic t) ζ.re ζ.im).symm.trans (hGg _ _).symm)
    exact congrArg (fun z => _ + onCylinder (fun p => A p.2) (circularPoint ζ) z) h3
  have h2 := (integral_norm_loop_sq hg ((Lp.memLp _).ae_eq h1)).2
  have h3 := (integral_norm_loop_sq hw ((Lp.memLp _).ae_eq hJ.fst_ae_eq)).2
  have h4 (s : ℝ) : (isPeriodicField_comp_exp hg).loop s = hG.loop s :=
    Subtype.ext (funext fun t => hGg s t)
  simp only [h4] at h2
  have h5 := mul_integral_norm_sq_le hA hm h hu (.of_support_subset_isCompact
    (hc.isCompact.image continuous_fst) fun s hs => by
      by_contra h'
      exact hs (Subtype.ext (funext fun t => image_eq_zero_of_notMem_tsupport (f := w)
        (x := (s, Circle.exp (2 * Real.pi * t))) fun h'' => h' ⟨_, h'', rfl⟩)))
  rw [h3, h2, ← FurtherProofs.PropertyP.norm_sq_eq_integral hJ.fst_ae_eq,
    ← FurtherProofs.PropertyP.norm_sq_eq_integral h1, ← mul_pow] at h5
  exact (pow_le_pow_iff_left₀ (mul_nonneg hm (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 h5

/-- Terms of order zero which are small in comparison with a lower bound. -/
private theorem isInvertible_of_le {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {j : E →L[ℝ] V} {S T : E →L[ℝ] F} (hS : S.IsInvertible) {m r : ℝ}
    (hr : 0 ≤ r) (hrm : r < m) (h : ∀ x, m * ‖j x‖ ≤ ‖S x‖)
    (hT : ∀ x, ‖T x - S x‖ ≤ r * ‖j x‖) : T.IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  have hm : 0 < m := hr.trans_lt hrm
  set P : F →L[ℝ] F := -((T - (e : E →L[ℝ] F)) ∘L (e.symm : F →L[ℝ] E))
  have h1 : ‖P‖ < 1 := by
    rw [norm_neg]
    refine (ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hr hm.le) fun y => ?_).trans_lt
      ((div_lt_one hm).2 hrm)
    have h2 := h (e.symm y)
    rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, ← le_div_iff₀' hm] at h2
    refine (hT (e.symm y)).trans ((mul_le_mul_of_nonneg_left h2 hr).trans_eq ?_)
    ring
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h1
  have h2 : T = (u : F →L[ℝ] F) ∘L e := by
    rw [hu]
    ext x
    simp [P]
  rw [h2]
  exact .comp ⟨ContinuousLinearEquiv.unitsEquiv ℝ F u, rfl⟩ ⟨e, rfl⟩

/-- **Symmetric and nondegenerate loops** give invertible operators. -/
theorem isInvertible_periodicMap (hA : IsSymmetricLoop A) (hn : IsNondegeneratePotential A) :
    (periodicMap fun p => A p.2).IsInvertible := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hA.contDiff.continuous hA.periodic
  have h := periodicMap_eq_cylinderLine (a := fun p => A p.2) (b := .const ℝ (loopTerm A))
    (hA.contDiff.continuous.comp continuous_snd) (fun _ => hA.contDiff) (fun _ => hA.periodic)
      (fun _ => hC _) fun _ => rfl
  exact h ▸ exists_loopTerm.choose_spec.2.2 A hA hn

variable {x : ℝ → ℝ}

/-- The values of a function which is constant for large and for small times are an interval. -/
private theorem exists_range_eq (hx : Continuous x) {R : ℝ} (h1 : ∀ s, R ≤ s → x s = x R)
    (h2 : ∀ s, s ≤ -R → x s = x (-R)) : ∃ c r, 0 ≤ r ∧ range x = Icc (c - r) (c + r) := by
  have h3 : range x = x '' Icc (-|R|) |R| := by
    refine (range_subset_iff.2 fun s => ?_).antisymm (image_subset_range _ _)
    have h3 := neg_le_self (abs_nonneg R)
    rcases le_total |R| s with h | h
    · exact ⟨|R|, ⟨h3, le_rfl⟩, (h1 _ (le_abs_self R)).trans (h1 s ((le_abs_self R).trans h)).symm⟩
    rcases le_total s (-|R|) with h' | h'
    · have h4 := neg_le_neg (le_abs_self R)
      exact ⟨-|R|, ⟨le_rfl, h3⟩, (h2 _ h4).trans (h2 s (h'.trans h4)).symm⟩
    · exact ⟨s, ⟨h', h⟩, rfl⟩
  have h4 := eq_Icc_of_connected_compact (isConnected_range hx) (h3 ▸ isCompact_Icc.image hx)
  have h5 : x 0 ∈ Icc (sInf (range x)) (sSup (range x)) := h4 ▸ mem_range_self 0
  refine ⟨(sInf (range x) + sSup (range x)) / 2, (sSup (range x) - sInf (range x)) / 2,
    div_nonneg (sub_nonneg.2 (h5.1.trans h5.2)) zero_le_two,
      h4.trans (congrArg₂ Icc (by ring) (by ring))⟩

/-- The operators with the terms `A + x` and `A + c`. -/
private theorem isInvertible_add (hA : IsSymmetricLoop A) (hx : Continuous x) {c r : ℝ}
    (hr : 0 ≤ r) (hcr : range x = Icc (c - r) (c + r))
    (hAx : ∀ s, IsNondegeneratePotential fun t => A t + x s • .id ℝ ℂ) :
    (periodicMap fun p => A p.2 + x p.1 • .id ℝ ℂ).IsInvertible := by
  have hc : c ∈ range x := hcr ▸ ⟨sub_le_self c hr, le_add_of_nonneg_right hr⟩
  have hn (μ : ℝ) (hμ : μ ∈ range x) : IsNondegeneratePotential fun t => A t + μ • .id ℝ ℂ := by
    obtain ⟨s, rfl⟩ := hμ
    exact hAx s
  obtain ⟨m, hm, h1⟩ := exists_lt_norm_loopOperator hA fun μ hμ => hn μ (hcr ▸ hμ)
  have hAc := hA.add_smul_id c
  refine isInvertible_of_le (isInvertible_periodicMap hAc (hn c hc)) hr hm
    (mul_norm_jetValue_le hAc (hr.trans hm.le) h1) fun J => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hA.contDiff.continuous hA.periodic
  have h2 {y : ℝ → ℝ} (hy : Continuous y) (hyr : ∀ s, |y s - c| ≤ r) :
      MemLp (onCylinder fun p => A p.2 + y p.1 • .id ℝ ℂ) ∞ circleMetric.cylinder.volume := by
    refine memLp_top_of_bound (aestronglyMeasurable_onCylinder
      ((hA.contDiff.continuous.comp continuous_snd).add
        ((hy.comp continuous_fst).smul continuous_const))) (C + (|c| + r)) (.of_forall fun p => ?_)
    refine (norm_add_le _ _).trans (add_le_add (hC _) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    linarith [abs_sub_abs_le_abs_sub (y p.1) c, hyr p.1]
  have h3 (s : ℝ) : |x s - c| ≤ r := by
    have h3 : x s ∈ Icc (c - r) (c + r) := hcr ▸ mem_range_self s
    exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  filter_upwards [coeFn_periodicMap (h2 hx h3) J,
    coeFn_periodicMap (h2 (y := fun _ => c) continuous_const fun _ => by simpa) J,
    Lp.coeFn_sub (periodicMap (fun p => A p.2 + x p.1 • .id ℝ ℂ) J)
      (periodicMap (fun p => A p.2 + c • .id ℝ ℂ) J)] with p h4 h5 h6
  rw [h6, Pi.sub_apply, h4, h5, add_sub_add_left_eq_sub]
  set v := (MetricBundle.trivial circleMetric.cylinder ℂ).jetValue J p
  have h7 : onCylinder (fun p => A p.2 + x p.1 • .id ℝ ℂ) p v -
      onCylinder (fun p => A p.2 + c • .id ℝ ℂ) p v = (x p.1 - c) • v := by
    simp only [onCylinder, add_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
    abel
  rw [h7, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h3 _) (norm_nonneg v)

/-- **Loops and numbers**: equations without further unknowns and equations. -/
theorem CylinderSystem.isRegular_add (hA : Ends.IsSymmetricLoop A) (hx : Continuous x)
    {b : ℤˣ → ℝ} (hb : ∃ R : ℝ, ∀ (σ : ℤˣ) (s : ℝ), R ≤ σ * s → x s = b σ)
    (hAx : ∀ s, IsNondegeneratePotential fun t => A t + x s • .id ℝ ℂ) :
    CylinderSystem.IsRegular ⟨fun p => A p.2 + x p.1 • .id ℝ ℂ, fun σ t => A t + b σ • .id ℝ ℂ,
      0, 0, Fin.elim0, Fin.elim0⟩ := by
  obtain ⟨R, hR⟩ := hb
  have hn (σ : ℤˣ) : IsNondegeneratePotential fun t => A t + b σ • .id ℝ ℂ := by
    rw [← hR σ (σ * R) (by
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul])]
    exact hAx _
  obtain ⟨c, r, hr, hcr⟩ := exists_range_eq hx (R := R)
    (fun s hs => (hR 1 s (by simpa)).trans (hR 1 R (by simp)).symm) fun s hs =>
      (hR (-1) s (by simpa using le_neg_of_le_neg hs)).trans (hR (-1) (-R) (by simp)).symm
  refine ⟨(hA.contDiff.continuous.comp continuous_snd).add
    ((hx.comp continuous_fst).smul continuous_const), fun s => (hA.add_smul_id (x s)).contDiff,
      fun s => (hA.add_smul_id (x s)).periodic, fun σ => hA.add_smul_id (b σ), hn, ⟨R,
        fun σ s t hs => congrArg (fun y => A t + y • ContinuousLinearMap.id ℝ ℂ) (hR σ s hs)⟩,
          fun f hf => ?_, ⟨0, rfl⟩, ?_⟩
  · rcases hf with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0
  · have h1 {S : CylinderSobolev × (Fin 0 → ℝ) →L[ℝ] CylinderSquare × (Fin 0 → ℝ)}
        (h : (corner S).IsInvertible) : S.IsInvertible := by
      rw [eq_withoutBorder S]
      exact isInvertible_withoutBorder h
    refine h1 ?_
    rw [CylinderSystem.operator, corner_borderedBy]
    exact isInvertible_add hA hx hr hcr hAx

end FarFloer.Taubes
