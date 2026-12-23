/-
Bounds for the gradients of a cylinder function on all marked bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.VelocityBound
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CylinderTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.PairingBound

/-!
# The size of cylinder functions

The parallel transports of all connections are rotations.  So the gradients of a cylinder function
on the connections of all marked bundles over a bifold have a common bound.

## Main result

* `FurtherProofs.Orbifold.Official.exists_norm_toFun_le`
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set InstantonWeb MeasureTheory
open FurtherProofs.InstantonKnot (HasLoopBound LoopSystem Plane)
open FurtherProofs.InstantonKnot.Official (contDiff_quaternionFunction eval_eq_of_isEmpty
  quaternionFunction)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open BifoldPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [T2Space M] {K U w : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}

/-- A line of one-forms. -/
private theorem ofForm_add_smul (hB : P.IsConnection B)
    {a b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnection a)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) (s : ℝ) :
    ofForm g hA P (a + s • b) = ofForm g hA P a + s • ofForm g hA P b := by
  have h := GaugeAnalysis.isOneForm_add (isOneForm_ofForm g ho hA hB ha.1)
    (GaugeAnalysis.isOneForm_smul s (isOneForm_ofForm g ho hA hB hb.1))
  rw [← ofForm_toForm g hA h, toForm_add, toForm_smul, toForm_ofForm g hA P ha.2,
    toForm_ofForm g hA P hb.2]

variable {D : CylinderDatum A U w} (χ : DiscBump D (regularPart A)) (k : Fin D.l)

/-- The loops of a cylinder function in the regular part of the orbifold. -/
private def regularLoop (p : ℝ × Plane) : RegularPart 𝓘(ℝ, Coord 3) (Bifold A) :=
  toRegular A (χ.loop k p.1 p.2)

/-- Near a point of the disc the value of a cylinder function is a function of holonomies. -/
private theorem exists_loopSystem [FiniteDimensional ℝ E] [IsManifold I ∞ M] (hB : P.IsConnection B)
    (L : SpinLift P (U \ (K ∪ w))) (hl : 0 < D.l) {y : Plane} (hy : ‖y‖ < 1) :
    ∃ S : LoopSystem (quaternionBundle g ho hA hB).onRegular (Fin D.l), y ∈ S.core ∧
      (∀ k, S.loop k = regularLoop χ k) ∧ ∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        D.value L (B + ofForm g hA P a) y = quaternionFunction (datum (disjoint_regularPart A) χ)
          (S.holonomy (a ∘ RegularPart.val) y) := by
  have hO := disjoint_regularPart A
  obtain ⟨V, R, h, hform⟩ := exists_isBundleMap_toRegular g ho hA hB
  obtain ⟨S, hS, hloop, hval⟩ := InstantonKnot.Official.exists_loopSystem (I := I) (metric hO g)
    (isOriented_atlas hO ho) (fun p => p.convex_domain) (isConnection_oneForm hO hB) (datum hO χ)
      (spinLift hO L (marked_eq hO)) hl hy
  refine ⟨S.map h rfl, mem_of_mem_nhds hS, fun k => funext fun p => congrArg (toRegular A)
    (hloop k p), fun a ha => ?_⟩
  have hb := isOneForm_ofForm g ho hA hB ha.1
  have hb' := isOneForm_oneForm hO hb
  have h1 := hval _ ⟨InstantonKnot.Official.isSmooth_toForm _ _ _ _ hb', fun _ _ =>
    FlatModel.spin_re _⟩ y (mem_of_mem_nhds hS)
  rw [InstantonKnot.Official.ofForm_toForm (I := I) (metric hO g) (isOriented_atlas hO ho)
    (fun p => p.convex_domain) (isConnection_oneForm hO hB) hb', ← oneForm_add,
    value_datum hO χ L ⟨_, (χ.loop ⟨0, hl⟩ 0 0).2⟩ (GaugeAnalysis.isConnection_add hB hb) hy.le] at h1
  have h2 := funext (hform _ hb)
  rw [toForm_ofForm g hA P ha.2] at h2
  exact h1.trans (congrArg (fun f => quaternionFunction (datum hO χ) (f y))
    ((S.holonomy_map h rfl (a ∘ RegularPart.val)).trans (congrArg S.holonomy h2.symm)).symm)

variable [MeasurableSpace M] [BorelSpace M]

variable {χ k} in
/-- The integral of a function over a solid torus is at most a multiple of its integral. -/
private theorem integral_regularLoop_le {C : ℝ≥0} (hC : HasLoopBound
      (metricFrame g ho hA).onRegular (regularLoop χ k) (2 * Real.pi) C) {β : Bifold A → ℝ}
    (hβ : Continuous β) (hβ0 : 0 ≤ β) :
    ∫ p in Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1, β (regularLoop χ k p).1 ≤
      C * ∫ x, β x ∂(metricFrame g ho hA).volume := by
  have hv := (metricFrame g ho hA).measurePreserving_val
  have hq := hC.contMDiff.continuous
  have h1 := Measure.map_mono hC.map_le hv.measurable
  rw [Measure.map_map hv.measurable hq.measurable, Measure.map_smul, hv.map_eq] at h1
  have hβi : Integrable β (metricFrame g ho hA).volume :=
    hβ.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_map (φ := fun p => (regularLoop χ k p).1) (f := β)
    (hv.measurable.comp hq.measurable).aemeasurable hβ.aestronglyMeasurable]
  refine (integral_mono_measure h1 (.of_forall hβ0)
    (hβi.smul_measure ENNReal.coe_ne_top)).trans_eq ?_
  rw [integral_smul_measure]
  simp

/-- The product of the gradient with a one-form is a derivative of the cylinder function. -/
private theorem integral_inner_toFun {hB : P.IsConnection B} {L : SpinLift P (U \ (K ∪ w))}
    {Q : SliceTerm (quaternionBundle g ho hA hB)} (hQ : ∀ a,
      (quaternionBundle g ho hA hB).IsConnection a → Q.function a = D.eval L (B + ofForm g hA P a))
    {a b : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnection a)
    (hb : (quaternionBundle g ho hA hB).IsConnection b) :
    ∫ x, ⟪Q.toFun a x, b x⟫ ∂(metricFrame g ho hA).volume =
      deriv (fun s : ℝ => D.eval L (B + ofForm g hA P (a + s • b))) 0 := by
  have h1 := Q.hasDerivAt_function 0 (ha.line hb)
  have h2 (x : Bifold A) : deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h2, zero_smul, add_zero, hQ _ ((ha.line hb).isConnection _)] at h1
  exact h1.deriv.symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private theorem exists_hasLoopBound : ∃ C : ℝ≥0, ∀ k,
    HasLoopBound (metricFrame g ho hA).onRegular (regularLoop χ k) (2 * Real.pi) C := by
  have h := (isIsometry_toRegular (I := I) g ho hA).isPositive
  have hq (k : Fin D.l) := χ.contMDiff_loop k
  have h1 : (toRegular A).toOpenPartialHomeomorph.MDifferentiable I 𝓘(ℝ, Coord 3) :=
    ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  refine InstantonKnot.exists_hasLoopBound _ (q := regularLoop χ)
    (fun k => (contMDiffOn_univ.1 h.contMDiffOn).comp (hq k)) (fun k p hp => ?_) _
  have h2 := mfderiv_comp p (h1.mdifferentiableAt (mem_univ (χ.loop k p.1 p.2)))
    ((hq k).mdifferentiableAt (by simp))
  refine (congrArg (fun L : ℝ × Plane →L[ℝ] Coord 3 => Function.Injective L) h2).mpr ?_
  exact (h1.mfderiv_injective (mem_univ _)).comp
    ((datum (disjoint_regularPart A) χ).immersion_q k p.1 p.2 hp)

/-- **The gradients** of a cylinder function on all marked bundles have a common bound. -/
theorem exists_norm_toFun_le (D : CylinderDatum A U w) : ∃ C : ℝ, ∀ {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))
    (Q : SliceTerm (quaternionBundle g ho hA hB)),
      (∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = D.eval L (B + ofForm g hA P a)) →
          ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ x, ‖Q.toFun a x‖ ≤ C := by
  classical
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    refine ⟨0, fun {P B} hB L Q hQ a ha =>
      (Q.isConnection ha).norm_le_of_integral_inner_le le_rfl fun b hb => ?_⟩
    rw [integral_inner_toFun g ho hA hQ ha hb]
    simp [eval_eq_of_isEmpty D L _ B]
  obtain ⟨χ⟩ := nonempty_discBump D
  obtain ⟨C, hC⟩ := exists_hasLoopBound g ho hA χ
  set f := quaternionFunction (datum (disjoint_regularPart A) χ)
  have hf : ContDiff ℝ ∞ f := contDiff_quaternionFunction _
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : Fin D.l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (Metric.mem_closedBall_self zero_le_one))
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    D.contDiff_μ.continuous.continuousOn
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨R * (3 * C * (D.l * C)) * m, fun {P B} hB L Q hQ a ha =>
    (Q.isConnection ha).norm_le_of_integral_inner_le (by positivity) fun b hb => ?_⟩
  have hb' := isOneForm_ofForm g ho hA hB hb.1
  have hB' := GaugeAnalysis.isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)
  set β : Bifold A → ℝ := fun x => ‖b x‖
  have hβ : Continuous β := hb.1.continuous_norm
  have hw := (quaternionBundle g ho hA hB).toMetricBundle.isWindow_onRegular
  -- the derivative of the value
  let G (y : Plane) : ℝ := ∑ k, ∫ t in Icc 0 (2 * Real.pi), β (regularLoop χ k (t, y)).1
  have hG0 (y : Plane) : 0 ≤ G y :=
    Finset.sum_nonneg fun k _ => integral_nonneg fun _ => norm_nonneg _
  have h1 (y : Plane) (hy : ‖y‖ < 1) : |deriv (fun s : ℝ => D.value L (B + ofForm g hA P a +
      s • ofForm g hA P b) y) 0| ≤ R * (3 * C * G y) := by
    obtain ⟨S, hS, hloop, hval⟩ := exists_loopSystem g ho hA χ hB L hl hy
    have h2 (s : ℝ) : D.value L (B + ofForm g hA P a + s • ofForm g hA P b) y =
        f (S.holonomy (a ∘ RegularPart.val + s • b ∘ RegularPart.val) y) := by
      rw [add_assoc, ← ofForm_add_smul g ho hA hB ha hb]
      exact hval _ ((ha.line hb).isConnection s)
    simp only [h2]
    refine (S.abs_deriv_holonomy_le (fun k => (hloop k).symm ▸ hC k) (hf.differentiable (by simp))
      (fun x hx => hR x (mem_closedBall_zero_iff.2 hx)) (hw.isConnection_comp ha)
        (hw.isConnection_comp hb) hS).trans_eq ?_
    simp only [hloop]
    rfl
  rw [integral_inner_toFun g ho hA hQ ha hb]
  simp only [ofForm_add_smul g ho hA hB ha hb, ← add_assoc]
  rw [(GaugeAnalysis.hasDerivAt_eval hB' hb').deriv]
  -- integrals over the disc
  have h2 (k : Fin D.l) : Integrable (fun p => β (regularLoop χ k p).1)
      ((volume.restrict (Icc 0 (2 * Real.pi))).prod
        (volume.restrict (Metric.closedBall (0 : Plane) 1))) := by
    rw [Measure.prod_restrict]
    exact (hβ.comp (continuous_subtype_val.comp
      (hC k).contMDiff.continuous)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall 0 1))
  have h3 : IntegrableOn G (Metric.closedBall 0 1) :=
    integrable_finsetSum _ fun k _ => (h2 k).integral_prod_right
  have h4 : ∫ y in Metric.closedBall 0 1, G y ≤
      D.l * (C * ∫ x, β x ∂(metricFrame g ho hA).volume) := by
    rw [integral_finsetSum _ fun k _ => (h2 k).integral_prod_right]
    refine (Finset.sum_le_card_nsmul _ _ (C * ∫ x, β x ∂(metricFrame g ho hA).volume)
      fun k _ => ?_).trans_eq (by simp)
    rw [← integral_prod_symm _ (h2 k), Measure.prod_restrict]
    exact integral_regularLoop_le g ho hA (hC k) hβ fun _ => norm_nonneg _
  refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le ((integrable_indicator_iff
    measurableSet_closedBall).2 (((h3.const_mul (3 * C)).const_mul R).mul_const m))
      (.of_forall fun y => ?_)).trans ?_)
  · by_cases hy : ‖y‖ < 1
    · have hy' := mem_closedBall_zero_iff.2 hy.le
      rw [indicator_of_mem hy', norm_mul]
      exact mul_le_mul (h1 y hy) (hm y hy') (norm_nonneg _) ((abs_nonneg _).trans (h1 y hy))
    · rw [hμ y (hr.le.trans (not_lt.1 hy)), mul_zero, norm_zero]
      exact indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg hR0 (mul_nonneg (by positivity)
        (hG0 y))) hm0) y
  · rw [integral_indicator measurableSet_closedBall, integral_mul_const, integral_const_mul,
      integral_const_mul]
    calc _ ≤ R * (3 * C * (D.l * (C * ∫ x, β x ∂(metricFrame g ho hA).volume))) * m := by gcongr
      _ = _ := by ring

end FurtherProofs.Orbifold.Official
