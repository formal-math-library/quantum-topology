/-
Obstructions along trajectories of monopoles belong to the cokernel of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction

/-!
# Obstructions and the linearised equations

A decaying solution of the adjoint of the linearised equation along a trajectory is a square
integrable section over the cylinder.  It is orthogonal to the image of the linearised perturbed
Seiberg-Witten equations with any gauge fixing.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsEquationMap.ae_jetValue_fderiv`: the derivative of the
  equations near a trajectory.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_coeFn_ae_eq`: obstructions as sections over the
  cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.not_surjective`: where there is an obstruction, the
  linearised equations are not onto.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A sum of operators is not onto if the images of both are orthogonal to one vector. -/
private theorem not_surjective_of_inner {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {ι : Y →L[ℝ] Z} (hι : DenseRange ι) {f : Z} (hf : f ≠ 0) {A B : X →L[ℝ] Y}
    (hA : ∀ x, ⟪f, ι (A x)⟫ = 0) (hB : ∀ x, ⟪f, ι (B x)⟫ = 0) :
    ¬ Function.Surjective (A + B) := fun h => hf <| hι.eq_zero_of_inner_left ℝ fun y => by
  obtain ⟨x, rfl⟩ := h y
  rw [add_apply, map_add, inner_add_right, hA, hB, add_zero]

namespace SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {c : ℝ → D.Slice → ℝ} {b z k : ℝ → MonopoleFloer.Field D.Slice}
  {u v w : ℝ × D.Slice → PairSpace} {x y : MonopoleFloer.Field D.Slice}
  {J J' : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- A shortcut: without it this instance is hard to find. -/
local instance : SMul ℝ D.spinc.pairs.secondJets := Submodule.smul _

/-- The scalar product of two pairs on the cylinder at a point, one of them in temporal gauge. -/
theorem inner_pathEquiv (c : ℝ → D.Slice → ℝ) (z k : ℝ → MonopoleFloer.Field D.Slice) (t : ℝ)
    (y : D.Slice) : ⟪D.pathEquiv (c, z) (t, y), D.pathEquiv (0, k) (t, y)⟫ =
      ⟪(z t).2 y, (k t).2 y⟫ + 1 / 4 * ∑ i, (z t).1 y i * (k t).1 y i := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero y
  have h1 : ⟪(D.pathEquiv (c, z) (t, y)).snd, (D.pathEquiv (0, k) (t, y)).snd⟫ =
      ⟪(z t).2 y, (k t).2 y⟫ :=
    (congrArg₂ _ (hr _) (hr _)).trans ((Unitary.mulRight ℝ r).inner_map_map _ _)
  have h2 : ⟪(D.pathEquiv (c, z) (t, y)).fst, (D.pathEquiv (0, k) (t, y)).fst⟫ =
      1 / 4 * ∑ i, (z t).1 y i * (k t).1 y i := by
    have h3 (i : Fin 3) : ⟪(z t).1 y i / 2, (k t).1 y i / 2⟫ =
        1 / 4 * ((z t).1 y i * (k t).1 y i) := by
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.mul_sum]
    refine (PiLp.inner_apply _ _).trans ((Fin.sum_univ_succ _).trans ?_)
    exact (congrArg₂ (· + ·) (inner_zero_right _) (Finset.sum_congr rfl fun i _ => h3 i)).trans
      (zero_add _)
  exact (WithLp.prod_inner_apply _ _).trans ((congrArg₂ (· + ·) h2 h1).trans (add_comm _ _))

/-- The scalar product of two fields on a slice is that on the cylinder. -/
theorem fieldInner_eq_integral (c : ℝ → D.Slice → ℝ) (z k : ℝ → MonopoleFloer.Field D.Slice)
    (t : ℝ) : fieldInner D.frame (z t) (k t) =
      ∫ y, ⟪D.pathEquiv (c, z) (t, y), D.pathEquiv (0, k) (t, y)⟫ ∂D.metric.volume :=
  integral_congr_ae (μ := frameVolume D.frame)
    (ae_of_all _ fun y => (inner_pathEquiv c z k t y).symm)

/-- The scalar product of two paths of fields on the cylinder. -/
theorem integral_inner_pathEquiv (h : Integrable (fun q => ⟪D.pathEquiv (c, z) q,
      D.pathEquiv (0, k) q⟫) D.metric.cylinder.volume) :
    Integrable (fun t => fieldInner D.frame (z t) (k t)) ∧
      ∫ q, ⟪D.pathEquiv (c, z) q, D.pathEquiv (0, k) q⟫ ∂D.metric.cylinder.volume =
        ∫ t, fieldInner D.frame (z t) (k t) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  rw [MetricFrame.volume_cylinder] at h ⊢
  simp only [fieldInner_eq_integral c]
  exact ⟨h.integral_prod_left, integral_prod _ h⟩

/-- **The derivative of the equations** near a trajectory, in every gauge. -/
theorem IsEquationMap.ae_jetValue_fderiv (hF' : D.IsEquationMap b p F) (hF : ContDiff ℝ ∞ F)
    (hp : IsTame D.isLocalFrameOn D.field p) (hz : IsSmoothFamily z)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (h : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hk : D.spinc.pairs.IsSmooth (D.pathEquiv (c, k)))
    (hJ' : D.spinc.pairs.IsSecondJet J'.1 fun q => turnPair (g q) (D.pathEquiv (c, k) q)) :
    D.spinc.targets.jetValue (fderiv ℝ F J J') =ᵐ[D.metric.cylinder.volume] fun q =>
      turnPair (g q) (D.pathEquiv (0, fun t => pairFlow D.isLocalFrameOn D.field p z k t +
        orbitDirection D.isLocalFrameOn D.field (z t) (c t)) q) := by
  have h2 : HasDerivAt (fun s : ℝ => F (J + s • J')) (fderiv ℝ F J J') 0 :=
    (hF.differentiable (by simp) J).hasFDerivAt.hasLineDerivAt J'
  refine ae_eq_of_hasDerivAt (D.spinc.targets.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
    (.id ℝ _) (f := fun s q => turnPair (g q)
      (D.equation p (D.pathEquiv (0, z) + s • D.pathEquiv (c, k)) q)) (fun s => ?_)
        (ae_of_all _ fun q => (turnPair (g q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hasDerivAt_equation hp.smooth hz hk q))
  have h3 : D.pathEquiv (0, b) + (fun q => v q + s • turnPair (g q) (D.pathEquiv (c, k) q)) =
      gauge D.metric.cylinder g (D.pathEquiv (0, z) + s • D.pathEquiv (c, k)) := by
    funext q
    refine (add_assoc _ _ _).symm.trans ((congrArg (· + _) (congrFun h q).symm).trans ?_)
    have h5 (a b : ℍ[ℝ]) : phase (g q) a + s • phase (g q) b = phase (g q) (a + s • b) := by
      rw [map_add, map_smul]
    exact ofLp_injective 2 (Prod.ext (sub_add_eq_add_sub _ _ _) (h5 _ _))
  have h4 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z) + s • D.pathEquiv (c, k)) :=
    (isSmooth_path.2 ⟨contMDiff_const, hz⟩).add (hk.const_smul s)
  filter_upwards [hF' (J + s • J') _ (hJ.add (hJ'.smul s))] with q hq
  exact hq.trans ((congrArg (D.equation p · q) h3).trans (equation_gauge hp hg h1 h4 q))

/-- Gauge transformations act on smooth variations. -/
theorem isSmooth_turnPair {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (hw : D.spinc.pairs.IsSmooth w) :
    D.spinc.pairs.IsSmooth fun q => turnPair (g q) (w q) := by
  obtain ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 hw
  exact MetricBundle.isSmooth_prod.2
    ⟨h2, D.spinc.isParallelPairing_phase.isSmooth (MetricBundle.isSmooth_trivial.2 hg) h3⟩

/-- An operator is orthogonal to a section if it is so on smooth sections with compact support. -/
private theorem inner_eq_zero_of_forall {f : Lp PairSpace 2 D.metric.cylinder.volume}
    (h : ∀ (J' : D.spinc.pairs.secondJets) w, HasCompactSupport w →
      D.spinc.pairs.IsSecondJet J'.1 w → ⟪f, D.spinc.targets.jetValue (B J')⟫ = 0)
    (J' : D.spinc.pairs.secondJets) :
    ⟪f, D.spinc.targets.jetValue (B J')⟫ = 0 :=
  MetricBundle.secondJets_induction (P := fun J' => ⟪f, D.spinc.targets.jetValue (B J')⟫ = 0)
    (isClosed_eq (continuous_const.inner (D.spinc.targets.jetValue.continuous.comp B.continuous))
      continuous_const) h J'

/-- An integration by parts: obstructions annihilate the linearised equations. -/
theorem integral_fieldInner_pairFlow (hk : IsObstruction D.isLocalFrameOn D.field p z k)
    (hp : IsTame D.isLocalFrameOn D.field p) (hz : IsSmoothFamily z)
    {m : ℝ → MonopoleFloer.Field D.Slice} (h : D.spinc.pairs.IsSmooth (D.pathEquiv (c, m)))
    (hi : Integrable fun t => fieldInner D.frame (pairFlow D.isLocalFrameOn D.field p z m t +
      orbitDirection D.isLocalFrameOn D.field (z t) (c t)) (k t))
    (hs : HasCompactSupport fun t => fieldInner D.frame (m t) (k t)) :
    ∫ t, fieldInner D.frame (pairFlow D.isLocalFrameOn D.field p z m t +
      orbitDirection D.isLocalFrameOn D.field (z t) (c t)) (k t) = 0 := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨hc, hm⟩ := isSmooth_path.1 h
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => fieldInner D.frame (m t) (k t)) (fun t => ?_) hi
    ((contDiff_fieldInner he hm hk.smooth).continuous.integrable_of_hasCompactSupport hs)
  have h1 := isSmoothField_slice hm t
  have h2 := isSmoothField_slice hk.smooth t
  have h3 := isSmoothField_slice hz t
  have h4 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hm 1) t
  have hct : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c t) := hc.comp (contMDiff_const.prodMk contMDiff_id)
  have h5 : IsSmoothField (fieldDerivative (gradient he D.field p) ![m t] (z t)) :=
    isSmoothField_fieldDerivative (isSmoothMap_gradient hn hp.smooth) h3 h1
  have h6 := isSmoothField_orbitDirection hct hn h3
  refine (hasDerivAt_fieldInner_path he hm hk.smooth t).congr_deriv ?_
  rw [fieldInner_add_left he ⟨h4.1.add h5.1, h4.2.add h5.2⟩ h6 h2, pairFlow,
    fieldInner_add_left he h4 h5 h2, hk.flow,
    fieldInner_fieldDerivative_gradient D.contMDiff_field D.field_ne_zero hp h3 h1 h2,
    fieldInner_comm (orbitDirection he D.field (z t) (c t)) (k t), hk.fieldInner_eq_zero t _ hct,
    add_zero]

section

variable (hk : IsObstruction D.isLocalFrameOn D.field p z k) {g : ℝ × D.Slice → ℂ}
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
include hk hg h1

/-- **Obstructions as sections.**  An obstruction is a square integrable section over the cylinder,
in every gauge. -/
theorem exists_coeFn_ae_eq : ∃ f : Lp PairSpace 2 D.metric.cylinder.volume,
    (f =ᵐ[D.metric.cylinder.volume] fun q => turnPair (g q) (D.pathEquiv (0, k) q)) ∧
      (f = 0 → k = 0) := by
  have he := D.isLocalFrameOn
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hks : D.spinc.pairs.IsSmooth (D.pathEquiv (0, k)) :=
    isSmooth_path.2 ⟨contMDiff_const, hk.smooth⟩
  have hn (q : ℝ × D.Slice) (a : PairSpace) : ‖turnPair (g q) a‖ = ‖a‖ :=
    norm_turnPair_apply ⟨g q, mem_sphere_zero_iff_norm.2 (h1 q)⟩ a
  have hc : Continuous fun t => fieldInner D.frame (k t) (k t) :=
    (contDiff_fieldInner he hk.smooth hk.smooth).continuous
  have h0 (t : ℝ) : 0 ≤ fieldInner D.frame (k t) (k t) := by
    rw [fieldInner_eq_integral 0]
    exact integral_nonneg fun y => real_inner_self_nonneg
  have h2 : Integrable (fun q => ⟪D.pathEquiv (0, k) q, D.pathEquiv (0, k) q⟫)
      D.metric.cylinder.volume := by
    have hm := (hks.stronglyMeasurable.inner (𝕜 := ℝ) hks.stronglyMeasurable).aestronglyMeasurable
      (μ := D.metric.cylinder.volume)
    rw [MetricFrame.volume_cylinder] at hm ⊢
    refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun t => ?_, ?_⟩
    · simp only [inner_pathEquiv]
      exact integrable_frameVolume he (continuous_fieldInner (isSmoothField_slice hk.smooth t)
        (isSmoothField_slice hk.smooth t))
    · obtain ⟨C, δ, hδ, hC⟩ := hk.exists_fieldNorm_le
      refine ((hk.integrable_fieldNorm.const_mul |C|).mono' hc.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)).congr (ae_of_all _ fun t => ?_)
      · have hs := isSmoothField_slice hk.smooth t
        refine (abs_fieldInner_le he hs hs).trans (mul_le_mul_of_nonneg_right ((hC t).trans ?_)
          (Real.sqrt_nonneg _))
        exact (mul_le_mul (le_abs_self C) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 hδ.le) (abs_nonneg t))) (Real.exp_pos _).le (abs_nonneg C)).trans_eq
            (mul_one _)
      · exact (fieldInner_eq_integral 0 k k t).trans (integral_congr_ae (ae_of_all _ fun y =>
          (Real.norm_of_nonneg real_inner_self_nonneg).symm))
  have h3 : MemLp (fun q => turnPair (g q) (D.pathEquiv (0, k) q)) 2 D.metric.cylinder.volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (isSmooth_turnPair hg hks).stronglyMeasurable.aestronglyMeasurable).2 ?_
    simpa only [hn, real_inner_self_eq_norm_sq] using h2
  refine ⟨h3.toLp, h3.coeFn_toLp, fun hf => ?_⟩
  obtain ⟨h4, h5⟩ := integral_inner_pathEquiv h2
  have h6 : ∫ q, ⟪D.pathEquiv (0, k) q, D.pathEquiv (0, k) q⟫ ∂D.metric.cylinder.volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3.coeFn_toLp, hf ▸ Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume]
      with q h7 h8
    have h9 : ‖D.pathEquiv (0, k) q‖ = 0 := by rw [← hn q, ← h7, h8, Pi.zero_apply, norm_zero]
    rw [norm_eq_zero.1 h9, inner_zero_left, Pi.zero_apply]
  have h7 := (hc.ae_eq_iff_eq volume continuous_zero).1
    ((integral_eq_zero_iff_of_nonneg h0 h4).1 (h5.symm.trans h6))
  exact funext fun t => eq_zero_of_fieldInner_self he (isSmoothField_slice hk.smooth t)
    (congrFun h7 t)

variable {f : Lp PairSpace 2 D.metric.cylinder.volume}
  (hf : f =ᵐ[D.metric.cylinder.volume] fun q => turnPair (g q) (D.pathEquiv (0, k) q))
include hf

/-- Obstructions are orthogonal to the linearised equations. -/
theorem inner_jetValue_eq_zero (hp : IsTame D.isLocalFrameOn D.field p) (hz : IsSmoothFamily z)
    (hB : ∀ (J : D.spinc.pairs.secondJets) c m, D.spinc.pairs.IsSmooth (D.pathEquiv (c, m)) →
      D.spinc.pairs.IsSecondJet J.1 (fun q => turnPair (g q) (D.pathEquiv (c, m) q)) →
      D.spinc.targets.jetValue (B J) =ᵐ[D.metric.cylinder.volume] fun q =>
        turnPair (g q) (D.pathEquiv (0, fun t => pairFlow D.isLocalFrameOn D.field p z m t +
          orbitDirection D.isLocalFrameOn D.field (z t) (c t)) q)) :
    ⟪f, D.spinc.targets.jetValue (B J')⟫ = 0 := by
  refine inner_eq_zero_of_forall (fun J' w hw hJ' => ?_) J'
  -- the variation in temporal gauge
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun q => (starRingEnd ℂ) (g q) :=
    Complex.conjCLE.contDiff.contMDiff.comp hg
  have h2 := D.pathEquiv.surjective fun q => turnPair ((starRingEnd ℂ) (g q)) (w q)
  obtain ⟨⟨c, m⟩, hcm⟩ := h2
  have h3 (q : ℝ × D.Slice) : turnPair (g q) (D.pathEquiv (c, m) q) = w q := by
    have h4 : g q * (starRingEnd ℂ) (g q) = 1 := by simp [Complex.mul_conj', h1]
    rw [hcm]
    refine ofLp_injective 2 (Prod.ext rfl ((phase_mul _ _ _).symm.trans ?_))
    rw [h4, phase_one]
    rfl
  have h4 : D.spinc.pairs.IsSmooth (D.pathEquiv (c, m)) := by
    rw [hcm]
    exact isSmooth_turnPair hi hJ'.fst.isSmooth
  have h5 : (fun q => ⟪f q, D.spinc.targets.jetValue (B J') q⟫) =ᵐ[D.metric.cylinder.volume]
      fun q => ⟪D.pathEquiv (0, fun t => pairFlow D.isLocalFrameOn D.field p z m t +
        orbitDirection D.isLocalFrameOn D.field (z t) (c t)) q, D.pathEquiv (0, k) q⟫ := by
    refine (hf.comp₂ (fun a b : PairSpace => ⟪a, b⟫)
      (hB J' c m h4 (by simpa only [h3] using hJ'))).trans (ae_of_all _ fun q => ?_)
    have hn (a : PairSpace) : ‖turnPair (g q) a‖ = ‖a‖ :=
      norm_turnPair_apply ⟨g q, mem_sphere_zero_iff_norm.2 (h1 q)⟩ a
    beta_reduce
    rw [real_inner_comm]
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, hn]
  have h6 := integral_inner_pathEquiv
    ((L2.integrable_inner (𝕜 := ℝ) f (D.spinc.targets.jetValue (B J'))).congr h5)
  refine (integral_congr_ae h5).trans (h6.2.trans (integral_fieldInner_pairFlow hk hp hz h4 h6.1
    (HasCompactSupport.intro (hw.isCompact.image continuous_fst) fun t ht => ?_)))
  refine (fieldInner_eq_integral c m k t).trans (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
  have h7 : D.pathEquiv (c, m) (t, y) = 0 := (congrFun hcm (t, y)).trans (by
    rw [image_eq_zero_of_notMem_tsupport fun h => ht ⟨(t, y), h, rfl⟩, map_zero])
  exact (congrArg (⟪·, _⟫) h7).trans (inner_zero_left _)

omit hk hg h1 in
/-- Obstructions are orthogonal to the gauge fixing. -/
theorem inner_jetValue_fixing (hB : D.IsFixingMap u B) :
    ⟪f, D.spinc.targets.jetValue (B J')⟫ = 0 := by
  refine inner_eq_zero_of_forall (fun J' w _ hJ' => ?_) J'
  rw [L2.inner_def]
  refine (integral_congr_ae (hf.comp₂ (fun a b : PairSpace => ⟪a, b⟫) (hB J' w hJ'))).trans
    (integral_eq_zero_of_ae (ae_of_all _ fun q => ?_))
  refine (WithLp.prod_inner_apply _ _).trans ((congrArg₂ (· + ·) ((PiLp.inner_apply _ _).trans
    ((Fin.sum_univ_succ _).trans ?_)) (inner_zero_right _)).trans (add_zero 0))
  exact (congrArg₂ (· + ·) (inner_zero_left _)
    (Finset.sum_eq_zero fun i _ => inner_zero_right _)).trans (add_zero 0)

end

/-- **Obstructions belong to the cokernel** of the linearised equations, with any gauge fixing. -/
theorem not_surjective (hp : IsTame D.isLocalFrameOn D.field p)
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F) (hB : D.IsFixingMap u B)
    (hk : IsObstruction D.isLocalFrameOn D.field p z k) (hk0 : k ≠ 0) :
    ¬ Function.Surjective (fderiv ℝ F J + B) := by
  have h0 := h.isGaugeEquivalent
  obtain ⟨g, hg, h1, hgz⟩ := h0
  have h2 := exists_coeFn_ae_eq hk hg h1
  obtain ⟨f, hf, hf0⟩ := h2
  exact not_surjective_of_inner D.spinc.targets.denseRange_jetValue (fun h0 => hk0 (hf0 h0))
    (fun J' => inner_jetValue_eq_zero hk hg h1 hf hp hz.smooth fun J' c m =>
      hF'.ae_jetValue_fderiv hF hp hz.smooth h.isSecondJet hg h1 hgz)
    fun J' => inner_jetValue_fixing hf hB

end SliceDatum

end FurtherProofs.MonopoleKnot
