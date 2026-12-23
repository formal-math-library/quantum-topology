/-
Obstructions and kernels over orbifolds whose cylinder has a positive curvature term.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Good.FourthPower
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PositiveTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearDecay

/-!
# Vanishing theorems for positive curvature

Let the curvature term of the cylinder over a closed three-orbifold be positive on self-dual forms.
Then the linearised equation at an anti-self-dual connection over the cylinder has no obstructions.
The extended Hessian at a flat connection without parallel sections has no kernel.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.eq_zero_of_isObstruction`: obstructions.
* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_hessian_eq_zero`: the Hessian.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (adjoint_valueSymbol_succ consForm pathForm valueSymbol
  valueSymbol_zero)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {c : ℝ}

/-- **There are no obstructions** at anti-self-dual connections. -/
theorem SliceTerm.IsSolutionOn.eq_zero_of_isObstruction [ConnectedSpace N]
    (hT : T.cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c) {A ψ : ℝ × N → FormSpace}
    (hA : (0 : SliceTerm F).IsSolutionOn univ A)
    (hψ : (0 : SliceTerm F).line.IsObstruction A ψ) : ψ = 0 := by
  set G := F.cylinder.recentre hA.isConnection.1
  set μ := T.cylinder.volume
  have hG : G.values.IsSmooth ψ := hψ.isSmooth
  have hi : Integrable (fun p => ‖ψ p‖ ^ 2) μ := hψ.memLp.integrable_norm_pow two_ne_zero
  have hF (p : ℝ × N) (m : Fin 3) : PropertyP.selfDual (G.curvatureMap · · p) m = 0 :=
    norm_eq_zero.1 (le_antisymm ((hA.norm_selfDual_curvatureMap_le p m).trans_eq
      (mul_eq_zero_of_right 2 (congrArg NNReal.toReal (add_zero 0)))) (norm_nonneg _))
  have h0 (p : ℝ × N) : ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      (G.values.deriv i ψ p) = 0 := by
    let χ : ContDiffBump p.1 := ⟨1, 2, one_pos, one_lt_two⟩
    have hχ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => χ p.1 :=
      χ.contDiff.contMDiff.comp contMDiff_fst
    have hD := (G.isConnection_adjoint hψ.isSmooth hψ.re_eq_zero).1.smul hχ
    have hD' := hD.contMDiff_norm_sq.continuous
    have hs (t : ℝ) (ht : t ∉ Icc (p.1 - 2) (p.1 + 2)) : χ t = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq]
      exact le_of_not_ge fun h => ht ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩)
    have h1 : ∫ p, ‖χ p.1 • ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
        (G.values.deriv i ψ p)‖ ^ 2 ∂μ = 0 := by
      refine le_antisymm (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun K =>
        K ^ 2 * ∫ p in Icc (p.1 - 2) (p.1 + 2) ×ˢ univ, ‖ψ p‖ ^ 2 ∂μ) ?_ ?_)
        (integral_nonneg fun _ => sq_nonneg _)
      · have h1 : Continuous fun K : ℝ =>
            K ^ 2 * ∫ p in Icc (p.1 - 2) (p.1 + 2) ×ˢ univ, ‖ψ p‖ ^ 2 ∂μ := by fun_prop
        simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with K hK
        exact SliceTerm.integral_adjoint_sq_le hψ hA.isConnection χ.contDiff hs
          (fun t => (abs_of_nonneg χ.nonneg).trans_le χ.le_one) (le_of_lt hK) hK
    have h2 := congrFun ((hD'.ae_eq_iff_eq μ continuous_const).1 ((integral_eq_zero_iff_of_nonneg
      (fun _ => sq_nonneg _) (hD'.integrable_of_hasCompactSupport (HasCompactSupport.intro
        ((isCompact_Icc (a := p.1 - 2) (b := p.1 + 2)).prod isCompact_univ) fun q hq => by
          simp [hs q.1 fun h => hq ⟨h, mem_univ _⟩]))).1 h1)) p
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul] at h2
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have h1 := MetricBundle.gradient_eq_zero_of_sum_adjoint_eq_zero (G := G.toMetricBundle)
    (fun p w => (MetricBundle.sum_inner_values_le_neg hT G.toMetricBundle (hF p) w).trans
      (neg_nonpos.2 (by positivity))) hG h0 (C := ∫ p, ‖ψ p‖ ^ 2 ∂μ) fun L hL =>
        (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans
          (le_mul_of_one_le_right (integral_nonneg fun _ => sq_nonneg _) hL)
  have h2 (p q : ℝ × N) : ‖ψ p‖ = ‖ψ q‖ :=
    MetricBundle.norm_eq_of_deriv_eq_zero (F := G.values) isOpen_univ isPreconnected_univ
      (fun _ _ => hG.isDiffAt _) (fun y _ i => congrArg (fun a => a i) (congrFun h1 y))
        (mem_univ p) (mem_univ q)
  have hv : μ univ = ⊤ := by
    rw [show μ = _ from T.volume_cylinder, ← univ_prod_univ, Measure.prod_prod, Real.volume_univ]
    exact ENNReal.top_mul (isOpen_univ.measure_ne_zero _ univ_nonempty)
  funext p
  have h3 := hψ.memLp.norm
  simp only [fun q => h2 q p] at h3
  exact norm_eq_zero.1 (((memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h3).resolve_right
    fun h => h.ne hv)

/-- **The extended Hessian at a flat connection** without parallel sections has no kernel. -/
theorem QuaternionBundle.eq_zero_of_hessian_eq_zero (hT : T.cylinder.cover.HasPositiveTerm c)
    (hc : 0 < c) (hs : F.forms.IsSmooth 0)
    (hF : ∀ (i : Fin 3) x, F.curvature 0 (i + 1) (i + 2) x = 0)
    (hirr : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.gradient f = 0 → f = 0)
    {u : SmoothSection F.imaginaryPairs} (hu : F.hessian hs u = 0) : u = 0 := by
  obtain ⟨hu1, hu2⟩ := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  set ψ : ℝ × N → FormSpace := fun p => consForm 3 ℍ[ℝ] (u p.2).1
  have hψ : F.cylinder.forms.IsSmooth ψ := MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨
    fun k => (hu1 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp,
    fun k => (hu2 k).comp contMDiff_snd.contMDiffOn fun _ hp => hp⟩
  have hb : F.cylinder.IsConnection ψ :=
    ⟨hψ, fun p => Fin.cases (u p.2).2.1 fun i => (u p.2).2.2 i⟩
  have hv : F.cylinder.values = F.cylinder.forms := F.toMetricBundle.cylinder_values
  have hG : F.cylinder.values.IsSmooth ψ := hv ▸ hψ
  have hz (p : ℝ × N) : F.cylinder.forms.deriv 0 ψ p = 0 := by
    have hd := hψ.isDiffAt p
    obtain ⟨h1, h2⟩ := MetricBundle.isDiffAt_forms_cylinder hd
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · exact (MetricBundle.deriv_forms_cylinder_left hd 0).trans
        ((MetricBundle.cylinder_deriv_zero h1).trans (deriv_const p.1 (u p.2).1.fst))
    · exact (MetricBundle.deriv_forms_cylinder_right hd 0 i).trans (congrArg
        (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
          ((MetricBundle.cylinder_deriv_zero h2).trans (deriv_const p.1 (u p.2).1.snd)))
  have hdef (p : ℝ × N) : ∑ i, valueSymbol ℍ[ℝ] i (F.cylinder.forms.deriv i ψ p) = 0 := by
    have h1 := hb.consForm_deriv_add_hessian hs p
    have h2 : hb.isSmooth_pair.path p.1 = u := DFunLike.ext _ _ fun x =>
      Subtype.ext ((consForm 3 ℍ[ℝ]).symm_apply_apply _)
    have h3 : F.imaginaryPairs.cylinder.deriv 0 hb.pair p = 0 := by
      have h4 : hb.pair = fun p => u p.2 := funext fun p =>
        Subtype.ext ((consForm 3 ℍ[ℝ]).symm_apply_apply _)
      rw [MetricBundle.cylinder_deriv_zero (hb.isSmooth_pair.isDiffAt p), h4]
      exact deriv_const p.1 (u p.2)
    have h4 : pathForm (fun _ => (0 : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) p = 0 :=
      PiLp.ext (Fin.cases rfl fun i => rfl)
    rw [h2, hu, h3, QuaternionBundle.deformation_eq, h4] at h1
    simpa using h1.symm
  have h0 (p : ℝ × N) : ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i))
      (F.cylinder.values.deriv i ψ p) = 0 := by
    have h1 := hdef p
    rw [Fin.sum_univ_succ, hz, map_zero, zero_add] at h1
    rw [hv, Fin.sum_univ_succ, hz, map_zero, zero_add]
    simpa only [adjoint_valueSymbol_succ, neg_neg] using h1
  have hF' (p : ℝ × N) (m : Fin 3) :
      PropertyP.selfDual (F.cylinder.curvatureMap · · p) m = 0 := by
    have h1 : F.cylinder.curvatureMap 0 m.succ p = 0 :=
      F.toMetricBundle.curvatureMap_cylinder_zero m
    have h2 : F.cylinder.curvatureMap (m + 1).succ (m + 2).succ p =
      F.onCover.curvatureMap (m + 1) (m + 2) (OrbifoldSpace.lift p.2) :=
        F.toMetricBundle.curvatureMap_cylinder_succ (m + 1) (m + 2)
    rw [PropertyP.selfDual, h1, h2, zero_add]
    refine ContinuousLinearMap.ext fun q => ?_
    rw [F.onCover.curvatureMap_apply]
    exact (congrArg (⁅·, q⁆) (hF m p.2)).trans (by simp [Ring.lie_def])
  have hK (p : ℝ × N) (w : FormSpace) :=
    MetricBundle.sum_inner_values_le_neg hT F.cylinder.toMetricBundle (hF' p) w
  obtain ⟨B, hB⟩ := (isCompact_range u.isSmooth.continuous_norm).bddAbove
  have h1 := MetricBundle.gradient_eq_zero_of_sum_adjoint_eq_zero (G := F.cylinder.toMetricBundle)
    (fun p w => (hK p w).trans (neg_nonpos.2 (by positivity))) hG h0
      (C := B ^ 2 * (4 * T.volume.real univ)) fun L hL => by
        refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := B ^ 2) ?_
          fun p _ => ?_).trans_eq ?_)
        · exact (isCompact_Icc.prod isCompact_univ).measure_lt_top
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact ((consForm 3 ℍ[ℝ]).norm_map _).trans_le (hB ⟨p.2, rfl⟩)
        · rw [T.volume_cylinder, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith)]
          ring
  have h2 (p : ℝ × N) (m : Fin 3) : ψ p m.succ = 0 := by
    have h3 (i j : Fin 4) : F.cylinder.values.curvatureMap i j p (ψ p) = 0 := by
      rw [← MetricBundle.extDeriv_gradient (hG.isSmoothAt p), h1]
      have h4 (i : Fin 4) : F.cylinder.values.forms.deriv i 0 p = 0 :=
        MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
      simp [MetricBundle.extDeriv, h4]
    have h4 := hK p (ψ p)
    simp only [h3, map_zero, inner_zero_right, Finset.sum_const_zero] at h4
    have h6 : ∑ m : Fin 3, ‖ψ p m.succ‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.1 h4) hc)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h6 m (Finset.mem_univ m)))
  have h3 := hirr (fun x => (u x).1.fst) hu1 (fun x => (u x).2.1) (funext fun x =>
    PiLp.ext fun i => by
      have h4 : F.cylinder.forms.deriv i.succ ψ (0, x) = 0 := by
        rw [← hv]
        exact congrArg (fun a => a i.succ) (congrFun h1 (0, x))
      have hd := hψ.isDiffAt (0, x)
      have h5 := (MetricBundle.deriv_forms_cylinder_left hd i.succ).symm.trans
        (congrArg (fun a : FormSpace => a 0) h4)
      exact (MetricBundle.cylinder_deriv_succ (MetricBundle.isDiffAt_forms_cylinder hd).1
        i).symm.trans h5)
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrFun h3 x)
    (PiLp.ext fun i => h2 (0, x) i)))

end FurtherProofs.Orbifold
