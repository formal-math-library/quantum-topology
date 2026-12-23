/-
Variations in the kernel of the linearised equation which are tangent to the orbit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Slice

/-!
# Variations tangent to the orbit

The linearised equation contains the gauge fixing, so the forms in its kernel are coclosed.  If such
a form is the covariant derivative of a square integrable section, then it vanishes.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covForm_eq_zero_of_isCoclosed`: sections with a
  coclosed derivative.
* `FurtherProofs.InstantonKnot.Family.eq_zero_of_covForm_eq`: the kernel.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {f : M → ℍ[ℝ]}

section Coclosed

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- A coclosed derivative is small if there are cut-offs with small derivatives. -/
private theorem abs_integral_le_of_isCoclosed {χ : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hs : HasCompactSupport χ)
    (hχC : ∀ x i, |frameDeriv T.frame i χ x| ≤ C) (hA : F.IsConnection A) (hf : F.IsSmooth f)
    (hf0 : ∀ x, (f x).re = 0) (hbf : Integrable (fun x => ‖F.covForm A f x‖ * ‖f x‖) T.volume)
    (hc : F.IsCoclosed A (F.covForm A f)) : |∫ x, χ x * ‖F.covForm A f x‖ ^ 2 ∂T.volume| ≤
      √n * C * ∫ x, ‖F.covForm A f x‖ * ‖f x‖ ∂T.volume := by
  have hbs := (hA.covForm hf hf0).1
  have hb' := hbs.continuous_norm
  have hg : F.IsTest fun x => χ x • f x := ⟨MetricBundle.IsSmooth.smul hχ hf, hs.smul_right,
    fun x => by simp [hf0 x]⟩
  have h1 (x : M) : χ x * ‖F.covForm A f x‖ ^ 2 =
      ⟪F.covForm A f x, F.covForm A (fun x => χ x • f x) x⟫ -
        ⟪F.covForm A f x, T.tensorDeriv ℍ[ℝ] χ x (f x)⟫ := by
    rw [QuaternionBundle.covForm_fun_smul (hχ.mdifferentiableAt (by simp)) (hf.isDiffAt x) A,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h2 : Integrable (fun x => ⟪F.covForm A f x, F.covForm A (fun x => χ x • f x) x⟫)
      T.volume :=
    (hbs.contMDiff_inner (hA.covForm hg.isSmooth hg.re_eq_zero).1).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hg.hasCompactSupport
        fun x hx => by
          rw [QuaternionBundle.covForm_eq_zero_of_notMem_tsupport A hx, inner_zero_right])
  have h3 : Integrable (fun x => χ x * ‖F.covForm A f x‖ ^ 2) T.volume :=
    (hχ.continuous.mul (hb'.pow 2)).integrable_of_hasCompactSupport hs.mul_right
  have h4 : Integrable (fun x => ⟪F.covForm A f x, T.tensorDeriv ℍ[ℝ] χ x (f x)⟫) T.volume :=
    (h2.sub h3).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply, h1]; ring)
  rw [integral_congr_ae (ae_of_all _ h1), integral_sub h2 h4, hc _ hg, zero_sub, abs_neg,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hbf.const_mul _) (ae_of_all _ fun x => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((T.tensorDeriv ℍ[ℝ] χ x).le_of_opNorm_le
    (T.norm_tensorDeriv_le hC (hχC x)) _) (norm_nonneg _)

/-- **Square integrable sections with a coclosed derivative** are covariantly constant. -/
theorem QuaternionBundle.covForm_eq_zero_of_isCoclosed {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hA : F.IsConnection A) (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0)
    (hf2 : MemLp f 2 T.volume) (hf2' : MemLp (F.covForm A f) 2 T.volume)
    (hc : F.IsCoclosed A (F.covForm A f)) : F.covForm A f = 0 := by
  obtain ⟨ψ, C, hC, hψ, -, -, hb, h0, h1⟩ := hτ.exists_cutoffs
  have hb' : Continuous fun x => ‖F.covForm A f x‖ := (hA.covForm hf hf0).1.continuous_norm
  have hχ (m : ℕ) : ContMDiff I 𝓘(ℝ) ∞ fun x => ψ m (τ x) :=
    ((hψ m).contMDiff (n := ∞)).comp hτ.contMDiff
  have h2 (m : ℕ) := abs_integral_le_of_isCoclosed (C := C / (m + 1)) (by positivity) (hχ m)
    (hτ.hasCompactSupport_comp (h0 m)) (fun x i => (hb m x).2 i) hA hf hf0
      (hf2'.norm.integrable_mul hf2.norm) hc
  have h3 : Tendsto (fun m : ℕ => ∫ x, ψ m (τ x) * ‖F.covForm A f x‖ ^ 2 ∂T.volume) atTop
      (𝓝 (∫ x, ‖F.covForm A f x‖ ^ 2 ∂T.volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F.covForm A f x‖ ^ 2)
      (fun m => ((hχ m).continuous.mul (hb'.pow 2)).aestronglyMeasurable)
      hf2'.norm.integrable_sq (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul, norm_pow, norm_norm]
      exact mul_le_of_le_one_left (by positivity) (hb m x).1
    · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with m hm
      rw [h1 m _ (hN.le.trans (by exact_mod_cast hm.trans m.le_succ)), one_mul]
  have h4 : Tendsto (fun m : ℕ => √n * (C / (m + 1)) *
      ∫ x, ‖F.covForm A f x‖ * ‖f x‖ ∂T.volume) atTop (𝓝 0) := by
    have h5 := ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).const_mul
      (√n)
    have h6 := h5.mul_const (∫ x, ‖F.covForm A f x‖ * ‖f x‖ ∂T.volume)
    simpa using h6
  have h5 : ∫ x, ‖F.covForm A f x‖ ^ 2 ∂T.volume = 0 :=
    tendsto_nhds_unique h3 (squeeze_zero_norm h2 h4)
  have h6 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    hf2'.norm.integrable_sq).1 h5
  have h7 := ((hb'.pow 2).ae_eq_iff_eq T.volume continuous_const).1 h6
  exact funext fun x => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h7 x))

end Coclosed

variable [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

/-- The same for another metric which is equal to the first off a compact set. -/
private theorem covForm_eq_zero_of_isCoclosed_stretch {G : T.Stretch} {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A)
    (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0) (hf2 : MemLp f 2 T.volume)
    (hf2' : MemLp (F.covForm A f) 2 T.volume)
    (hc : (F.stretch G).IsCoclosed (G.components A) (G.components (F.covForm A f))) :
    F.covForm A f = 0 := by
  obtain ⟨⟨C, hY⟩, -⟩ := MetricBundle.exists_isJetField_forms (F := F.toMetricBundle) hK h
  have hA' := (F.isConnection_components G).2 hA
  have h1 : MemLp (G.components (F.covForm A f)) 2 (T.stretch G).volume := by
    refine MemLp.of_measure_le_smul ENNReal.coe_ne_top hY.volume_le (hf2'.of_le_mul (c := C)
      ((F.isConnection_components G).2
        (hA.covForm hf hf0)).1.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x => ?_))
    rw [← G.componentMap_apply]
    exact (G.componentMap ℍ[ℝ] x).le_of_opNorm_le (hY.norm_le x) _
  rw [← QuaternionBundle.covForm_components] at hc h1
  have h2 := (F.stretch G).covForm_eq_zero_of_isCoclosed (hτ.stretch hK h) hA' hf hf0
    (hf2.of_measure_le_smul ENNReal.coe_ne_top hY.volume_le) h1 hc
  rw [QuaternionBundle.covForm_components] at h2
  rw [← G.components_inv (F.covForm A f), h2]
  exact funext fun x => PiLp.ext fun i => by simp [MetricFrame.Stretch.components_apply]

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Family F Λ} {c : Λ → (M → FormSpace) → Φ} {l : Λ}
  {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
  {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}

/-- The forms in the kernel of the linearised problem are coclosed. -/
private theorem Family.isCoclosed_of_apply_eq_zero (hA : F.IsConnection A)
    (hL : (P.problem c).IsLinearization (l, A) L) (hJ : F.imaginaryForms.IsJet J.1 w)
    (h : (L (0, J)).1 = 0) :
    (F.stretch (P.metric l)).IsCoclosed ((P.metric l).components A)
      ((P.metric l).components fun y => toForm (w y)) := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have ha := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have h1 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  have h2 : F.theory.fixing (P.metric l) A (fun y => toForm (w y)) = 0 := by
    refine QuaternionBundle.fixing_eq_zero_of_ae hA ha ?_
    filter_upwards [Family.toForm_linearization hQ hA hL hJ,
      Perturbation.ae_majorant_ne_top (P := Q) ha.1 h1, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume]
      with x h3 h4 h5
    have h6 : Q.deriv A (fun y => toForm (w y)) x 0 = 0 :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).hasFDerivAt.comp_hasDerivAt 0
        (Perturbation.hasDerivAt_toFun hA ha x h4)).unique <|
          (hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
            (.of_forall fun t => Q.apply_zero x (hA.add (ha.const_smul t)))
    have h7 := congrArg (fun a : FormSpace => a 0) h3
    rw [h, h5, Pi.zero_apply, map_zero] at h7
    refine PiLp.ext (Fin.cases ?_ fun i => rfl)
    refine (add_zero _).symm.trans ((congrArg _ h6.symm).trans h7.symm)
  refine (QuaternionBundle.isCoclosed_iff ((F.isConnection_components _).2 hA)
    ((F.isConnection_components _).2 ha)).2 fun x =>
      congrArg (fun a : FormSpace => a 0) (congrFun h2 x)

/-- **Forms in the kernel which are tangent to the orbit** vanish, if the section is square
integrable. -/
theorem Family.eq_zero_of_covForm_eq {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hA : F.IsConnection A) (hL : (P.problem c).IsLinearization (l, A) L)
    (hJ : F.imaginaryForms.IsJet J.1 w) (h : (L (0, J)).1 = 0) (hf : F.IsSmooth f)
    (hf0 : ∀ x, (f x).re = 0) (hf2 : MemLp f 2 T.volume)
    (hfw : F.covForm A f = fun y => toForm (w y)) : J = 0 := by
  have hc := Family.isCoclosed_of_apply_eq_zero hA hL hJ h
  rw [← hfw] at hc
  have h1 : MemLp (F.covForm A f) 2 T.volume := by
    rw [hfw]
    exact toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp J.1.fst))
  have h2 := covForm_eq_zero_of_isCoclosed_stretch P.isCompact_core
    (fun x hx => P.metric_eq_one l hx) hτ hA hf hf0 hf2 h1 hc
  rw [hfw] at h2
  have h3 : w = 0 := funext fun x => toForm.injective ((congrFun h2 x).trans (map_zero _).symm)
  refine F.imaginaryForms.injective_jetValue ((Lp.ext ?_).trans (map_zero _).symm)
  exact hJ.fst_ae_eq.trans (by rw [h3]; exact (Lp.coeFn_zero _ _ _).symm)

end FurtherProofs.InstantonKnot
