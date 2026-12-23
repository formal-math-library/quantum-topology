/-
Primitives of the derivatives of sections of the sum of a trivial line and a curved one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealForms

/-!
# Primitives for the bundle of a line bundle of constant curvature

The imaginary sections of the bundle `ℂ + L j` are the sums of functions and of sections of `L`.  If
the curvature of `L` is constant and not zero on the first plane of the frame, the derivative bounds
the sections of `L`, and it bounds the functions with mean zero by the inequality of Poincaré.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.HasConstantCurvature.integral_le_gradient`: sections
  of the line bundle.
* `FurtherProofs.InstantonKnot.LineBundle.hasPrimitives_zero`: the sums.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section Gap

variable {T : MetricFrame I M 4} {κ : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {n : V →ₗ[ℝ] V} {c₁ c₂ : ℝ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- **The lower bound of the Laplacian** on the sections of a line bundle of constant curvature. -/
theorem MetricBundle.HasConstantCurvature.integral_le_gradient
    (hF : F.HasConstantCurvature n c₁ c₂) (hT : T.IsSurfaceTimesPlane κ) {u : M → V}
    (hu : F.IsSmooth u) (hc : HasCompactSupport u) :
    c₁ * ∫ x, ‖u x‖ ^ 2 ∂T.volume ≤ ∫ x, ‖F.gradient u x‖ ^ 2 ∂T.volume := by
  have hn : IsParallel F F (-n) := ⟨fun hk p => by simp [hF.isParallel.turn hk],
    fun hk i p => by simp [hF.isParallel.form hk]⟩
  have hA := hT.isParallel_quarterTurns hn (L' := 0) ⟨by simp, by simp⟩
  have h1 := MetricBundle.neg_integral_inner_divergence_le hA (norm_quarterTurns_le
    (fun p => by simp [hF.norm_apply]) (by simp)) hu hc
  have h2 (x : M) : F.divergence (fun y => quarterTurns (-n) 0 (F.gradient u y)) x =
      -(c₁ • u x) := by
    have h3 : F.extDeriv (F.gradient u) 0 1 x = c₁ • n (u x) := by
      have h4 := (hT.isParallel_forms_proj F le_rfl).curvatureMap 0 1 x
        (WithLp.toLp 2 fun _ => u x)
      rw [hF.forms_curvatureMap hT] at h4
      rw [F.extDeriv_gradient (hu.isSmoothAt x)]
      simpa [planeForm, quarterTurns] using h4
    rw [MetricBundle.extDeriv, sub_eq_iff_eq_add] at h3
    simp only [MetricBundle.divergence, hA.deriv ((MetricBundle.isSmooth_gradient hu).isDiffAt x)]
    simp [Fin.sum_univ_four, quarterTurns, h3, hF.apply_apply]
  simp only [h2, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, integral_neg,
    neg_neg, integral_const_mul] at h1
  exact h1

end Gap

namespace LineBundle

open MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T)

omit [FiniteDimensional ℝ E] in
/-- The multiples of the imaginary unit in a section are functions. -/
theorem isParallel_imI : IsParallel L.toQuaternionBundle.toMetricBundle (trivial T ℝ)
    (QuaternionAlgebra.imIₗ (-1) 0 (-1)) where
  turn _ _ := rfl
  form {k x} _ i _ := (mul_zero (L.rate k i x)).symm

omit [FiniteDimensional ℝ E] in
/-- The other parts are sections of the line bundle. -/
theorem isParallel_partJ : IsParallel L.toQuaternionBundle.toMetricBundle L.toMetricBundle
    partJ where
  turn _ _ := rfl
  form {k x} _ i p := (map_smul partJ (L.rate k i x) (timesJ (Complex.I * partJ p))).symm

omit [FiniteDimensional ℝ E] in
/-- The multiples of the imaginary unit are sections. -/
theorem isParallel_toSpanSingleton : IsParallel (trivial T ℝ) L.toQuaternionBundle.toMetricBundle
    (LinearMap.toSpanSingleton ℝ ℍ[ℝ] (ofPair Complex.I 0)) where
  turn {k x} _ r := by
    show lineTurn (L.phase k x) (r • ofPair Complex.I 0) = r • ofPair Complex.I 0
    rw [map_smul, lineTurn_ofPair, mul_zero]
  form {k x} _ i r := by
    show L.rate k i x • timesJ (Complex.I * partJ (r • ofPair Complex.I 0)) = (0 : ℝ) • _
    have h : partJ (ofPair Complex.I 0) = 0 := rfl
    rw [map_smul, h, smul_zero, mul_zero, map_zero, smul_zero, zero_smul]

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

private theorem eLpNorm_le_of_integral {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u : X → V} {v : X → W} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) {C : ℝ≥0}
    (h : ∫ x, ‖u x‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ) : eLpNorm u 2 μ ≤ C * eLpNorm v 2 μ := by
  rw [← norm_sq_eq_integral hu.coeFn_toLp, ← norm_sq_eq_integral hv.coeFn_toLp, ← mul_pow] at h
  have h1 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  rw [← Lp.enorm_toLp hu, ← Lp.enorm_toLp hv, enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact_mod_cast h1

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The covariant derivative for the reference connection. -/
private theorem covForm_zero_apply (φ : M → ℍ[ℝ]) (x : M) (i : Fin n) :
    L.toQuaternionBundle.covForm 0 φ x i = L.toQuaternionBundle.deriv i φ x := by
  rw [QuaternionBundle.covForm_apply, add_eq_left]
  simp [Ring.lie_def]

private theorem norm_sq_eq {q : ℍ[ℝ]} (h : q.re = 0) : ‖q‖ ^ 2 = ‖q.imI‖ ^ 2 + ‖partJ q‖ ^ 2 := by
  have h1 : ‖partJ q‖ ^ 2 = q.imJ ^ 2 + q.imK ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rfl
  rw [h1, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h, Real.norm_eq_abs,
    sq_abs]
  ring

variable {T : MetricFrame I M 4} {L : LineBundle T} {κ : ℝ} {J : ℂ →ₗ[ℝ] ℂ} {c₁ c₂ : ℝ} {C : ℝ≥0}
  (hT : T.IsSurfaceTimesPlane κ) (hL : L.toMetricBundle.HasConstantCurvature J c₁ c₂)
  (hC : ∀ J : (trivial T ℝ).jets, ∫ x, (trivial T ℝ).jetValue J x ∂T.volume = 0 →
    ‖(trivial T ℝ).jetValue J‖ ^ 2 ≤ C ^ 2 * ‖(trivial T ℝ).jetGradient J‖ ^ 2)
  (h1 : 1 ≤ C ^ 2 * c₁)
include hT hL hC h1

/-- The estimate for sections whose part along the imaginary unit has mean zero. -/
private theorem eLpNorm_le_covForm {φ : M → ℍ[ℝ]} (hφ : L.toQuaternionBundle.IsTest φ)
    (h0 : ∫ x, (φ x).imI ∂T.volume = 0) :
    eLpNorm φ 2 T.volume ≤ C * eLpNorm (L.toQuaternionBundle.covForm 0 φ) 2 T.volume := by
  have hf : (trivial T ℝ).IsSmooth fun x => (φ x).imI := L.isParallel_imI.isSmooth hφ.isSmooth
  have hg := L.isParallel_partJ.isSmooth hφ.isSmooth
  obtain ⟨J, hJ⟩ := hf.exists_isJet (.of_compactSpace _)
  have h2 := hC J ((integral_congr_ae hJ.fst_ae_eq).trans h0)
  have e1 : ‖(trivial T ℝ).jetValue J‖ ^ 2 = _ := norm_sq_eq_integral hJ.fst_ae_eq
  have e2 : ‖(trivial T ℝ).jetGradient J‖ ^ 2 = _ := norm_sq_eq_integral hJ.snd_ae_eq
  rw [e1, e2] at h2
  have h3 := hL.integral_le_gradient hT hg (.of_compactSpace _)
  have h4 (x : M) : ‖L.toQuaternionBundle.covForm 0 φ x‖ ^ 2 =
      ‖(trivial T ℝ).gradient (fun x => (φ x).imI) x‖ ^ 2 +
        ‖L.toMetricBundle.gradient (fun x => partJ (φ x)) x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx := hφ.isSmooth.isDiffAt x
    rw [covForm_zero_apply, norm_sq_eq (QuaternionBundle.re_deriv_eq_zero hx hφ.re_eq_zero),
      gradient_apply, gradient_apply, L.isParallel_partJ.deriv hx]
    exact congrArg (‖·‖ ^ 2 + _) (L.isParallel_imI.deriv hx i).symm
  refine eLpNorm_le_of_integral (hφ.memLp 2) (hφ.memLp_covForm (fun _ _ => .zero) 2) ?_
  simp only [norm_sq_eq (hφ.re_eq_zero _), h4]
  rw [integral_add ((hf.memLp 2 (.of_compactSpace _)).integrable_norm_pow two_ne_zero)
      ((hg.memLp 2 (.of_compactSpace _)).integrable_norm_pow two_ne_zero),
    integral_add ((hf.memLp_gradient (.of_compactSpace _) 2).integrable_norm_pow two_ne_zero)
      ((hg.memLp_gradient (.of_compactSpace _) 2).integrable_norm_pow two_ne_zero), mul_add]
  refine add_le_add h2 ((le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) h1).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Primitives** for the bundle `ℂ + L j`. -/
theorem hasPrimitives_zero [Nonempty M] : L.toQuaternionBundle.HasPrimitives 0 C := fun φ hφ => by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  set m : ℝ := (∫ x, (φ x).imI ∂T.volume) / T.volume.real univ with hm
  have hm' : (trivial T ℝ).IsSmooth fun _ : M => m := isSmooth_trivial.2 contMDiff_const
  have hs := L.isParallel_toSpanSingleton.isSmooth hm'
  have hψ : L.toQuaternionBundle.IsTest fun x => φ x - m • ofPair Complex.I 0 :=
    ⟨hφ.isSmooth.sub hs, .of_compactSpace _, fun x => by simp [hφ.re_eq_zero]⟩
  have hcov : L.toQuaternionBundle.covForm 0 (fun x => φ x - m • ofPair Complex.I 0) =
      L.toQuaternionBundle.covForm 0 φ := by
    funext x
    ext i : 1
    have h : L.toQuaternionBundle.deriv i (fun _ => m • ofPair Complex.I 0) x = 0 := by
      refine (L.isParallel_toSpanSingleton.deriv (hm'.isDiffAt x) i).trans ?_
      rw [deriv_trivial, frameDeriv_fun_const, map_zero]
    rw [covForm_zero_apply, covForm_zero_apply]
    exact (deriv_sub (hφ.isSmooth.isDiffAt x) (hs.isDiffAt x)).trans
      ((congrArg _ h).trans (sub_zero _))
  refine ⟨_, hψ, hcov, (eLpNorm_le_covForm hT hL hC h1 hψ ?_).trans_eq (by rw [hcov])⟩
  have hi : Integrable (fun x => (φ x).imI) T.volume := memLp_one_iff_integrable.1
    ((L.isParallel_imI.isSmooth hφ.isSmooth).memLp 1 (.of_compactSpace _))
  have h2 (x : M) : (φ x - m • ofPair Complex.I 0).imI = (φ x).imI - m := by simp
  simp only [h2]
  rw [integral_sub hi (integrable_const m), integral_const, smul_eq_mul, hm, mul_div_cancel₀ _
    ((measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty)), sub_self]

end LineBundle

end FurtherProofs.InstantonKnot
