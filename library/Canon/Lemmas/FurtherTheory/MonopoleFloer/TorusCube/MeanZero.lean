/-
The linearised equation on paths of mean zero on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.NearConstant
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Means
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Operators

/-!
# The linearised equation on paths of mean zero

Along a path of constant data in the boundary of the blow-up the free operator has a spectral gap on
sections of mean zero, and the remaining terms are smaller.  So the linearised equation with gauge
fixing has unique solutions of mean zero.

## Main definitions

* `TorusCube.meanZeroTerm`: the remaining terms on sections of mean zero.

## Main results

* `TorusCube.eq_of_cubeOperator_eq`: uniqueness.
* `TorusCube.existsUnique_cubeOperator_eq`: existence, if the spinors converge at both ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsBoundedTerm SolvesPath)
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
  (direction isLocalFrameOn_torus (torusFrame 0))}

/-- The mean of constants. -/
theorem meanTerm_constantSection (x : SpinorPair) : meanTerm isLocalFrameOn_torus
    (constantSection isLocalFrameOn_torus x) = constantSection isLocalFrameOn_torus x := by
  rw [meanTerm_apply, frameVolume_torusFrame_eq_haar]
  refine congrArg _ ?_
  show ∫ _ : FlatTorus 3, x ∂haar 3 = x
  simp

variable (v w : FrameFields isLocalFrameOn_torus SpinorPair)

/-- The mean of a linear map of the values. -/
theorem meanTerm_valueTerm (A : SpinorPair →L[ℝ] SpinorPair) :
    meanTerm isLocalFrameOn_torus (valueTerm isLocalFrameOn_torus A v) =
      valueTerm isLocalFrameOn_torus A (meanTerm isLocalFrameOn_torus v) := by
  rw [meanTerm_apply, meanTerm_apply, frameVolume_torusFrame_eq_haar]
  refine FrameFields.ext' (funext fun _ => ?_)
  exact A.integral_comp_comm (integrable_of_continuous_torus v.contMDiff.continuous)

/-- The free operator vanishes on constants. -/
theorem freeOperator_constantSection (x : SpinorPair) :
    freeOperator hn (constantSection isLocalFrameOn_torus x) = 0 := by
  refine FrameFields.ext' (funext fun y => ?_)
  have h (q : ℍ[ℝ]) : flatDirac (fun _ => q) y = 0 := by
    simp [flatDirac, frameDeriv_fun_const]
  rw [freeOperator_torus]
  show WithLp.toLp 2 (flatDirac (fun _ => x.fst) y, -flatDirac (fun _ => x.snd) y) = 0
  rw [h, h, neg_zero]
  rfl

/-- The mean is symmetric. -/
theorem isSymmetric_meanTerm : (meanTerm isLocalFrameOn_torus).IsSymmetric := fun v w => by
  rw [meanTerm, LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v]
  ring

/-- **The spectral gap** of the free operator on sections of mean zero. -/
theorem two_pi_mul_norm_le (h : meanTerm isLocalFrameOn_torus v = 0) :
    2 * Real.pi * ‖v‖ ≤ ‖freeOperator hn v‖ := by
  have h1 (w : FrameFields isLocalFrameOn_torus SpinorPair) : ‖w‖ ^ 2 =
      ∫ y, ‖(w y).fst‖ ^ 2 ∂haar 3 + ∫ y, ‖(w y).snd‖ ^ 2 ∂haar 3 := by
    have hw := w.contMDiff.continuous
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, frameVolume_torusFrame_eq_haar,
      ← integral_add (integrable_of_continuous_torus (by fun_prop))
        (integrable_of_continuous_torus (by fun_prop))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (real_inner_self_eq_norm_sq _).trans (WithLp.prod_norm_sq_eq_of_L2 _)
  have h2 : ∫ y, v y ∂haar 3 = 0 := by
    rw [meanTerm_apply, frameVolume_torusFrame_eq_haar] at h
    exact DFunLike.congr_fun h (0 : FlatTorus 3)
  have hi := integrable_of_continuous_torus v.contMDiff.continuous
  have h3 := integral_norm_flatDirac_ge ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp v.contMDiff)
    (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).integral_comp_comm hi).trans (by rw [h2, map_zero]))
  have h4 := integral_norm_flatDirac_ge ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp v.contMDiff)
    (((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).integral_comp_comm hi).trans (by rw [h2, map_zero]))
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [mul_pow, h1, h1]
  simp only [freeOperator_torus, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
  have e : (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 := by ring
  rw [e, mul_add]
  exact add_le_add h3 h4

/-- The mean of a section in the image of the free operator. -/
theorem meanTerm_freeOperator : meanTerm isLocalFrameOn_torus (freeOperator hn v) = 0 := by
  have hT := solvableOperator_of_frame (contMDiff_torusFrame (d := 3) 0)
    (torusFrame_ne_zero (d := 3) 0) (hn := hn)
  refine ext_inner_right ℝ fun w => ?_
  rw [isSymmetric_meanTerm, hT.isSymmetric, meanTerm_apply, freeOperator_constantSection,
    inner_zero_right, inner_zero_left]

/-- The mean of the mean. -/
theorem meanTerm_meanTerm : meanTerm isLocalFrameOn_torus (meanTerm isLocalFrameOn_torus v) =
    meanTerm isLocalFrameOn_torus v := by
  rw [meanTerm_apply v, meanTerm_constantSection]

/-- A section is the orthogonal sum of its mean and a section of mean zero. -/
theorem norm_sq_eq_add : ‖v‖ ^ 2 = ‖v - meanTerm isLocalFrameOn_torus v‖ ^ 2 +
    ‖meanTerm isLocalFrameOn_torus v‖ ^ 2 := by
  have h : ⟪v - meanTerm isLocalFrameOn_torus v, meanTerm isLocalFrameOn_torus v⟫ = 0 := by
    rw [← isSymmetric_meanTerm, map_sub, meanTerm_meanTerm, sub_self, inner_zero_left]
  have h1 := norm_add_sq_real (v - meanTerm isLocalFrameOn_torus v)
    (meanTerm isLocalFrameOn_torus v)
  rwa [h, mul_zero, add_zero, sub_add_cancel] at h1

/-- The gap after the constants are moved. -/
theorem two_pi_mul_norm_le_sub : 2 * Real.pi * ‖v‖ ≤
    ‖freeOperator hn v - ((2 * Real.pi) • meanTerm isLocalFrameOn_torus) v‖ := by
  set M := meanTerm isLocalFrameOn_torus
  have h1 := two_pi_mul_norm_le (hn := hn) (v - M v) (by rw [map_sub, meanTerm_meanTerm, sub_self])
  have h2 : freeOperator hn (v - M v) = freeOperator hn v := by
    rw [map_sub, meanTerm_apply, freeOperator_constantSection, sub_zero]
  have h3 : ⟪freeOperator hn v, (2 * Real.pi) • M v⟫ = 0 := by
    rw [real_inner_smul_right, ← isSymmetric_meanTerm, meanTerm_freeOperator v, inner_zero_left,
      mul_zero]
  rw [h2] at h1
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [LinearMap.smul_apply, norm_sub_sq_real, h3, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
    mul_pow, norm_sq_eq_add]
  nlinarith [pow_le_pow_left₀ (by positivity) h1 2]

/-- The first linear map is small. -/
theorem norm_valueCoeff_apply_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (x : SpinorPair) :
    ‖valueCoeff p x‖ ≤ 3 * ‖x‖ := by
  obtain ⟨⟨ξ, b, Φ⟩, rfl⟩ := extendedValue.surjective x
  have h1 (ξ : ℝ) (Φ : ℍ[ℝ]) : ‖extendedValue (ξ, b, Φ)‖ ^ 2 =
      ‖(1 / 2 : ℝ) • imQ b‖ ^ 2 + ξ ^ 2 + ‖Φ‖ ^ 2 := by
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans (congrArg (· + ‖Φ‖ ^ 2) ?_)
    show ‖(1 / 2 : ℝ) • imQ b - (ξ : ℍ[ℝ])‖ ^ 2 = _
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp [imQ_re]
    ring
  have h2 : ‖unitI‖ = 1 := norm_imQ_single 0
  have h4 : ‖Φ * unitI - ⟪p, unitI * p * unitI⟫ • Φ - ξ • (p * unitI)‖ ≤ 2 * ‖Φ‖ + |ξ| := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_mul, h2, mul_one, norm_smul, two_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_inner_unitI_le hp)
    · rw [norm_smul, norm_mul, h2, hp, mul_one, mul_one, Real.norm_eq_abs]
  rw [valueCoeff_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, h1, h1]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_abs ξ, sq_nonneg (‖Φ‖ - 2 * |ξ|), sq_nonneg ‖(1 / 2 : ℝ) • imQ b‖]

/-- So is its operator on sections. -/
theorem norm_valueTerm_valueCoeff_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    ‖valueTerm isLocalFrameOn_torus (valueCoeff p) v‖ ≤ 3 * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hv := v.contMDiff.continuous
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, FrameFields.inner_def,
    FrameFields.inner_def, frameVolume_torusFrame_eq_haar, ← integral_const_mul]
  have hA : Continuous fun y => valueCoeff p (v y) := (valueCoeff p).continuous.comp hv
  refine integral_mono (integrable_of_continuous_torus (hA.inner hA))
    (integrable_of_continuous_torus (by fun_prop)) fun y => ?_
  show ⟪valueCoeff p (v y), valueCoeff p (v y)⟫ ≤ 3 ^ 2 * ⟪v y, v y⟫
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_valueCoeff_apply_le hp _) 2

/-- The operators on sections of mean zero, which multiply constants by `2 π`. -/
def meanZeroTerm (p : ℍ[ℝ]) : End ℝ (FrameFields isLocalFrameOn_torus SpinorPair) :=
  valueTerm isLocalFrameOn_torus (valueCoeff p) + valueTerm isLocalFrameOn_torus
    ((2 * Real.pi) • .id ℝ SpinorPair - valueCoeff p) * meanTerm isLocalFrameOn_torus

/-- The operator acts on the part of mean zero. -/
theorem meanZeroTerm_apply (p : ℍ[ℝ]) : meanZeroTerm p v =
    valueTerm isLocalFrameOn_torus (valueCoeff p) (v - meanTerm isLocalFrameOn_torus v) +
      (2 * Real.pi) • meanTerm isLocalFrameOn_torus v := by
  have h : valueTerm isLocalFrameOn_torus (.id ℝ SpinorPair) = 1 :=
    LinearMap.ext fun v => FrameFields.ext' rfl
  rw [meanZeroTerm, LinearMap.add_apply, Module.End.mul_apply, map_sub, map_smul, h, map_sub,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  abel

/-- The operators are close to a multiple of the mean. -/
theorem norm_meanZeroTerm_sub_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    ‖meanZeroTerm p v - ((2 * Real.pi) • meanTerm isLocalFrameOn_torus) v‖ ≤ 3 * ‖v‖ := by
  rw [meanZeroTerm_apply, LinearMap.smul_apply, add_sub_cancel_right]
  refine (norm_valueTerm_valueCoeff_le _ hp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_add v]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The means of a slow path in the sections. -/
theorem meanTerm_slowSections (u : slowPaths (FlatTorus 3) 0) (t : ℝ) :
    meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 u t) =
      constantSection isLocalFrameOn_torus (extendedValue (means u t)) := by
  have f1 : IsSmoothFunctionFamily fun t => (u.1 t).1 := u.2.1
  have f2 : IsSmoothFunctionFamily fun t => (u.1 t).2.1 := u.2.2.1.1
  have f3 : IsSmoothFunctionFamily fun t => (u.1 t).2.2 := u.2.2.1.2
  exact meanTerm_eq ⟨f1.contMDiff t, f2.contMDiff t, f3.contMDiff t⟩ rfl

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {f u : slowPaths (FlatTorus 3) 0}

/-- Paths of mean zero have sections of mean zero. -/
theorem means_eq_zero_iff : means u = 0 ↔
    ∀ t, meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 u t) = 0 := by
  refine ⟨fun h t => ?_, fun h => funext fun t => ?_⟩
  · rw [meanTerm_slowSections, h, Pi.zero_apply, map_zero, map_zero]
  · have h1 := h t
    rw [meanTerm_slowSections] at h1
    have h2 := DFunLike.congr_fun h1 (0 : FlatTorus 3)
    exact (map_eq_zero_iff _ extendedValue.injective).1 h2

/-- **The equation on paths of mean zero** in the sections. -/
theorem cubeOperator_eq_iff {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1) (hu : means u = 0) :
    cubeOperator ν β m p u = f ↔ SolvesPath (freeOperator hn) (fun t => meanZeroTerm (p t))
      (slowSections isLocalFrameOn_torus 0 f) (slowSections isLocalFrameOn_torus 0 u) := by
  refine (pathOperator_eq_iff (contMDiff_torusFrame (d := 3) 0) (torusFrame_ne_zero (d := 3) 0)
    (hn := hn) (K := fun t => valueTerm isLocalFrameOn_torus (valueCoeff (p t)) +
      valueTerm isLocalFrameOn_torus (meanCoeff ν β (m t) (p t)) * meanTerm isLocalFrameOn_torus)
    (fun t v => haveOperators_cube (m := fun _ => m t) (p := fun _ => p t) (fun _ => hp t) ⊤ v)
    u f).trans (forall_congr' fun t => ?_)
  have h := means_eq_zero_iff.1 hu t
  simp only [meanZeroTerm, LinearMap.add_apply, Module.End.mul_apply, h, map_zero]

/-- The mean is a bounded term. -/
theorem isBoundedTerm_meanTerm (hT : SolvableOperator (freeOperator hn)) :
    IsBoundedTerm hT (meanTerm isLocalFrameOn_torus) := by
  obtain ⟨_, h, -⟩ := meanTerm_mem_adjointableTerms (hT := hT)
  exact ⟨(h 0).1, 0, fun n _ => (h n).1⟩

/-- **Solutions of mean zero are unique**, for all paths of constant data. -/
theorem eq_of_cubeOperator_eq {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1) (hpc : Continuous p)
    {u' : slowPaths (FlatTorus 3) 0} (hu : means u = 0) (hu' : means u' = 0)
    (h : cubeOperator ν β m p u = f) (h' : cubeOperator ν β m p u' = f) : u = u' := by
  have h0 := contMDiff_torusFrame (d := 3) 0
  have h1 := torusFrame_ne_zero (d := 3) 0
  have hn := contMDiff_direction isLocalFrameOn_torus (torusFrame 0) h0 h1
  have hT := solvableOperator_of_frame h0 h1 (hn := hn)
  have hg : Continuous fun q => (valueCoeff q, (2 * Real.pi) • .id ℝ SpinorPair - valueCoeff q) :=
    contDiff_valueCoeff.continuous.prodMk (continuous_const.sub contDiff_valueCoeff.continuous)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := exists_extension_linear (hT := hT) (ℓ := (valueTerm isLocalFrameOn_torus).coprod
    (LinearMap.mulRight ℝ (meanTerm isLocalFrameOn_torus) ∘ₗ valueTerm isLocalFrameOn_torus))
    (fun w => by
      obtain ⟨_, h, -⟩ := add_mem (valueTerm_mem_adjointableTerms (hT := hT) h0 h1 w.1)
        (mul_mem (valueTerm_mem_adjointableTerms h0 h1 w.2) meanTerm_mem_adjointableTerms)
      exact ⟨(h 0).1, 0, fun n _ => (h n).1⟩)
    (.ofNormedAddCommGroup _ (hg.comp hpc) C fun t => hC _ (by simp [hp]))
  exact eq_of_solvesPath (hT := hT) h0 h1 ((isBoundedTerm_meanTerm hT).smul (2 * Real.pi))
    (isSymmetric_meanTerm.smul rfl) (μ := 2 * Real.pi) (c := 3) (by norm_num)
    (by linarith [Real.pi_gt_d2]) two_pi_mul_norm_le_sub (B := B)
    (K := fun t => meanZeroTerm (p t)) (fun t v => hB t v)
    (fun t v => norm_meanZeroTerm_sub_le v (hp t)) ((cubeOperator_eq_iff hp hu).1 h)
    ((cubeOperator_eq_iff hp hu').1 h')

/-- Only zero has mean zero and solves the equation. -/
theorem eq_zero_of_cubeOperator_eq_zero {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1) (hpc : Continuous p)
    (hu : means u = 0) (h : cubeOperator ν β m p u = 0) : u = 0 := by
  have hn := contMDiff_direction isLocalFrameOn_torus (torusFrame 0)
    (contMDiff_torusFrame (d := 3) 0) (torusFrame_ne_zero (d := 3) 0)
  have h0 : means (0 : slowPaths (FlatTorus 3) 0) = 0 := means_eq_zero_iff.2 fun t => by simp
  refine eq_of_cubeOperator_eq (f := 0) hp hpc hu h0 h ((cubeOperator_eq_iff (hn := hn) hp h0).2
    fun t => ?_)
  simpa [Completion.coe_zero] using
    hasDerivAt_const t (0 : Completion (FrameFields isLocalFrameOn_torus SpinorPair))

/-- The operators converge with the spinors. -/
theorem meanZeroTerm_mem_convergingTerms {hT : SolvableOperator (freeOperator hn)}
    {p : EReal → ℍ[ℝ]} (hp : IsConverging p) :
    (fun a => meanZeroTerm (p a)) ∈ convergingTerms hT := by
  have h := valueTerm_add_mem_convergingTerms (hT := hT) (contMDiff_torusFrame (d := 3) 0)
    (torusFrame_ne_zero (d := 3) 0) (isConverging_comp hp contDiff_valueCoeff)
    (isConverging_comp hp (g := fun q => (2 * Real.pi) • .id ℝ SpinorPair - valueCoeff q)
      (contDiff_const.sub contDiff_valueCoeff))
  exact h

/-- **The equation has one solution of mean zero** for each right side of mean zero, along paths of
constant data whose spinors converge at both ends. -/
theorem existsUnique_cubeOperator_eq {p : EReal → ℍ[ℝ]} (hp : IsConverging p)
    (hp1 : ∀ t : ℝ, ‖p t‖ = 1) (hf : means f = 0) : ∃! u : slowPaths (FlatTorus 3) 0,
      means u = 0 ∧ cubeOperator ν β m (fun t => p t) u = f := by
  have h0 := contMDiff_torusFrame (d := 3) 0
  have h1 := torusFrame_ne_zero (d := 3) 0
  have hn := contMDiff_direction isLocalFrameOn_torus (torusFrame 0) h0 h1
  have hT := solvableOperator_of_frame h0 h1 (hn := hn)
  have hMb := isBoundedTerm_meanTerm hT
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨v, hv, hv'⟩ := existsUnique_solvesPath h0 h1 (hMb.smul (2 * Real.pi))
    (isSymmetric_meanTerm.smul rfl) (μ := 2 * Real.pi) (c := 3) (by norm_num)
    (by linarith [Real.pi_gt_d2]) two_pi_mul_norm_le_sub
    (meanZeroTerm_mem_convergingTerms hp) (fun t v => norm_meanZeroTerm_sub_le v (hp1 t)) f
  set w : slowPaths (FlatTorus 3) 0 := ⟨constantPath (means v), constantPath_mem (isSlow_means v.2)⟩
  have hw (t : ℝ) : slowSections isLocalFrameOn_torus 0 w t =
      meanTerm isLocalFrameOn_torus (slowSections isLocalFrameOn_torus 0 v t) := by
    rw [meanTerm_slowSections]
    rfl
  have h2 : v - w = v := hv' _ fun t => by
    have h3 := (hv t).sub (hMb.extension.hasFDerivAt.comp_hasDerivAt t (hv t))
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · rw [IsBoundedTerm.extension_coe, ← Completion.coe_sub]
      refine congrArg _ ?_
      have hf' := means_eq_zero_iff.1 hf t
      have hxw : slowSections isLocalFrameOn_torus 0 (v - w) t = slowSections _ 0 v t -
          meanTerm _ (slowSections _ 0 v t) := by rw [map_sub, Pi.sub_apply, hw]
      have hx : freeOperator hn (meanTerm isLocalFrameOn_torus
          (slowSections isLocalFrameOn_torus 0 v t)) = 0 := by
        rw [meanTerm_apply, freeOperator_constantSection]
      simp only [hxw, map_sub, map_add, map_smul, meanZeroTerm_apply, hf', hx,
        meanTerm_freeOperator, meanTerm_valueTerm, meanTerm_meanTerm, sub_self, map_zero]
      abel
    · show ((slowSections isLocalFrameOn_torus 0 (v - w) s : FrameFields _ _) : Completion _) =
        _ - hMb.extension _
      rw [map_sub, Pi.sub_apply, hw, Completion.coe_sub, IsBoundedTerm.extension_coe]
  have hv0 : means v = 0 := means_eq_zero_iff.2 fun t => by
    rw [← hw, sub_eq_self.1 h2, map_zero, Pi.zero_apply]
  exact ⟨v, ⟨hv0, (cubeOperator_eq_iff hp1 hv0).2 hv⟩, fun u hu =>
    hv' u ((cubeOperator_eq_iff hp1 hu.1).1 hu.2)⟩

end FurtherTheory.TorusCube
