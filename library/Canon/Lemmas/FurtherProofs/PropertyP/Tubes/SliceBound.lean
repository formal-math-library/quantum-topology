/-
Estimates for the linearised equation at a regular flat connection on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Multiplier
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TermGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TermGradient

/-!
# The linearised equation at a regular flat connection

On a closed three-manifold let `S` be the gradient of an invariant function of the connections which
vanishes at the flat connection `B`, and let `B` be regular.  Then the derivative of `S` in the
direction of a form is bounded by the linearised equation of critical points, without gauge fixing.

## Main results

* `FurtherProofs.PropertyP.covExtDeriv_gaugeTransform`: gauge transformations.
* `FurtherProofs.PropertyP.SliceTerm.l2Inner_deriv_le_setIntegral`: the support of the term.
* `FurtherProofs.PropertyP.SliceTerm.exists_l2Inner_deriv_le_of_finite`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame IsSmoothPair l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The covariant exterior derivative at a gauge transform.** -/
theorem covExtDeriv_gaugeTransform (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℍ[ℝ]}
    (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu0 : ∀ x, u x ≠ 0) {A a : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (i j : ι) (x : M) :
    covExtDeriv he (gaugeTransform e u A) (fun k y => (u y)⁻¹ * a k y * u y) i j x =
      (u x)⁻¹ * covExtDeriv he A a i j x * u x := by
  have hud := fun y => (hu y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hui : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => (u z)⁻¹) x :=
    ((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) (hu0 x))).comp x
      (hud x).hasMFDerivAt).mdifferentiableAt
  have hm : ∀ {a b : M → ℍ[ℝ]}, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) a x →
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) b x → MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => a y * b y) x :=
    fun ha hb => (ha.hasMFDerivAt.mul' hb.hasMFDerivAt).mdifferentiableAt
  have hAd := fun k => (hA k x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have had := fun k => (ha k x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : gaugeTransform e u (A + a) =
      gaugeTransform e u A + fun k y => (u y)⁻¹ * a k y * u y := by
    funext k y
    simp only [gaugeTransform, Pi.add_apply]
    noncomm_ring
  have h2 := curvature_gaugeTransform he hu hu0 (A := A + a) (fun k => (hA k).add (ha k)) i j x
  have h3 : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (gaugeTransform e u A k) x := fun k =>
    (hm (hm hui (hAd k)) (hud x)).add (hm hui ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k) hu x).mdifferentiableAt (by simp)))
  rw [h1, curvature_add he h3 fun k => hm (hm hui (had k)) (hud x), curvature_add he hAd had,
    curvature_gaugeTransform he hu hu0 hA] at h2
  have h4 : ⁅(u x)⁻¹ * a i x * u x, (u x)⁻¹ * a j x * u x⁆ = (u x)⁻¹ * ⁅a i x, a j x⁆ * u x := by
    simp [Ring.lie_def, mul_assoc, mul_sub, sub_mul, mul_inv_cancel_left₀ (hu0 x)]
  rw [h4, mul_add, mul_add, add_mul, add_mul] at h2
  exact add_left_cancel (add_right_cancel h2)

omit [Fintype ι] in
/-- Conjugation by a gauge transformation carries forms to forms. -/
theorem IsConnection.conj {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) {u : M → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup I q) : IsConnection I q fun i y => (u y)⁻¹ * A i y * u y := by
  have h1 := ((hA.add hA).gaugeTransform ht he hu).sub (hA.gaugeTransform ht he hu)
  have h2 : PropertyP.gaugeTransform e u (A + A) - PropertyP.gaugeTransform e u A =
      fun i y => (u y)⁻¹ * A i y * u y := by
    funext i y
    simp only [PropertyP.gaugeTransform, Pi.add_apply, Pi.sub_apply]
    noncomm_ring
  rwa [h2] at h1

end Gauge

namespace SliceTerm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {B : Form N}
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]} {S : SliceTerm f.isFrame q}

/-- The derivative of the term is bounded in the square mean. -/
theorem l2Inner_deriv_le (ht : IsTwist f.toFun q) (hB : IsConnection (𝓡 3) q B) {v : Form N}
    (hv : IsConnection (𝓡 3) q v) : l2Inner f (S.deriv B v) (S.deriv B v) ≤
      (4 * S.majorant.bound) ^ 2 * l2Inner f v v := by
  have hw : toForm (Fin.cons 0 v) ∈ smoothTwisted (twistForm q) imaginaryForms f.isFrame :=
    mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (contMDiff_pi_space.2 fun i => Fin.cases contMDiff_const (fun i => (hv i).1) i))
      ⟨fun y i => Fin.cases rfl (fun i => (hv i).2.1 y) i, fun g y => by
        ext i : 1
        refine Fin.cases ?_ (fun i => (hv i).2.2 g y) i
        simp [toForm]⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_smoothOperator_le (S := S) hB ⟨_, hw⟩) 2
  have h2 : ‖S.smoothOperator hB ⟨_, hw⟩‖ ^ 2 = l2Inner f (S.deriv B v) (S.deriv B v) := by
    refine (norm_sq_eq_integral (f := (S.smoothOperator hB ⟨_, hw⟩).1)
      (MemLp.coeFn_toLp (memLp_formDeriv (S := S) hB hw))).trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [real_inner_self_eq_norm_sq]
    have h3 : (fun i : Fin 3 => components (toForm (Fin.cons 0 v)) i.succ) = v := rfl
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [formDeriv, selfDualForm, h3]
  have h3 : ‖smoothForm f.isFrame q ⟨_, hw⟩‖ ^ 2 = l2Inner f v v := by
    refine (norm_sq_eq_integral (f := (smoothForm f.isFrame q ⟨_, hw⟩).1)
      (coeFn_smoothForm ⟨_, hw⟩)).trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [real_inner_self_eq_norm_sq]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [toForm]
  rwa [h2, mul_pow, h3] at h1

/-- The derivative of the term is bounded by the form on the support of the term. -/
theorem l2Inner_deriv_le_setIntegral (ht : IsTwist f.toFun q)
    (hA : IsConnection (𝓡 3) q B) {v : Form N} (hv : IsConnection (𝓡 3) q v) {U : Set N}
    (hU : MeasurableSet U)
    (h : ∀ a, IsConnection (𝓡 3) q a → ∀ i, ∀ y ∉ U, S.deriv B a i y = 0) :
    l2Inner f (S.deriv B v) (S.deriv B v) ≤
      ((4 * S.majorant.bound) ^ 2 + 1) * ∫ y in U, ∑ i, ‖v i y‖ ^ 2 ∂frameVolume f.toFun := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have hi : ∀ {F : N → ℝ}, Continuous F → Integrable F (frameVolume f.toFun) := fun hF =>
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  set M : ℝ := (4 * S.majorant.bound) ^ 2 + 1
  have hM : 0 < M := by positivity
  have hk := S.isConnection_deriv hA hv
  have hkk := S.isConnection_deriv hA hk
  have h1 : l2Inner f (S.deriv B (S.deriv B v)) (S.deriv B (S.deriv B v)) ≤
      M * l2Inner f (S.deriv B v) (S.deriv B v) := (l2Inner_deriv_le ht hA hk).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (l2Inner_self_nonneg _))
  have h2 : l2Inner f (S.deriv B v) (S.deriv B v) =
      ∫ y in U, ∑ i, ⟪v i y, S.deriv B (S.deriv B v) i y⟫ ∂frameVolume f.toFun := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => Finset.sum_eq_zero fun i _ => by
      rw [h _ hk i y hy, inner_zero_right]]
    exact S.integral_inner_deriv hA hv hk
  have h3 : 2 * M * ∫ y in U, ∑ i, ⟪v i y, S.deriv B (S.deriv B v) i y⟫ ∂frameVolume f.toFun ≤
      M ^ 2 * (∫ y in U, ∑ i, ‖v i y‖ ^ 2 ∂frameVolume f.toFun) +
        l2Inner f (S.deriv B (S.deriv B v)) (S.deriv B (S.deriv B v)) := by
    have h4 : Continuous fun y => ∑ i, ‖v i y‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => (hv i).1.continuous.norm.pow 2
    have h5 : Continuous fun y => ∑ i, ‖S.deriv B (S.deriv B v) i y‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => (hkk i).1.continuous.norm.pow 2
    have h6 : ∫ y in U, ∑ i, ‖S.deriv B (S.deriv B v) i y‖ ^ 2 ∂frameVolume f.toFun =
        l2Inner f (S.deriv B (S.deriv B v)) (S.deriv B (S.deriv B v)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        Finset.sum_eq_zero fun i _ => by rw [h _ hk i y hy, norm_zero, zero_pow two_ne_zero]]
      simp only [l2Inner, real_inner_self_eq_norm_sq]
    rw [← h6, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi h4).const_mul _).integrableOn (hi h5).integrableOn]
    refine setIntegral_mono_on ((hi (continuous_finsetSum _ fun i _ =>
      (hv i).1.continuous.inner (hkk i).1.continuous)).const_mul _).integrableOn
      (((hi h4).const_mul _).add (hi h5)).integrableOn hU fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h7 := real_inner_le_norm (v i y) (S.deriv B (S.deriv B v) i y)
    have h8 := sq_nonneg (M * ‖v i y‖ - ‖S.deriv B (S.deriv B v) i y‖)
    nlinarith
  rw [← h2] at h3
  have h4 : M * l2Inner f (S.deriv B v) (S.deriv B v) ≤
      M * (M * ∫ y in U, ∑ i, ‖v i y‖ ^ 2 ∂frameVolume f.toFun) := by linarith
  exact le_of_mul_le_mul_left h4 hM

omit [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N] in
private theorem covDeriv_zero_apply (i : Fin 3) (y : N) : covDeriv f.toFun B 0 i y = 0 := by
  have h : frameDeriv f.toFun i (0 : N → ℍ[ℝ]) y = 0 := frameDeriv_fun_const f.toFun i (0 : ℍ[ℝ]) y
  simp [covDeriv, h, Ring.lie_def]

variable (ht : IsTwist f.toFun q) (hS : S.IsHolonomyGradient) (hB : IsConnection (𝓡 3) q B)
  (hreg : S.IsRegular B)
include ht hS hB hreg

/-- The linearised equation is bounded below on the forms without divergence. -/
private theorem exists_add_l2Inner_le : ∃ C, 0 ≤ C ∧ ∀ (φ : N → ℍ[ℝ]) (v : Form N),
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → (∀ y, (φ y).re = 0) → IsTwisted q φ →
    IsConnection (𝓡 3) q v → (∀ y, covDivergence f.isFrame B v y = 0) →
      (∫ y, (‖φ y‖ ^ 2 + ∑ i, ‖v i y‖ ^ 2) ∂frameVolume f.toFun) ≤
        C * ∫ y, ∑ i, ‖covDeriv f.toFun B φ i y + covExtDeriv f.isFrame B v (i + 1) (i + 2) y +
          S.deriv B v i y‖ ^ 2 ∂frameVolume f.toFun := by
  obtain ⟨P, π, hP⟩ := hS.exists_gradient_eq
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_isRegular ht hB
    (fun b hb => gradientDeriv_eq hP hB hb) hreg
  refine ⟨C ^ 2, sq_nonneg C, fun φ v hφ hφ0 hφq hv hd => ?_⟩
  have hu : IsSmoothPair (φ, v) := ⟨hφ, hφ0, hv.closed⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC (ofPair f _ hu) (toPair_injective (by
    rw [pairMean, toPair_liftPairMap, toPair_ofPair]
    exact Prod.ext (hφq.twistedMean_eq ht.ne_zero)
      (funext fun i => (hv i).2.2.twistedMean_eq ht.ne_zero)))) 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner, toPair_hessianEnd,
    toPair_ofPair] at h1
  have h2 : ∀ y, (InstantonFloer.Closed.hessian P π B (φ, v)).1 y =
      -covDivergence f.isFrame B v y + 0 := fun y => rfl
  have h3 : ∀ i y, (InstantonFloer.Closed.hessian P π B (φ, v)).2 i y = covDeriv f.toFun B φ i y +
      covExtDeriv f.isFrame B v (i + 1) (i + 2) y + P.gradientDeriv π B v i y := fun i y => rfl
  simpa only [InstantonFloer.Closed.pairInner, h2, h3, hd, gradientDeriv_eq hP hB hv, neg_zero,
    add_zero, inner_zero_left, zero_add, real_inner_self_eq_norm_sq] using h1

variable (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) (hS0 : S.toFun B = 0)
include hB0 hS0

omit hS hreg in
/-- Every form is, up to the covariant derivative of a function, one without divergence, and the
linearised equation does not see the function. -/
private theorem exists_covDivergence_eq_zero {v : Form N} (hv : IsConnection (𝓡 3) q v) :
    ∃ (φ : N → ℍ[ℝ]) (w : Form N), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ y, (φ y).re = 0) ∧
      IsTwisted q φ ∧ IsConnection (𝓡 3) q w ∧ w + covDeriv f.toFun B φ = v ∧
      (∀ y, covDivergence f.isFrame B w y = 0) ∧ S.deriv B w = S.deriv B v ∧
      ∀ i y, covExtDeriv f.isFrame B w (i + 1) (i + 2) y =
        covExtDeriv f.isFrame B v (i + 1) (i + 2) y := by
  obtain ⟨φ, hφ, hφ0, hφq, hd⟩ := exists_covDivergence_sub_covDeriv_eq_zero ht hB hB0 hv
  have h1 := hB.covDeriv ht f.isFrame hφ hφ0 hφq
  have h2 : IsConnection (𝓡 3) q (v - covDeriv f.toFun B φ) := fun i =>
    ⟨(hv i).1.sub (h1 i).1, fun y => by simp [(hv i).2.1 y, (h1 i).2.1 y],
      (hv i).2.2.sub (h1 i).2.2⟩
  refine ⟨φ, v - covDeriv f.toFun B φ, hφ, hφ0, hφq, h2, sub_add_cancel _ _, hd, ?_, fun i y => ?_⟩
  · have h3 : S.deriv B (covDeriv f.toFun B φ) = 0 := funext₂ fun i y => by
      rw [S.deriv_covDeriv ht hB hφ hφ0 hφq, hS0]
      simp [Ring.lie_def]
    have h4 := S.deriv_add hB h2 h1
    rwa [sub_add_cancel, h3, add_zero, eq_comm] at h4
  · have h3 := Casson.starCovCurl_add_smul (e := f) (A := B) h2.closed h1.closed 1 i y
    rw [one_smul, one_smul, sub_add_cancel] at h3
    refine (h3.trans ?_).symm
    exact (congrArg (_ + ·) ((covExtDeriv_covDeriv f.isFrame (fun i => (hB i).1) hφ _ _ y).trans
      (by rw [hB0, Ring.lie_def, zero_mul, mul_zero, sub_zero]))).trans (add_zero _)

/-- The derivative of the term is bounded by the linearised equation of critical points. -/
private theorem exists_l2Inner_deriv_le : ∃ C, 0 ≤ C ∧ ∀ v : Form N, IsConnection (𝓡 3) q v →
    l2Inner f (S.deriv B v) (S.deriv B v) ≤ C * ∫ y, ∑ i,
      ‖covExtDeriv f.isFrame B v (i + 1) (i + 2) y + S.deriv B v i y‖ ^ 2 ∂frameVolume f.toFun := by
  obtain ⟨C, hC, H⟩ := exists_add_l2Inner_le ht hS hB hreg
  refine ⟨(4 * S.majorant.bound) ^ 2 * C, by positivity, fun v hv => ?_⟩
  obtain ⟨φ, w, -, -, -, hw, -, hd, hwv, hwv'⟩ := exists_covDivergence_eq_zero ht hB hB0 hS0 hv
  have h1 := H 0 w contMDiff_const (fun _ => rfl) (fun g y => by simp) hw hd
  simp only [covDeriv_zero_apply, zero_add, hwv, hwv', Pi.zero_apply, norm_zero,
    zero_pow two_ne_zero] at h1
  rw [← hwv, mul_assoc]
  refine (l2Inner_deriv_le ht hB hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [l2Inner, real_inner_self_eq_norm_sq, hwv] using h1

omit hB hreg hB0 hS0 in
/-- **The derivative of the term is bounded by the linearised equation** at the gauge transforms of
finitely many regular flat connections. -/
theorem exists_l2Inner_deriv_le_of_finite {κ : Type*} [Finite κ] {x : κ → Form N}
    (hx : ∀ k, IsConnection (𝓡 3) q (x k)) (hreg : ∀ k, S.IsRegular (x k))
    (hx0 : ∀ k i j y, curvature f.isFrame (x k) i j y = 0) (hS0 : ∀ k, S.toFun (x k) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ A v : Form N, IsConnection (𝓡 3) q A → IsConnection (𝓡 3) q v →
      (∃ k, ∃ u ∈ gaugeGroup (𝓡 3) q, gaugeTransform f.toFun u A = x k) →
        l2Inner f (S.deriv A v) (S.deriv A v) ≤ C * ∫ y, ∑ i,
          ‖covExtDeriv f.isFrame A v (i + 1) (i + 2) y + S.deriv A v i y‖ ^ 2
            ∂frameVolume f.toFun := by
  cases nonempty_fintype κ
  choose C hC0 hC using fun k => exists_l2Inner_deriv_le ht hS (hx k) (hreg k) (hx0 k) (hS0 k)
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun A v hA hv ⟨k, u, hu, hk⟩ => ?_⟩
  have hu0 := ne_zero_of_mem_gaugeGroup hu
  have hn : ∀ (a : ℍ[ℝ]) y, ‖(u y)⁻¹ * a * u y‖ = ‖a‖ := fun a y => by
    rw [norm_mul, norm_mul, norm_inv, hu.2.1 y, inv_one, one_mul, mul_one]
  have h1 := hC k _ (hv.conj ht f.isFrame hu)
  rw [← hk] at h1
  simp only [l2Inner, real_inner_self_eq_norm_sq, S.deriv_gaugeTransform ht hA hv hu,
    covExtDeriv_gaugeTransform f.isFrame hu.1 hu0 (fun i => (hA i).1) (fun i => (hv i).1),
    ← add_mul, ← mul_add, hn] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ k))
      (integral_nonneg fun y => by positivity))

end SliceTerm

end FurtherProofs.PropertyP
