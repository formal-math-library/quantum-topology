/-
The Hessian on the diagonal differs from that of the trivial connection by a bounded operator.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianEnd
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.DiagonalPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.InstantonFloer.Closed.TorusAbelianFlow

/-!
# The Hessian on the diagonal

At a diagonal connection the derivative of the gradient has square mean norm at most three, by
Jensen's inequality along the axes and invariance of the volume under translations, and the
bracket terms at most one.  The extended Hessian of the trivial connection is bounded below by six
on the fields orthogonal to the constants, its spectral gap being `2π`.

## Main results

* `GaugeAnalysis.TorusTrajectory.norm_hessianEnd_diag_sub_le`: the bound `4`.
* `GaugeAnalysis.TorusTrajectory.le_norm_extendedHessianEnd_zero`: the gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set UniformSpace
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj haar)
open InstantonFloer.Closed
open SingularInstanton (imUnit re_imUnit norm_imUnit)
open FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The constant fields. -/
def constField : imaginaryValues →ₗ[ℝ] PairFields torusModel where
  toFun p := FrameFields.mk torusModel.isFrame (fun _ => p) contMDiff_const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pair of a constant field. -/
theorem toPair_constField (p : imaginaryValues) :
    toPair (constField p) = (fun _ => p.1 0, fun a _ => p.1 a.succ) := rfl

/-- The field is orthogonal to the constant fields. -/
def IsMeanZero (w : PairFields torusModel) : Prop := ∀ p, ⟪constField p, w⟫ = 0

/-- **The gap at the trivial connection.** -/
theorem le_norm_extendedHessianEnd_zero {w : PairFields torusModel} (hw : IsMeanZero w) :
    6 * ‖w‖ ≤ ‖extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w‖ := by
  have hL := solvableOperator_extendedHessianEnd (e := torusModel) (isConnection_diagForm 0)
  have hsym := isSymmetric_extendedHessianEnd (e := torusModel) (isConnection_diagForm 0)
  obtain ⟨ι, b, ev, lam, hb, heig, -⟩ := Cylinder.exists_eigenBasis hL.toRegularOperator
  set L := extendedHessianEnd (e := torusModel) (isConnection_diagForm 0)
  have h0 : diagForm 0 = abelianForm 0 :=
    funext fun a => funext fun _ => by simp [diagForm, abelianForm]
  have hk : ∀ k, ⟪w, ev k⟫ = 0 ∨ 6 ≤ |lam k| := fun k => by
    refine or_iff_not_imp_right.2 fun hlt => ?_
    have he : extendedHessian torusModel (abelianForm 0) (toPair (ev k)) =
        lam k • toPair (ev k) := by
      rw [← h0, ← toPair_extendedHessianEnd (isConnection_diagForm 0)]
      exact (congrArg toPair (heig k)).trans (map_smul _ _ _)
    have hc := eq_const_of_extendedHessian_abelianForm_eq_smul le_rfl
      (show |lam k| < 2 * Real.pi - 2 * 0 by linarith [Real.pi_gt_three, not_le.1 hlt])
      (isSmoothPair_toPair _) he
    have hev : ev k = constField (ev k 0) := toPair_injective <| Prod.ext
      (funext fun q => (hc q).1) (funext fun a => funext fun q => (hc q).2 a)
    rw [real_inner_comm, hev]
    exact hw _
  have hs : ∀ v : PairFields torusModel,
      HasSum (fun k => ⟪v, ev k⟫ ^ 2) (‖v‖ ^ 2) := fun v => by
    have h := b.hasSum_inner_mul_inner (v : Completion _) (v : Completion _)
    simp only [← hb, Completion.inner_coe, real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun k => by rw [sq, real_inner_comm (ev k) v]
  have hle : (6 * ‖w‖) ^ 2 ≤ ‖L w‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k => ?_) ((hs w).mul_left _) (hs (L w))
    rw [hsym w, heig, real_inner_smul_right, mul_pow]
    rcases hk k with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by norm_num) h 2).trans_eq (sq_abs _)) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hle

/-- The square of an integral over the unit interval is at most the integral of the square. -/
theorem sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  set c := ∫ t in (0 : ℝ)..1, f t
  have h : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have he : ∀ t, (f t - c) ^ 2 = f t ^ 2 - 2 * c * f t + c ^ 2 := fun t => by ring
  simp only [he] at h
  have h2 : Continuous fun t => f t ^ 2 := hf.pow 2
  have h3 : Continuous fun t => 2 * c * f t := continuous_const.mul hf
  rw [intervalIntegral.integral_add ((h2.intervalIntegrable _ _).sub (h3.intervalIntegrable _ _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h
  nlinarith [h]

/-- The mean along an axis of the square norm has the same integral. -/
theorem integral_sq_axis_mean_le (a : Fin 3) {f : FlatTorus 3 → ℍ[ℝ]} (hf : Continuous f) :
    ∫ x, (∫ t in (0 : ℝ)..1, ‖f (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖) ^ 2 ∂haar 3 ≤
      ∫ x, ‖f x‖ ^ 2 ∂haar 3 := by
  suffices H : ∀ γ : ℝ → FlatTorus 3, Continuous γ →
      ∫ x, (∫ t in (0 : ℝ)..1, ‖f (x + γ t)‖) ^ 2 ∂haar 3 ≤ ∫ x, ‖f x‖ ^ 2 ∂haar 3 from
    H (fun t => proj (t • EuclideanSpace.single a (1 : ℝ)))
      (Manifold.FlatTorus.continuous_proj.comp (continuous_id.smul continuous_const))
  intro γ hγ
  have hin : ∀ g : FlatTorus 3 → ℝ, Continuous g →
      Continuous fun x => ∫ t in (0 : ℝ)..1, g (x + γ t) := fun g hg =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => g (x + γ t)) (hg.comp (continuous_fst.add (hγ.comp continuous_snd))) 0 1
  have hg : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
  have hswap : ∫ x, (∫ t in (0 : ℝ)..1, ‖f (x + γ t)‖ ^ 2) ∂haar 3 =
      ∫ t in (0 : ℝ)..1, ∫ x, ‖f (x + γ t)‖ ^ 2 ∂haar 3 := by
    obtain ⟨C, hC⟩ := Manifold.FlatTorus.exists_norm_le_of_continuous hg
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc (0 : ℝ) 1)) := ⟨by simp⟩
    have hc : Continuous fun p : ℝ × FlatTorus 3 => ‖f (p.2 + γ p.1)‖ ^ 2 :=
      hg.comp (continuous_snd.add (hγ.comp continuous_fst))
    refine (intervalIntegral_integral_swap ?_).symm
    exact Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have hle : ∫ x, (∫ t in (0 : ℝ)..1, ‖f (x + γ t)‖) ^ 2 ∂haar 3 ≤
      ∫ x, (∫ t in (0 : ℝ)..1, ‖f (x + γ t)‖ ^ 2) ∂haar 3 := by
    refine integral_mono ?_ ?_ fun x => sq_integral_le
      (hf.norm.comp (continuous_const.add hγ))
    · exact ((hin _ hf.norm).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (hin _ hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hle.trans_eq ?_
  rw [hswap]
  have ht : ∀ t, ∫ x, ‖f (x + γ t)‖ ^ 2 ∂haar 3 = ∫ x, ‖f x‖ ^ 2 ∂haar 3 := fun t => by
    simp only [add_comm _ (γ t)]
    exact Manifold.FlatTorus.integral_add_left_haar (fun x => ‖f x‖ ^ 2) (γ t)
  simp only [ht, intervalIntegral.integral_const, sub_zero, one_smul]

/-- A field bounded in square mean by pointwise bounds of its pair. -/
theorem norm_le_of_pairInner_le {v w : PairFields torusModel} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, pairInner (toPair v) (toPair v) x ≤ C ^ 2 * pairInner (toPair w) (toPair w) x) :
    ‖v‖ ≤ C * ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hint : ∀ z : PairFields torusModel, Integrable (pairInner (toPair z) (toPair z))
      (Manifold.frameVolume torusModel.toFun) := fun z => by
    have := Manifold.isLocallyFiniteMeasure_frameVolume torusModel.isFrame
    obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair z
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (h1.continuous.inner h1.continuous).add
      (continuous_finsetSum _ fun a _ => (h2 a).1.continuous.inner (h2 a).1.continuous)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner, ← integral_const_mul]
  exact integral_mono (hint v) ((hint w).const_mul _) h

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- The derivative of the gradient along an axis perturbation. -/
theorem gradientDeriv_eq (h : IsAxisPerturbation P π) {A b : Form (FlatTorus 3)}
    (hA : IsConnection A) (hb : IsConnection b) (a : Fin 3) (x : FlatTorus 3) :
    P.gradientDeriv π A b a x =
      deriv (fun ε : ℝ => traceField (axisHolonomy (A + ε • b) a x)) 0 := by
  simp only [PerturbationFamily.gradientDeriv, gradient_eq h (hA.add (hb.smul _))]

/-- **The derivative of the gradient at a diagonal connection is at most three.** -/
theorem norm_gradientDerivEnd_diag_le (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (u : PairFields torusModel) :
    ‖gradientDerivEnd P π (isConnection_diagForm s) u‖ ≤ 3 * ‖u‖ := by
  set b := (toPair u).2
  have hb : IsConnection b := (isSmoothPair_toPair u).2.2
  set D := P.gradientDeriv π (diagForm s) b
  have hD : IsConnection D := isConnection_gradientDeriv P π (isConnection_diagForm s) hb
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hμ : Manifold.frameVolume torusModel.toFun = haar 3 :=
    Manifold.FlatTorus.frameVolume_torusFrame_eq_haar
  have hint : ∀ {k : FlatTorus 3 → ℝ}, Continuous k → Integrable k (haar 3) := fun hk =>
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := (isSmoothPair_toPair u).1.continuous
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_integral_pairInner, inner_eq_integral_pairInner, hμ,
    show toPair (gradientDerivEnd P π (isConnection_diagForm s) u) = (0, D) from
      toPair_liftPairMap ..]
  simp only [pairInner, Pi.zero_apply, inner_zero_left, zero_add, real_inner_self_eq_norm_sq]
  have hD2 : ∀ a, Integrable (fun x => ‖D a x‖ ^ 2) (haar 3) := fun a =>
    hint ((hD a).1.continuous.norm.pow 2)
  have hb2 : ∀ a, Integrable (fun x => ‖b a x‖ ^ 2) (haar 3) := fun a =>
    hint ((hb a).1.continuous.norm.pow 2)
  have hu2 : Integrable (fun x => ‖(toPair u).1 x‖ ^ 2) (haar 3) := hint (hu.norm.pow 2)
  rw [integral_finsetSum _ fun a _ => hD2 a,
    integral_add hu2 (integrable_finsetSum _ fun a _ => hb2 a),
    integral_finsetSum _ fun a _ => hb2 a]
  have hpt : ∀ a, ∫ x, ‖D a x‖ ^ 2 ∂haar 3 ≤ 3 ^ 2 * ∫ x, ‖b a x‖ ^ 2 ∂haar 3 := fun a => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_
      (ae_of_all _ fun x => ?_)).trans
      ((integral_const_mul (3 ^ 2 : ℝ) _).trans_le (mul_le_mul_of_nonneg_left
        (integral_sq_axis_mean_le a (hb a).1.continuous) (by norm_num)))
    · refine hint (continuous_const.mul (Continuous.pow ?_ 2))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => ‖b a (x + proj (t • EuclideanSpace.single a (1 : ℝ)))‖)
        (((hb a).1.continuous.comp (continuous_fst.add
          (Manifold.FlatTorus.continuous_proj.comp (continuous_snd.smul continuous_const)))).norm)
        0 1
    · rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [show D a x = _ from gradientDeriv_eq h (isConnection_diagForm s) hb a x]
      exact norm_deriv_traceField_axisHolonomy_le (isConnection_diagForm s) hb a (re_imUnit a)
        (norm_imUnit a) hs (fun _ => rfl) x
  calc ∑ a, ∫ x, ‖D a x‖ ^ 2 ∂haar 3 ≤ ∑ a, 3 ^ 2 * ∫ x, ‖b a x‖ ^ 2 ∂haar 3 :=
        Finset.sum_le_sum fun a _ => hpt a
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)) (by norm_num)

/-- A bracket with a multiple of a unit. -/
theorem norm_lie_smul_imUnit_le {s : ℝ} (hs : 0 ≤ s) (a : Fin 3) (q : ℍ[ℝ]) :
    ‖⁅s • imUnit a, q⁆‖ ≤ 2 * s * ‖q‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_smul, norm_imUnit, Real.norm_eq_abs, abs_of_nonneg hs]
  ring

/-- **The bracket terms are at most one.** -/
theorem norm_extendedHessianEnd_diag_sub_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 8))
    (u : PairFields torusModel) :
    ‖extendedHessianEnd (e := torusModel) (isConnection_diagForm s) u -
      extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) u‖ ≤ 1 * ‖u‖ := by
  refine norm_le_of_pairInner_le zero_le_one fun x => ?_
  set γ := (toPair u).1
  set b := (toPair u).2
  have e : toPair (extendedHessianEnd (e := torusModel) (isConnection_diagForm s) u -
      extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) u) =
      (fun x => -∑ a, ⁅s • imUnit a, b a x⁆, fun a x => ⁅s • imUnit a, γ x⁆ +
        (⁅s • imUnit (a + 1), b (a + 2) x⁆ - ⁅s • imUnit (a + 2), b (a + 1) x⁆)) := by
    rw [map_sub, toPair_extendedHessianEnd, toPair_extendedHessianEnd]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp [extendedHessian, covAdjoint, diagForm, Finset.sum_add_distrib, Ring.lie_def, b]
    · simp [extendedHessian, covDeriv, starCovCurl, diagForm, Ring.lie_def, b, γ]
      abel
  have hb := fun a q => norm_lie_smul_imUnit_le hs.1 a q
  simp only [pairInner, e, real_inner_self_eq_norm_sq, Fin.sum_univ_three, one_pow, one_mul]
  have h0 : ‖-(⁅s • imUnit 0, b 0 x⁆ + ⁅s • imUnit 1, b 1 x⁆ + ⁅s • imUnit 2, b 2 x⁆)‖ ^ 2 ≤
      (2 * s) ^ 2 * (3 * (‖b 0 x‖ ^ 2 + ‖b 1 x‖ ^ 2 + ‖b 2 x‖ ^ 2)) := by
    rw [norm_neg]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add₃_le).trans (add_le_add
      (add_le_add (hb _ _) (hb _ _)) (hb _ _))) 2).trans ?_
    nlinarith [sq_nonneg (‖b 0 x‖ - ‖b 1 x‖), sq_nonneg (‖b 1 x‖ - ‖b 2 x‖),
      sq_nonneg (‖b 0 x‖ - ‖b 2 x‖), sq_nonneg s]
  have h1 : ∀ a : Fin 3, ‖⁅s • imUnit a, γ x⁆ +
      (⁅s • imUnit (a + 1), b (a + 2) x⁆ - ⁅s • imUnit (a + 2), b (a + 1) x⁆)‖ ^ 2 ≤
      (2 * s) ^ 2 * (3 * (‖γ x‖ ^ 2 + ‖b (a + 2) x‖ ^ 2 + ‖b (a + 1) x‖ ^ 2)) := fun a => by
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hb _ _)
      ((norm_sub_le _ _).trans (add_le_add (hb _ _) (hb _ _))))) 2).trans ?_
    nlinarith [sq_nonneg (‖γ x‖ - ‖b (a + 2) x‖), sq_nonneg (‖b (a + 2) x‖ - ‖b (a + 1) x‖),
      sq_nonneg (‖γ x‖ - ‖b (a + 1) x‖), sq_nonneg s]
  have h10 := h1 0
  have h11 := h1 1
  have h12 := h1 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h10 h11 h12 ⊢
  have h4 : (2 * s) ^ 2 ≤ (1 / 4) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) 2
  have := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ ‖γ x‖ ^ 2 + ‖b 0 x‖ ^ 2 + ‖b 1 x‖ ^ 2 + ‖b 2 x‖ ^ 2 by positivity)
  nlinarith [sq_nonneg ‖γ x‖, sq_nonneg ‖b 0 x‖, sq_nonneg ‖b 1 x‖, sq_nonneg ‖b 2 x‖]

/-- **The Hessian on the diagonal is near that of the trivial connection.** -/
theorem norm_hessianEnd_diag_sub_le (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) (u : PairFields torusModel) :
    ‖hessianEnd P π (isConnection_diagForm s) u -
      extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) u‖ ≤ 4 * ‖u‖ := by
  rw [hessianEnd, LinearMap.add_apply, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_extendedHessianEnd_diag_sub_le ⟨by linarith [hs.1], hs.2⟩ u)
    (norm_gradientDerivEnd_diag_le h hs u)).trans_eq ?_)
  ring

end GaugeAnalysis.TorusTrajectory

end
