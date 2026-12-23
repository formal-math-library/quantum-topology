/-
The Seiberg-Witten equations in turned frames.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Isometries
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Regauge

/-!
# The Seiberg-Witten equations in turned frames

If the frames at the points of a four-manifold and the identifications of the spinors are turned,
then the Seiberg-Witten equations, the gauge fixing and the gauge transformations stay the same.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.equation_regauge`: the equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.fixing_regauge`: the gauge fixing.
* `FurtherProofs.MonopoleKnot.SpincBundle.gauge_regauge`: the gauge transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_jetEquiv_regauge`,
  `FurtherProofs.MonopoleKnot.SpincBundle.exists_lpEquiv_regauge`: spaces of sections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace InstantonKnot

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)

/-- The frames in the gauges. -/
theorem MetricFrame.gaugeFrame_regauge (k : T.Index) :
    (T.regauge S hS hm).gaugeFrame k = T.gaugeFrame k := by
  funext i y
  refine (sum_mul_smul (T.turn k y * (S y)ᵀ) (S y) (fun l => T.frame l (y : M)) i).symm.trans ?_
  rw [Matrix.mul_assoc, transpose_mul_of_mem (hS y), mul_one]
  rfl

namespace MetricBundle

variable (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
  (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))

/-- The potentials in the gauges. -/
theorem gaugeForm_regauge (k : T.Index) (i : Fin n) :
    (F.regauge hS hm U hU).gaugeForm k i = F.gaugeForm k i := by
  funext x
  refine ContinuousLinearMap.ext fun p => ?_
  have h (j : Fin n) : (F.regauge hS hm U hU).form k j x p = ∑ l, S x j l • F.form k l x p := by
    show (∑ l, S x j l • F.form k l x) p = _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine ((F.regauge hS hm U hU).gaugeForm_apply k i x p).trans (Eq.trans ?_
    (F.gaugeForm_apply k i x p).symm)
  simp only [h]
  refine (sum_mul_smul (T.turn k x * (S x)ᵀ) (S x) (fun l => F.form k l x p) i).symm.trans ?_
  rw [Matrix.mul_assoc, transpose_mul_of_mem (hS x), mul_one]

/-- The curvature in the gauges. -/
theorem gaugeCurvature_regauge [CompleteSpace E] (k : T.Index) (i j : Fin n) (x : M) :
    (F.regauge hS hm U hU).gaugeCurvature k i j x = F.gaugeCurvature k i j x := by
  have h1 (i : Fin n) := F.gaugeForm_regauge hS hm U hU k i
  have h2 := T.gauge_regauge hS hm k
  have h3 := T.bracket_regauge hS hm k
  have h4 : (F.regauge hS hm U hU).gaugeCurvature k i j x =
      frameDeriv ((T.regauge S hS hm).gauge k) i ((F.regauge hS hm U hU).gaugeForm k j) x -
        frameDeriv ((T.regauge S hS hm).gauge k) j ((F.regauge hS hm U hU).gaugeForm k i) x +
      ⁅(F.regauge hS hm U hU).gaugeForm k i x, (F.regauge hS hm U hU).gaugeForm k j x⁆ -
        ∑ m, (T.regauge S hS hm).bracket k i j m x • (F.regauge hS hm U hU).gaugeForm k m x := rfl
  rw [h4]
  simp only [h1, h2, h3]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The size of the covariant derivative. -/
theorem norm_gradient_regauge (u : M → V) (x : M) :
    ‖(F.regauge hS hm U hU).gradient (fun y => U y (u y)) x‖ = ‖F.gradient u x‖ := by
  have h1 : S x * (S x)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).1
  rw [← (rotateForm (V := V) (S x) h1).norm_map (F.gradient u x), PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  exact (congrArg norm (F.deriv_regauge hS hm U hU i u x)).trans ((U x).norm_map _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

omit [FiniteDimensional ℝ V] in
/-- Sections in other frames. -/
theorem isJetField_regauge : IsJetField F (F.regauge hS hm U hU)
    (fun x => (U x).toContinuousLinearEquiv) 1 where
  volume_le := by rw [T.volume_regauge hS hm, ENNReal.coe_one, one_smul]
  one_le := le_rfl
  isSmooth hu := (F.isSmooth_regauge hS hm U hU).2 hu
  norm_le x := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
    ((U x).norm_map p).trans_le (one_mul _).ge
  norm_gradient_le {u} x _ := by
    rw [NNReal.coe_one, one_mul]
    exact (F.norm_gradient_regauge hS hm U hU u x).trans_le (le_add_of_nonneg_right (norm_nonneg _))

omit [FiniteDimensional ℝ V] in
/-- Sections in the given frames. -/
theorem isJetField_regauge_symm : IsJetField (F.regauge hS hm U hU) F
    (fun x => (U x).symm.toContinuousLinearEquiv) 1 where
  volume_le := by rw [T.volume_regauge hS hm, ENNReal.coe_one, one_smul]
  one_le := le_rfl
  isSmooth {u} hu := by
    refine (F.isSmooth_regauge hS hm U hU).1 ?_
    simpa using hu
  norm_le x := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p =>
    ((U x).symm.norm_map p).trans_le (one_mul _).ge
  norm_gradient_le {u} x _ := by
    have h1 := F.norm_gradient_regauge hS hm U hU (fun x => (U x).symm (u x)) x
    simp only [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [NNReal.coe_one, one_mul]
    exact h1.ge.trans (le_add_of_nonneg_right (norm_nonneg _))

end MetricBundle

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable [CompleteSpace E] {T : MetricFrame I M 4}

namespace SpinTurn

variable (A : SpinTurn M) (x : M)

theorem target_fst_zero (p : PairSpace) : (A.target x p).fst 0 = p.fst 0 := by
  show ∑ j, PropertyP.valueTurn (A.matrix x) 0 j • p.fst j = _
  simp [PropertyP.valueTurn, Pi.single_apply]

theorem target_cons (c : ℝ) : A.target x (toLp 2 (toLp 2 (Fin.cons c 0), 0)) =
    toLp 2 (toLp 2 (Fin.cons c 0), 0) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (mul_zero _))
  show ∑ j, PropertyP.valueTurn (A.matrix x) i j • (Fin.cons c 0 : Fin 4 → ℝ) j =
    (Fin.cons c 0 : Fin 4 → ℝ) i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [PropertyP.valueTurn, Fin.sum_univ_succ]

end SpinTurn

namespace SpincBundle

variable (S : SpincBundle T) (A : SpinTurn M)

theorem read_pairs_regauge (k : T.Index) (u : M → PairSpace) :
    (S.regauge A).pairs.read k (fun x => A.pair x (u x)) = S.pairs.read k u :=
  funext fun x => (S.turn_pairs_regauge A k x _).trans
    (congrArg (S.pairs.turn k x) ((A.pair x).symm_apply_apply _))

theorem read_targets_regauge (k : T.Index) (u : M → PairSpace) :
    (S.regauge A).targets.read k (fun x => A.target x (u x)) = S.targets.read k u :=
  funext fun x => (S.turn_targets_regauge A k x _).trans
    (congrArg (S.targets.turn k x) ((A.target x).symm_apply_apply _))

/-- The smooth pairs are the same. -/
theorem isSmooth_pairs_regauge {u : M → PairSpace} :
    (S.regauge A).pairs.IsSmooth (fun x => A.pair x (u x)) ↔ S.pairs.IsSmooth u :=
  forall_congr' fun k => iff_of_eq (congrArg (ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ · (T.source k))
    (S.read_pairs_regauge A k u))

theorem isSmooth_targets_regauge {u : M → PairSpace} :
    (S.regauge A).targets.IsSmooth (fun x => A.target x (u x)) ↔ S.targets.IsSmooth u :=
  forall_congr' fun k => iff_of_eq (congrArg (ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ · (T.source k))
    (S.read_targets_regauge A k u))

theorem isDiffAt_pairs_regauge {u : M → PairSpace} {x : M} :
    (S.regauge A).pairs.IsDiffAt (fun x => A.pair x (u x)) x ↔ S.pairs.IsDiffAt u x :=
  iff_of_eq (congrArg (MDifferentiableAt I 𝓘(ℝ, PairSpace) · x)
    (S.read_pairs_regauge A (T.index x) u))

theorem gaugeForm_pairs_regauge (k : T.Index) (i : Fin 4) :
    (S.regauge A).pairs.gaugeForm k i = S.pairs.gaugeForm k i := by
  rw [← S.pairs.gaugeForm_regauge A.mem A.measurable_matrix A.pair (S.measurable_turn_pair A) k i,
    ← S.pairs_regauge A]

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E]

private theorem turn_equation_regauge {x : M} {k : T.Index} (hk : x ∈ T.source k)
    {u : M → PairSpace} (hu : S.pairs.IsDiffAt u x) : (S.regauge A).targets.turn k x
      ((S.regauge A).equation (fun x => A.pair x (u x)) x +
        fixing (T.regauge A.matrix A.mem A.measurable_matrix) 0 (fun x => A.pair x (u x)) x) =
      S.targets.turn k x (S.equation u x + fixing T 0 u x) := by
  have h1 := turn_equation_add_fixing (S := S.regauge A) (k := k) (x := ⟨x, hk⟩)
    ((S.isDiffAt_pairs_regauge A).2 hu)
  have h2 := turn_equation_add_fixing (S := S) (k := k) (x := ⟨x, hk⟩) hu
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h3 := S.read_pairs_regauge A k u
  have h4 := T.gaugeFrame_regauge A.mem A.measurable_matrix k
  have h5 (i : Fin 4) := S.gaugeForm_pairs_regauge A k i
  have h6 : (S.regauge A).targets.turn k x ((S.regauge A).equation 0 x) =
      S.targets.turn k x (S.equation 0 x) := by
    have e1 := turn_equation_zero (S := S.regauge A) (k := k) hk
    have e2 := turn_equation_zero (S := S) hk
    refine e1.trans (Eq.trans ?_ e2.symm)
    have e3 (i j : Fin 4) : (S.regauge A).plus.gaugeCurvature k i j x =
        S.plus.gaugeCurvature k i j x := S.plus.gaugeCurvature_regauge _ _ _ _ k i j x
    simp only [e3]
  simp only [h3, h4, h5, h6]
  rfl

/-- The equations with the gauge fixing at zero. -/
private theorem equation_add_fixing_regauge {x : M} {u : M → PairSpace}
    (hu : S.pairs.IsDiffAt u x) : (S.regauge A).equation (fun x => A.pair x (u x)) x +
        fixing (T.regauge A.matrix A.mem A.measurable_matrix) 0 (fun x => A.pair x (u x)) x =
      A.target x (S.equation u x + fixing T 0 u x) := by
  have h1 := S.turn_equation_regauge A (T.mem_source_index x) hu
  refine ((S.regauge A).targets.turn (T.index x) x).injective (h1.trans ?_)
  rw [S.turn_targets_regauge A, LinearIsometryEquiv.symm_apply_apply]

private theorem divergence_regauge {x : M} {u : M → PairSpace} (hu : S.pairs.IsDiffAt u x) :
    (MetricBundle.trivial (T.regauge A.matrix A.mem A.measurable_matrix) ℝ).divergence
      (fun y => (A.pair y (u y)).fst) x =
        (MetricBundle.trivial T ℝ).divergence (fun y => (u y).fst) x := by
  have h1 := congrArg (fun p : PairSpace => p.fst 0) (S.equation_add_fixing_regauge A hu)
  simp only [A.target_fst_zero] at h1
  have h2 (T : MetricFrame I M 4) (u : M → PairSpace) : (fixing T 0 u x).fst 0 =
      (MetricBundle.trivial T ℝ).divergence (fun y => (u y).fst) x := by
    refine (congrArg (_ + ·) ?_).trans (add_zero _)
    show ⟪phase Complex.I (0 : ℍ[ℝ]), (u x).snd⟫ = 0
    rw [map_zero, inner_zero_left]
  exact (h2 _ _).symm.trans ((zero_add _).symm.trans (h1.trans ((zero_add _).trans (h2 _ _))))

/-- **The gauge fixing in turned frames.** -/
theorem fixing_regauge {x : M} {u v : M → PairSpace} (hv : S.pairs.IsDiffAt v x) :
    fixing (T.regauge A.matrix A.mem A.measurable_matrix) (fun x => A.pair x (u x))
      (fun x => A.pair x (v x)) x = A.target x (fixing T u v x) := by
  have h1 : ⟪phase Complex.I (A.pair x (u x)).snd, (A.pair x (v x)).snd⟫ =
      ⟪phase Complex.I (u x).snd, (v x).snd⟫ := by
    refine Eq.trans ?_ ((Unitary.mulLeft ℝ ℍ[ℝ] (A.left x)).inner_map_map
      (phase Complex.I (u x).snd) (v x).snd)
    refine congrArg (⟪·, (A.pair x (v x)).snd⟫) ?_
    show (A.left x : ℍ[ℝ]) * (u x).snd * _ = (A.left x : ℍ[ℝ]) * ((u x).snd * _)
    exact mul_assoc _ _ _
  rw [fixing, fixing, S.divergence_regauge A hv, h1, A.target_cons]

/-- **The Seiberg-Witten equations in turned frames.** -/
theorem equation_regauge {x : M} {u : M → PairSpace} (hu : S.pairs.IsDiffAt u x) :
    (S.regauge A).equation (fun x => A.pair x (u x)) x = A.target x (S.equation u x) := by
  have h1 := S.equation_add_fixing_regauge A hu
  have h2 := S.fixing_regauge A (u := 0) hu
  have h3 : (fun x => A.pair x ((0 : M → PairSpace) x)) = 0 := funext fun x => map_zero (A.pair x)
  rw [h3] at h2
  rw [h2, map_add] at h1
  exact add_right_cancel h1

omit [BoundarylessManifold I M] [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- **Gauge transformations in turned frames.** -/
theorem gauge_regauge (g : M → ℂ) (u : M → PairSpace) :
    gauge (T.regauge A.matrix A.mem A.measurable_matrix) g (fun x => A.pair x (u x)) =
      fun x => A.pair x (gauge T g u x) := by
  funext x
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · have h1 : gaugeForm (T.regauge A.matrix A.mem A.measurable_matrix) g x =
        (A.pair x (toLp 2 (gaugeForm T g x, 0))).fst := by
      refine PiLp.ext fun i => ?_
      show ((g x)⁻¹ * frameDeriv (T.regauge A.matrix A.mem A.measurable_matrix).frame i g x).im =
        ∑ l, A.matrix x i l • ((g x)⁻¹ * frameDeriv T.frame l g x).im
      rw [frameDeriv_regauge, Finset.mul_sum, Complex.im_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_smul_comm, Complex.smul_im]
    refine (congrArg ((A.pair x (u x)).fst - ·) h1).trans ?_
    exact (map_sub (rotateForm (V := ℝ) (A.matrix x) (A.matrix_mul_transpose x)) (u x).fst
      (gaugeForm T g x)).symm
  · exact mul_assoc _ _ _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include S in
private theorem stronglyMeasurable_target (p : PairSpace) :
    StronglyMeasurable fun x => A.target x p := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y⟩⟩
  · exact .of_discrete
  have h1 := (S.regauge A).targets.stronglyMeasurable_turn_symm (T.index y)
    (S.targets.stronglyMeasurable_turn (T.index y) (stronglyMeasurable_const (b := p)))
  refine (congrArg StronglyMeasurable (funext fun x => ?_)).mp h1
  refine ((S.regauge A).targets.turn (T.index y) x).symm_apply_eq.2 ?_
  exact ((S.turn_targets_regauge A _ x _).trans
    (congrArg (S.targets.turn (T.index y) x) ((A.target x).symm_apply_apply _))).symm

omit [BoundarylessManifold I M] in
include S in
/-- **Square integrable values in turned frames.** -/
theorem exists_lpEquiv_regauge : ∃ Φ : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2
    (T.regauge A.matrix A.mem A.measurable_matrix).volume,
      ∀ f, Φ f =ᵐ[T.volume] fun x => A.target x (f x) := by
  rw [T.volume_regauge]
  exact exists_lpEquiv_of_isometry T.volume (S.stronglyMeasurable_target A)

/-- **Pairs of class `L²_1` in turned frames.** -/
theorem exists_jetEquiv_regauge [T2Space M] :
    ∃ Φ : S.pairs.jets ≃L[ℝ] (S.regauge A).pairs.jets, ∀ (J : S.pairs.jets) (w : M → PairSpace),
      (S.regauge A).pairs.IsJet (Φ J).1 (fun x => A.pair x (w x)) ↔ S.pairs.IsJet J.1 w := by
  rw [S.pairs_regauge A]
  obtain ⟨Φ, -, -, h1, h2, -⟩ := (S.pairs.isJetField_regauge A.mem A.measurable_matrix A.pair
    (S.measurable_turn_pair A)).exists_jetEquiv (S.pairs.isJetField_regauge_symm A.mem
      A.measurable_matrix A.pair (S.measurable_turn_pair A))
        (fun x p => (A.pair x).symm_apply_apply p) fun x p => (A.pair x).apply_symm_apply p
  refine ⟨Φ, fun J w => ⟨fun h => ?_, fun h => h1 J w h⟩⟩
  have h3 := h2 _ _ h
  rw [Φ.symm_apply_apply] at h3
  exact (congrArg (S.pairs.IsJet J.1) (funext fun x => (A.pair x).symm_apply_apply (w x))).mp h3

end SpincBundle

end MonopoleKnot

end FurtherProofs
