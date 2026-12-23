/-
Perturbations on slices depend differentiably on the connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.Continuity

/-!
# Slice terms and families of connections

A smooth family of sections over a closed orbifold is differentiable in the parameter, uniformly in
the points.  So the perturbations on a closed slice are differentiable along smooth families of
connections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.eventually_norm_sub_sub_le`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.exists_norm_sub_le`: families of sections.
* `FurtherProofs.Orbifold.SliceTerm.differentiableAt_toFun`: slice terms.
-/

open scoped Quaternion NNReal Topology
open Set Filter

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P]

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {f : P → X → V}

/-- **Smooth families over closed orbifolds are differentiable** in the parameter, uniformly in the
points. -/
theorem IsSmoothFamily.eventually_norm_sub_sub_le (hf : F.IsSmoothFamily univ f) (p : P) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in 𝓝 p, ∀ x,
      ‖f q x - f p x - _root_.fderiv ℝ (fun q => f q x) p (q - p)‖ ≤ ε * ‖q - p‖ := by
  set v := Module.finBasis ℝ P
  obtain ⟨C, hC, h⟩ := v.exists_opNorm_le (F := V)
  have h1 : ∀ᶠ q in 𝓝 p, ∀ x,
      ‖_root_.fderiv ℝ (fun q => f q x) q - _root_.fderiv ℝ (fun q => f q x) p‖ ≤ ε := by
    filter_upwards [eventually_all.2 fun i =>
      (hf.fderiv isOpen_univ (v i)).eventually_orderSize_sub_le isOpen_univ (mem_univ p)
        isCompact_univ 0 (ENNReal.ofReal_pos.2 (div_pos hε hC))] with q hq x
    refine (h (div_pos hε hC).le fun i => ?_).trans_eq (mul_div_cancel₀ ε hC.ne')
    have h2 := hq i x (mem_univ x)
    rwa [orderSize_zero, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (div_pos hε hC).le] at h2
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq x
  exact (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => (contDiffOn_univ.1 (hf.contDiffOn x)).differentiable (by simp) y)
    (fun y hy => h2 y hy x) (Metric.mem_ball_self hr) hq

/-- **Smooth families over closed orbifolds** are Lipschitz in the parameter, uniformly in the
points. -/
theorem IsSmoothFamily.exists_norm_sub_le (hf : F.IsSmoothFamily univ f) (p : P) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ q in 𝓝 p, ∀ x, ‖f q x - f p x‖ ≤ C * ‖q - p‖ := by
  set v := Module.finBasis ℝ P
  obtain ⟨C, hC, h⟩ := v.exists_opNorm_le (F := V)
  choose M hM using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((hf.fderiv isOpen_univ (v i)).isSmooth (mem_univ p)).continuous_norm.continuousOn
  have h0 : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C * ∑ i, |M i| + 1, by positivity, ?_⟩
  filter_upwards [hf.eventually_norm_sub_sub_le p one_pos] with q hq x
  have h1 := (_root_.fderiv ℝ (fun q => f q x) p).le_of_opNorm_le (h h0 fun i =>
    ((norm_norm _).symm.trans_le (hM i x (mem_univ x))).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (M i)) (Finset.mem_univ i)))) (q - p)
  linarith [hq x, norm_le_norm_add_norm_sub' (f q x - f p x)
    (_root_.fderiv ℝ (fun q => f q x) p (q - p))]

end MetricBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {B : P → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [I.Boundaryless] [CompactSpace X] [FiniteDimensional ℝ P] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace X] [BorelSpace X] in
/-- The derivatives of a family of connections. -/
private theorem isConnection_fderiv (hB : F.forms.IsSmoothFamily univ B)
    (hBc : ∀ c, F.IsConnection (B c)) (p v : P) :
    F.IsConnection fun x => fderiv ℝ (fun q => B q x) p v := by
  refine ⟨(hB.fderiv isOpen_univ v).isSmooth (mem_univ p), fun x i => ?_⟩
  have h1 := (PropertyP.realPart ∘L PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp
    p ((contDiffOn_univ.1 (hB.contDiffOn x)).differentiable (by simp) p).hasFDerivAt
  exact congrArg (· v) (h1.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
    (.of_forall fun q => (hBc q).2 x i)))

/-- **Slice terms depend differentiably** on the connection. -/
theorem SliceTerm.differentiableAt_toFun (S : SliceTerm F) (hB : F.forms.IsSmoothFamily univ B)
    (hBc : ∀ c, F.IsConnection (B c)) (p : P) (y : X) :
    DifferentiableAt ℝ (fun c => S.toFun (B c) y) p := by
  have hd := isConnection_fderiv hB hBc p
  let L : P →ₗ[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    { toFun v := S.deriv (B p) (fun x => fderiv ℝ (fun q => B q x) p v) y
      map_add' v w := by
        simp only [map_add]
        exact congrFun (S.deriv_add (hBc p) (hd v) (hd w)) y
      map_smul' r v := by
        simp only [map_smul]
        exact congrFun (S.deriv_smul r (hBc p) (hd v)) y }
  -- estimates of the term
  have h1 {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) {C : ℝ} (hC0 : 0 ≤ C)
      (hC : ∀ x, ‖a x‖ ≤ C) : ‖S.deriv (B p) a y‖ ≤ C * S.bound ∧
        ‖S.toFun (B p + a) y - S.toFun (B p) y - S.deriv (B p) a y‖ ≤ (C * S.bound) ^ 2 := by
    lift C to ℝ≥0 using hC0
    have h2 := S.majorant_le (g := fun x => ‖a x‖ₑ) (fun x => enorm_le_coe.2 (hC x)) y
    have h3 := (S.enorm_deriv_le y (hBc p) ha).trans h2
    have h4 := (S.enorm_toFun_add_sub_sub_le (hBc p) ha y).trans (pow_le_pow_left' h2 2)
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have ha (c : P) : F.IsConnection (B c - B p) := (hBc c).sub (hBc p)
  have h2 (c : P) : S.toFun (B c) y - S.toFun (B p) y - L (c - p) =
      (S.toFun (B p + (B c - B p)) y - S.toFun (B p) y - S.deriv (B p) (B c - B p) y) +
        S.deriv (B p) (fun x => B c x - B p x - fderiv ℝ (fun q => B q x) p (c - p)) y := by
    have h3 := congrFun (S.deriv_add (hBc p) ((ha c).sub (hd (c - p))) (hd (c - p))) y
    rw [sub_add_cancel, Pi.add_apply] at h3
    rw [add_sub_cancel, h3]
    have h4 (u w a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : u - w - b = u - w - (a + b) + a := by abel
    exact h4 _ _ _ _
  refine ⟨LinearMap.toContinuousLinearMap L, .of_isLittleO (Asymptotics.IsLittleO.congr_left
    (Asymptotics.IsLittleO.add ?_ ?_) fun c => (h2 c).symm)⟩
  · obtain ⟨M, hM, h3⟩ := hB.exists_norm_sub_le p
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound ((M * S.bound) ^ 2) ?_)
      (Asymptotics.isLittleO_pow_sub_sub p one_lt_two)
    filter_upwards [h3] with c hc
    refine (h1 (ha c) (mul_nonneg hM (norm_nonneg _)) hc).2.trans_eq ?_
    rw [norm_pow, norm_norm]
    ring
  · refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
    filter_upwards [hB.eventually_norm_sub_sub_le p
      (div_pos hε (by positivity : (0 : ℝ) < S.bound + 1))] with c hc
    refine (h1 ((ha c).sub (hd (c - p))) (by positivity) hc).1.trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le

end FurtherProofs.Orbifold
